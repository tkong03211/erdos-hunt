/* sqcheck.c -- strong chromatic index of graphs read as graph6 on stdin.
 *
 * Conflict relation (mirrors SimpleGraph.StronglyIndependent in
 * FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean):
 *   distinct edges e,f conflict  iff  NOT (forall u in e, v in f: u != v and not Adj u v)
 *   i.e. they share an endpoint, or some endpoint of e is adjacent to some endpoint of f.
 * sq(G) = chromatic number of the conflict graph on E(G) (= L(G)^2).
 *
 * Usage: geng ... | sqcheck [-e] [-t THR] [-o FILE]
 *   default: exact sq for every graph (DSATUR UB, clique LB, exact B&B in between)
 *   -x X   : skip exact computation when greedy DSATUR already gives < X colours
 *            (those graphs are counted as "sq < X"; crit_hist then only covers sq>=X)
 *   -t THR : write graph6 of graphs with sq >= THR to FILE (-o, default stdout)
 *   -k K   : decision-only mode: only decide whether sq <= K (fast counterexample screen);
 *            graphs with sq > K are printed with tag COUNTEREXAMPLE.
 * Summary goes to stderr:  histogram of sq, number of "critical-candidate" graphs
 * (every edge has >= 20 conflicts: necessary for an edge-minimal graph with sq >= 21, Delta<=4).
 * Limit: |E| <= 64 (|E| <= 128 and n <= 128 when compiled with -DWIDE).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#ifdef WIDE
typedef unsigned __int128 W;
#define MAXN 128
#define MAXM 128
static inline int POP(W x) { return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64)); }
static inline int CTZ(W x) { uint64_t lo = (uint64_t)x; return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(x >> 64)); }
#else
typedef uint64_t W;
#define MAXN 64
#define MAXM 64
#define POP __builtin_popcountll
#define CTZ __builtin_ctzll
#endif
#define ONE ((W)1)
#define FULLMASK(m) ((m) == MAXM ? ~(W)0 : ((ONE << (m)) - 1))

static int n, m;
static int eu[MAXM], ev[MAXM];
static W cadj[MAXM];      /* conflict graph adjacency */
static int gadj[MAXN][MAXN];

static int parse_g6(const char *s) {
    const unsigned char *p = (const unsigned char *)s;
    if (*p == '>' ) { /* header */
        while (*p && *p != '<') p++;
        if (*p) p++;
    }
    if (p[0] == 126) {
        if (p[1] == 126) return -1;
        n = ((p[1] - 63) << 12) | ((p[2] - 63) << 6) | (p[3] - 63); p += 4;
    } else { n = p[0] - 63; p++; }
    if (n > MAXN) return -1;
    memset(gadj, 0, sizeof gadj);
    int bit = 0, k = 0; int val = 0;
    m = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bit == 0) { val = *p - 63; p++; bit = 6; }
            bit--;
            if ((val >> bit) & 1) {
                if (m >= MAXM) return -2;
                gadj[i][j] = gadj[j][i] = 1;
                eu[m] = i; ev[m] = j; m++;
            }
            k++;
        }
    return 0;
}

static void build_conflict(void) {
    for (int a = 0; a < m; a++) cadj[a] = 0;
    for (int a = 0; a < m; a++)
        for (int b = a + 1; b < m; b++) {
            int x[2] = {eu[a], ev[a]}, y[2] = {eu[b], ev[b]};
            int conf = 0;
            for (int i = 0; i < 2 && !conf; i++)
                for (int j = 0; j < 2 && !conf; j++)
                    if (x[i] == y[j] || gadj[x[i]][y[j]]) conf = 1;
            if (conf) { cadj[a] |= ONE << b; cadj[b] |= ONE << a; }
        }
}

/* greedy DSATUR upper bound */
static int dsatur_greedy(void) {
    int col[MAXM]; W sat[MAXM]; /* sat as color mask (colors<64) */
    W unc = FULLMASK(m);
    for (int i = 0; i < m; i++) { col[i] = -1; sat[i] = 0; }
    int maxc = 0;
    while (unc) {
        int best = -1, bs = -1, bd = -1;
        for (W t = unc; t; t &= t - 1) {
            int v = CTZ(t);
            int s = POP(sat[v]);
            int d = POP(cadj[v] & unc);
            if (s > bs || (s == bs && d > bd)) { best = v; bs = s; bd = d; }
        }
        int c = CTZ(~sat[best]);
        col[best] = c; if (c + 1 > maxc) maxc = c + 1;
        unc &= ~(ONE << best);
        for (W t = cadj[best]; t; t &= t - 1) sat[CTZ(t)] |= ONE << c;
    }
    return maxc;
}

/* greedy clique lower bound, plus exact max clique (small graphs, bitset B&B) */
static int bestclq; static W bestclqset;
static void clq_rec(W R, int rs, W P) {
    if (!P) { if (rs > bestclq) { bestclq = rs; bestclqset = R; } return; }
    if (rs + POP(P) <= bestclq) return;
    while (P) {
        if (rs + POP(P) <= bestclq) return;
        int v = CTZ(P);
        P &= ~(ONE << v);
        clq_rec(R | (ONE << v), rs + 1, P & cadj[v]);
    }
}
static int max_clique(void) {
    bestclq = 0; bestclqset = 0;
    W all = FULLMASK(m);
    clq_rec(0, 0, all);
    return bestclq;
}

/* decision: is conflict graph K-colourable? DSATUR backtracking, clique pre-coloured */
static int K_;
static int dcol[MAXM];
static W forb[MAXM][1]; /* not used */
static long long nodes;
#define NODELIM 2000000LL /* on overflow the graph is written out as HARD for SAT resolution */
static int dec_rec(W unc, int used, int *cnt /* cnt[v*K+c] */) {
    if (!unc) return 1;
    if (++nodes > NODELIM) return -1;
    /* choose vertex with min available colours */
    int best = -1, ba = 1000, bd = -1;
    for (W t = unc; t; t &= t - 1) {
        int v = CTZ(t);
        int av = 0;
        for (int c = 0; c < K_ && c <= used; c++) if (cnt[v * 64 + c] == 0) av++;
        if (av == 0) return 0;
        int d = POP(cadj[v] & unc);
        if (av < ba || (av == ba && d > bd)) { best = v; ba = av; bd = d; }
    }
    int v = best;
    W unc2 = unc & ~(ONE << v);
    int lim = used < K_ ? used + 1 : K_;
    for (int c = 0; c < lim; c++) {
        if (cnt[v * 64 + c]) continue;
        dcol[v] = c;
        for (W t = cadj[v]; t; t &= t - 1) cnt[CTZ(t) * 64 + c]++;
        int r = dec_rec(unc2, c + 1 > used ? c + 1 : used, cnt);
        for (W t = cadj[v]; t; t &= t - 1) cnt[CTZ(t) * 64 + c]--;
        if (r) return r; /* 1 = success, -1 = node limit */
    }
    dcol[v] = -1;
    return 0;
}
static int colourable(int K) {
    static int cnt[MAXM * 64];
    memset(cnt, 0, sizeof(int) * m * 64);
    K_ = K;
    W unc = FULLMASK(m);
    /* precolour max clique */
    int c = 0;
    for (W t = bestclqset; t; t &= t - 1) {
        int v = CTZ(t);
        if (c >= K) return 0;
        dcol[v] = c;
        for (W s = cadj[v]; s; s &= s - 1) cnt[CTZ(s) * 64 + c]++;
        unc &= ~(ONE << v);
        c++;
    }
    nodes = 0;
    return dec_rec(unc, c, cnt);
}

#ifndef NO_MAIN
int main(int argc, char **argv) {
    int thr = 1000, deck = -1, xthr = 0; long long below = 0; FILE *out = stdout;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-t")) thr = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-k")) deck = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-x")) xthr = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-o")) out = fopen(argv[++i], "w");
    }
    static char line[4096];
    long long hist[65] = {0}, total = 0, crit = 0, critmax = 0, maxdeg_hist[65] = {0};
    long long critHist[65] = {0}, nhard = 0;
    int maxsq = 0;
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!line[0]) continue;
        if (parse_g6(line)) { fprintf(stderr, "parse/size error: %s\n", line); return 2; }
        total++;
        build_conflict();
        int iscrit = 1;
        for (int e = 0; e < m; e++) if (POP(cadj[e]) < 20) { iscrit = 0; break; }
        if (iscrit) crit++;
        if (deck >= 0) {
            if (m <= deck) continue;
            if (dsatur_greedy() <= deck) continue;
            max_clique();
            int r = bestclq > deck ? 0 : colourable(deck);
            if (r < 0) { fprintf(out, "HARD %s\n", line); fflush(out); nhard++; continue; }
            if (!r) {
                fprintf(out, "COUNTEREXAMPLE %s\n", line); fflush(out);
                hist[deck + 1]++;
            } else hist[deck]++;
            continue;
        }
        int ub = dsatur_greedy();
        if (ub < xthr) { below++; continue; }
        int lb = max_clique();
        int hard = 0;
        while (ub > lb) {
            int r = colourable(ub - 1);
            if (r < 0) { hard = 1; break; }
            if (r) ub--; else break;
        }
        if (hard) { fprintf(out, "HARD lb=%d ub=%d %s\n", lb, ub, line); fflush(out); nhard++; continue; }
        int sq = ub;
        hist[sq]++;
        if (iscrit) { critHist[sq]++; if (sq > critmax) critmax = sq; }
        if (sq > maxsq) maxsq = sq;
        if (sq >= thr) { fprintf(out, "%d %s\n", sq, line); fflush(out); }
    }
    fprintf(stderr, "total %lld crit_candidates %lld HARD(unresolved by B&B, see hits file) %lld", total, crit, nhard);
    if (deck >= 0) fprintf(stderr, " decision_k %d hard(>dsatur) %lld exceed %lld\n", deck, hist[deck] + hist[deck + 1], hist[deck + 1]);
    else {
        fprintf(stderr, " maxsq %d critmax %lld", maxsq, critmax);
        if (xthr) fprintf(stderr, " [exact only when DSATUR>=%d; %lld graphs had DSATUR<%d, so sq<%d]", xthr, below, xthr, xthr);
        fprintf(stderr, "\nhist:");
        for (int i = 0; i <= 64; i++) if (hist[i]) fprintf(stderr, " %d:%lld", i, hist[i]);
        fprintf(stderr, "\ncrit_hist:");
        for (int i = 0; i <= 64; i++) if (critHist[i]) fprintf(stderr, " %d:%lld", i, critHist[i]);
        fprintf(stderr, "\n");
    }
    return 0;
}
#endif
