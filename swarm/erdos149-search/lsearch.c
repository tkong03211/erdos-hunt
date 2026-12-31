/* lsearch.c -- simulated annealing over 4-regular graphs on n vertices (double-edge switches),
 * maximising a proxy for sq(G) = chi(L(G)^2):  F = 100*UB + 10*omega + conflictEdges/m
 * where UB = min over R randomised DSATUR runs each improved by 60 rounds of Culberson iterated greedy, omega = max clique of L(G)^2.
 * Any graph with UB >= THR is printed (graph6) for exact checking (sqcheck / sat_verify).
 * Moves that disconnect the graph are rejected (sq of a disconnected graph = max over components).
 * usage: lsearch n iters seed [THR=19]
 * Compile: clang -O3 -DWIDE -o lsearch lsearch.c   (n <= 64)
 */
#define NO_MAIN
#include "sqcheck.c"
#include <math.h>

static unsigned long long rs = 88172645463325252ULL;
static inline unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static int gcol[MAXM];
static int dsatur_rand(void) {
    int *col = gcol; W sat[MAXM];
    W unc = FULLMASK(m);
    for (int i = 0; i < m; i++) { col[i] = -1; sat[i] = 0; }
    int maxc = 0;
    while (unc) {
        int best = -1, bs = -1, bd = -1; unsigned long long br = 0;
        for (W t = unc; t; t &= t - 1) {
            int v = CTZ(t);
            int s = POP(sat[v]);
            int d = POP(cadj[v] & unc);
            unsigned long long r = rnd();
            if (s > bs || (s == bs && (d > bd || (d == bd && r > br)))) { best = v; bs = s; bd = d; br = r; }
        }
        int c = CTZ(~sat[best]);
        col[best] = c; if (c + 1 > maxc) maxc = c + 1;
        unc &= ~(ONE << best);
        for (W t = cadj[best]; t; t &= t - 1) sat[CTZ(t)] |= ONE << c;
    }
    return maxc;
}

static int A[MAXN][MAXN];
static void load(void) {
    m = 0;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) gadj[i][j] = A[i][j];
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) if (A[i][j]) { eu[m] = i; ev[m] = j; m++; }
    build_conflict();
}
static int connected(void) {
    int seen[MAXN] = {0}, st[MAXN], sp = 0, cnt = 1; seen[0] = 1; st[sp++] = 0;
    while (sp) { int v = st[--sp]; for (int w = 0; w < n; w++) if (A[v][w] && !seen[w]) { seen[w] = 1; cnt++; st[sp++] = w; } }
    return cnt == n;
}
/* Culberson iterated greedy: reorder by colour classes (random class order), first-fit; never worsens */
static int iterated_greedy(int k, int rounds) {
    int order[MAXM], perm[64];
    for (int it = 0; it < rounds; it++) {
        for (int c = 0; c < k; c++) perm[c] = c;
        int mode = rnd() % 3;
        if (mode == 0) for (int c = k - 1; c > 0; c--) { int j = rnd() % (c + 1); int t = perm[c]; perm[c] = perm[j]; perm[j] = t; }
        else if (mode == 1) for (int c = 0; c < k; c++) perm[c] = k - 1 - c;
        else { /* largest class first */
            int sz[64] = {0}; for (int v = 0; v < m; v++) sz[gcol[v]]++;
            for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) if (sz[perm[b]] > sz[perm[a]]) { int t = perm[a]; perm[a] = perm[b]; perm[b] = t; }
        }
        int p = 0;
        for (int c = 0; c < k; c++) for (int v = 0; v < m; v++) if (gcol[v] == perm[c]) order[p++] = v;
        int nc[MAXM]; W used; int maxc = 0;
        for (int i = 0; i < m; i++) nc[i] = -1;
        for (int i = 0; i < m; i++) {
            int v = order[i]; used = 0;
            for (W t = cadj[v]; t; t &= t - 1) { int w = CTZ(t); if (nc[w] >= 0) used |= ONE << nc[w]; }
            int c = CTZ(~used); nc[v] = c; if (c + 1 > maxc) maxc = c + 1;
        }
        for (int v = 0; v < m; v++) gcol[v] = nc[v];
        k = maxc;
    }
    return k;
}
static int R = 2;
static double fitness(int *ubp, int *omp) {
    load();
    int ub = 1000;
    for (int r = 0; r < R; r++) { int u = dsatur_rand(); u = iterated_greedy(u, 60); if (u < ub) ub = u; }
    int om = max_clique();
    long ce = 0; for (int e = 0; e < m; e++) ce += POP(cadj[e]);
    *ubp = ub; *omp = om;
    return 100.0 * ub + 10.0 * om + (double)ce / (2.0 * m);
}
static void g6(FILE *f) {
    fputc(63 + n, f);
    int bit = 5, val = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        if (A[i][j]) val |= 1 << bit;
        if (--bit < 0) { fputc(63 + val, f); val = 0; bit = 5; }
    }
    if (bit != 5) fputc(63 + val, f);
    fputc('\n', f);
}

int main(int argc, char **argv) {
    n = atoi(argv[1]); long iters = atol(argv[2]); rs ^= (unsigned long long)atol(argv[3]) * 2654435761ULL;
    int THR = argc > 4 ? atoi(argv[4]) : 19;
    if (2 * n > MAXM) { fprintf(stderr, "n too big\n"); return 1; }
    /* start: circulant C_n(1,2) */
    memset(A, 0, sizeof A);
    for (int i = 0; i < n; i++) { int a = (i + 1) % n, b = (i + 2) % n; A[i][a] = A[a][i] = 1; A[i][b] = A[b][i] = 1; }
    int ub, om; double F = fitness(&ub, &om), bestF = F; int bestub = ub;
    double T = 30.0;
    for (long it = 0; it < iters; it++) {
        /* pick two random edges a-b, c-d */
        int a, b, c, d;
        do { a = rnd() % n; b = rnd() % n; } while (!A[a][b]);
        do { c = rnd() % n; d = rnd() % n; } while (!A[c][d]);
        if (a == c || a == d || b == c || b == d) continue;
        if (rnd() & 1) { int t = c; c = d; d = t; }
        if (A[a][c] || A[b][d]) continue;
        A[a][b] = A[b][a] = A[c][d] = A[d][c] = 0; A[a][c] = A[c][a] = A[b][d] = A[d][b] = 1;
        if (!connected()) { A[a][c] = A[c][a] = A[b][d] = A[d][b] = 0; A[a][b] = A[b][a] = A[c][d] = A[d][c] = 1; continue; }
        int ub2, om2; double F2 = fitness(&ub2, &om2);
        if (F2 >= F || exp((F2 - F) / T) * 4294967296.0 > (double)(rnd() & 0xffffffffULL)) {
            F = F2; ub = ub2; om = om2;
            if (ub >= THR) { printf("%d ", ub); g6(stdout); fflush(stdout); }
            if (F > bestF) { bestF = F; bestub = ub; }
        } else {
            A[a][c] = A[c][a] = A[b][d] = A[d][b] = 0; A[a][b] = A[b][a] = A[c][d] = A[d][c] = 1;
        }
        T *= 0.99995; if (T < 2.0) T = 30.0; /* reheating cycles */
        if (it % 200000 == 0) fprintf(stderr, "n=%d it=%ld F=%.1f ub=%d om=%d bestub=%d T=%.1f\n", n, it, F, ub, om, bestub, T);
    }
    fprintf(stderr, "FINAL n=%d bestF=%.1f bestub=%d\n", n, bestF, bestub);
    return 0;
}
