// Search for perfect starters in Z_n (n odd) -> perfect 1-factorization of K_{n+1}.
// Starter S: partition of Z_n\{0} into (n-1)/2 pairs whose differences +-(x-y) cover Z_n\{0}.
// F_0 = S u {0,inf}, F_i = F_0 + i. Perfect iff G_i = F_0 u F_i is a Hamiltonian cycle, i=1..(n-1)/2.
// Backtracking adds M-orbits of pairs (M = multiplier subgroup given by generators), maintaining
// path structures of all G_i and pruning on premature cycle closure.
// usage: starter_search n seed nodelimit_per_restart restarts maxsols gen1 gen2 ...
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 128
static int n, H, INF;
static int M[MAXN], msz;            // multiplier subgroup elements
static int used[MAXN], dused[MAXN];  // element used / difference class used (d and n-d)
static int mate[MAXN];
static int endp[MAXN / 2 + 1][MAXN + 1]; // endp[i][v]
static int ecnt[MAXN / 2 + 1];
static long long nodes, nodelimit, totalnodes;
static unsigned long long rng;
static long long nsols, maxsols;
static int dsorted;
static int lookahead;

static unsigned long long xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static inline int md(int a) { a %= n; return a < 0 ? a + n : a; }
static inline int dcls(int d) { d = md(d); return d <= H ? d : n - d; }

typedef struct { int g, u, v, a, b; } Undo;
static Undo ustk[1 << 20];
static int usp;

// add edge u-v to graph g; return 0 if premature cycle
static inline int addedge(int g, int u, int v) {
    int a = endp[g][u], b = endp[g][v];
    if (a == v) { // closes cycle
        if (ecnt[g] + 1 != n + 1) return 0;
    }
    ustk[usp].g = g; ustk[usp].u = u; ustk[usp].v = v; ustk[usp].a = a; ustk[usp].b = b; usp++;
    endp[g][a] = b; endp[g][b] = a; ecnt[g]++;
    return 1;
}
static void undo_to(int sp) {
    while (usp > sp) {
        usp--; Undo *x = &ustk[usp];
        endp[x->g][x->a] = x->u; endp[x->g][x->b] = x->v; ecnt[x->g]--;
    }
}

static int pairstk[MAXN][2]; static int psp;

static int addpair(int x, int y) {
    // assumes x,y unused, diff class unused
    used[x] = used[y] = 1; dused[dcls(x - y)] = 1; mate[x] = y; mate[y] = x;
    pairstk[psp][0] = x; pairstk[psp][1] = y; psp++;
    for (int i = 1; i <= H; i++) {
        if (!addedge(i, x, y)) return 0;
        if (!addedge(i, md(x + i), md(y + i))) return 0;
    }
    return 1;
}
static void poppairs(int to) {
    while (psp > to) { psp--; int x = pairstk[psp][0], y = pairstk[psp][1];
        used[x] = used[y] = 0; dused[dcls(x - y)] = 0; mate[x] = mate[y] = -1; }
}

// add M-orbit of {x,y}; returns 0 on failure (caller undoes)
static int addorbit(int x, int y) {
    for (int k = 0; k < msz; k++) {
        int a = md(M[k] * x), b = md(M[k] * y);
        if (used[a] || used[b]) {
            if (used[a] && mate[a] == b) continue; // same pair already added in this orbit
            return 0;
        }
        if (a == b) return 0;
        if (dused[dcls(a - b)]) return 0;
        if (!addpair(a, b)) return 0;
    }
    return 1;
}

static void output(void) {
    nsols++;
    printf("SOL");
    for (int x = 1; x < n; x++) if (x < mate[x]) printf(" %d,%d", x, mate[x]);
    printf("\n"); fflush(stdout);
}

static int npairs;
static int stop;
static void search(void) {
    if (stop) return;
    if (psp == npairs) { output(); if (nsols >= maxsols) stop = 1; return; }
    nodes++; totalnodes++;
    if (nodes > nodelimit) { stop = 2; return; }
    if (lookahead && msz == 1) {
        // exact option counts (including cycle feasibility) for every element and difference class
        static int okp[MAXN][MAXN];
        int ecount[MAXN] = {0}, dcount[MAXN] = {0};
        for (int x = 1; x < n; x++) if (!used[x]) for (int y = x + 1; y < n; y++) if (!used[y] && !dused[dcls(y - x)]) {
            int sp = usp, pp = psp;
            int ok = addpair(x, y);
            undo_to(sp); poppairs(pp);
            okp[x][y] = ok;
            if (ok) { ecount[x]++; ecount[y]++; dcount[dcls(y - x)]++; }
        }
        int best = 1000, bx = -1, bd = -1;
        for (int x = 1; x < n; x++) if (!used[x]) { if (ecount[x] < best) { best = ecount[x]; bx = x; bd = -1; } }
        for (int d = 1; d <= H; d++) if (!dused[d]) { if (dcount[d] < best) { best = dcount[d]; bd = d; bx = -1; } }
        if (best == 0) return;
        int opts[2 * MAXN][2], no = 0;
        for (int x = 1; x < n; x++) if (!used[x]) for (int y = x + 1; y < n; y++) if (!used[y] && !dused[dcls(y - x)] && okp[x][y]) {
            if ((bx >= 0 && (x == bx || y == bx)) || (bd >= 0 && dcls(y - x) == bd)) { opts[no][0] = x; opts[no][1] = y; no++; }
        }
        for (int i = no - 1; i > 0; i--) { int j = xr() % (i + 1); int t0 = opts[i][0], t1 = opts[i][1];
            opts[i][0] = opts[j][0]; opts[i][1] = opts[j][1]; opts[j][0] = t0; opts[j][1] = t1; }
        for (int k = 0; k < no; k++) {
            int sp = usp, pp = psp;
            if (addpair(opts[k][0], opts[k][1])) search();
            undo_to(sp); poppairs(pp);
            if (stop) return;
        }
        return;
    }
    // choose most constrained: element with fewest partners, or diff class with fewest placements
    int best = 1000, bx = -1, bd = -1;
    for (int x = 1; x < n; x++) if (!used[x]) {
        int c = 0;
        for (int y = 1; y < n; y++) if (y != x && !used[y] && !dused[dcls(y - x)]) c++;
        if (c < best) { best = c; bx = x; bd = -1; }
        if (c == 0) return;
    }
    for (int d = 1; d <= H; d++) if (!dused[d]) {
        int c = 0;
        for (int x = 1; x < n; x++) if (!used[x]) { int y = md(x + d); if (y && !used[y]) c++; }
        if (c < best) { best = c; bd = d; bx = -1; }
        if (c == 0) return;
    }
    int opts[2 * MAXN][2], no = 0;
    if (bx >= 0) {
        for (int y = 1; y < n; y++) if (y != bx && !used[y] && !dused[dcls(y - bx)]) { opts[no][0] = bx; opts[no][1] = y; no++; }
    } else {
        for (int x = 1; x < n; x++) if (!used[x]) { int y = md(x + bd); if (y && !used[y]) { opts[no][0] = x; opts[no][1] = y; no++; } }
    }
    // shuffle
    for (int i = no - 1; i > 0; i--) { int j = xr() % (i + 1); int t0 = opts[i][0], t1 = opts[i][1];
        opts[i][0] = opts[j][0]; opts[i][1] = opts[j][1]; opts[j][0] = t0; opts[j][1] = t1; }
    for (int k = 0; k < no; k++) {
        int sp = usp, pp = psp;
        if (addorbit(opts[k][0], opts[k][1])) search();
        undo_to(sp); poppairs(pp);
        if (stop) return;
    }
}

static void init(void) {
    memset(used, 0, sizeof used); memset(dused, 0, sizeof dused);
    for (int i = 0; i < MAXN; i++) mate[i] = -1;
    usp = 0; psp = 0;
    for (int i = 1; i <= H; i++) {
        for (int v = 0; v <= n; v++) endp[i][v] = v;
        ecnt[i] = 0;
        addedge(i, 0, INF); addedge(i, i, INF);
    }
    usp = 0; // base state, never undone
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage\n"); return 1; }
    n = atoi(argv[1]); H = (n - 1) / 2; INF = n; npairs = H;
    lookahead = getenv("LOOK") ? atoi(getenv("LOOK")) : 0;
    rng = strtoull(argv[2], 0, 10) * 2654435761ULL + 88172645463325252ULL;
    nodelimit = atoll(argv[3]); long long restarts = atoll(argv[4]); maxsols = atoll(argv[5]);
    // generate subgroup from generators
    int inM[MAXN] = {0}; M[0] = 1; msz = 1; inM[1] = 1;
    for (int a = 6; a < argc; a++) {
        int g = md(atoi(argv[a]));
        for (int k = 0; k < msz; k++) { int e = md(M[k] * g); if (!inM[e]) { inM[e] = 1; M[msz++] = e; } }
        // closure
        int changed = 1;
        while (changed) { changed = 0;
            for (int i = 0; i < msz; i++) for (int j = 0; j < msz; j++) { int e = md(M[i] * M[j]); if (!inM[e]) { inM[e] = 1; M[msz++] = e; changed = 1; } } }
    }
    fprintf(stderr, "n=%d |M|=%d:", n, msz); for (int k = 0; k < msz; k++) fprintf(stderr, " %d", M[k]); fprintf(stderr, "\n");
    time_t t0 = time(0);
    long long exhausted = 0;
    for (long long r = 0; r < restarts && nsols < maxsols; r++) {
        init(); nodes = 0; stop = 0;
        search();
        if (stop == 0) { exhausted = 1; fprintf(stderr, "search space exhausted at restart %lld\n", r); break; }
    }
    fprintf(stderr, "done: sols=%lld totalnodes=%lld exhausted=%lld time=%lds\n", nsols, totalnodes, exhausted, (long)(time(0) - t0));
    return 0;
}
