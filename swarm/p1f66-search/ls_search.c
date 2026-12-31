// Ejection-chain local search for perfect starters in Z_n (n odd).
// State: partial starter P (disjoint pairs from Z_n\{0}, distinct difference classes) such that
// every G_i = (P u {0,inf}) u (P u {0,inf}) + i, i = 1..H, has no premature cycle (only paths,
// or a single Hamiltonian cycle once complete).
// Move: pick an uncovered element x and a random partner y; eject the pair containing y and the
// pair with the same difference class; insert {x,y}; for each G_i, while a premature cycle exists
// (it must use a new edge) eject a random other pair on that cycle. Accept by size with a
// simulated-annealing-like rule.
// usage: ls_search n seed maxsec pdown
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>

#define MAXN 160
static int n, H, INF;
static int mate[MAXN];      // -1 if uncovered (element 0 never used)
static int dp[MAXN];        // dp[d] = smaller-index endpoint x of the pair with class d (pair {x,mate[x]}), -1 none
static int npairs;
static unsigned long long rng;
static unsigned long long xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static inline int md(int a) { a %= n; return a < 0 ? a + n : a; }
static inline int dcls(int d) { d = md(d); return d <= H ? d : n - d; }

static void rempair(int x) {
    int y = mate[x]; dp[dcls(x - y)] = -1; mate[x] = mate[y] = -1; npairs--;
}
static void addpair(int x, int y) {
    mate[x] = y; mate[y] = x; dp[dcls(x - y)] = x; npairs++;
}

// graph G_i: nb[v][0..1]
static int nb[MAXN][2], deg[MAXN];
static int uf[MAXN];
static int fnd(int x) { while (uf[x] != x) { uf[x] = uf[uf[x]]; x = uf[x]; } return x; }

static int newx, newy;
// edge list for G_i: edges with a tag of which pair (element representative) generated it; -1 = infinity edge
static int eu[2 * MAXN], ev[2 * MAXN], etag[2 * MAXN], ne;
static int pathE[2 * MAXN];

static void link(int u, int v) { nb[u][deg[u]++] = v; nb[v][deg[v]++] = u; }

// find the tag of edge u-v in current graph (search edge list)
static int edgetag(int u, int v) {
    for (int k = 0; k < ne; k++) if ((eu[k] == u && ev[k] == v) || (eu[k] == v && ev[k] == u)) return etag[k];
    return -2;
}

// process graph i; returns 0 if move must be rejected
static int fixgraph(int i) {
    for (;;) {
        ne = 0;
        // infinity edges
        eu[ne] = 0; ev[ne] = INF; etag[ne++] = -1;
        eu[ne] = i; ev[ne] = INF; etag[ne++] = -1;
        for (int x = 1; x < n; x++) if (mate[x] > x && !(x == newx || x == newy)) {
            int y = mate[x];
            eu[ne] = x; ev[ne] = y; etag[ne++] = x;
            eu[ne] = md(x + i); ev[ne] = md(y + i); etag[ne++] = x;
        }
        int base = ne;
        if (mate[newx] == newy) {
            eu[ne] = newx; ev[ne] = newy; etag[ne++] = newx;
            eu[ne] = md(newx + i); ev[ne] = md(newy + i); etag[ne++] = newx;
        }
        for (int v = 0; v <= n; v++) { uf[v] = v; deg[v] = 0; }
        int total = 2 + 2 * npairs;
        int bad = -1;
        for (int k = 0; k < ne; k++) {
            int a = fnd(eu[k]), b = fnd(ev[k]);
            if (a == b) {
                if (k == ne - 1 && total == n + 1) { link(eu[k], ev[k]); break; } // Hamiltonian close
                bad = k; break;
            }
            uf[a] = b; link(eu[k], ev[k]);
        }
        if (bad < 0) return 1;
        if (bad < base) { fprintf(stderr, "internal: cycle in old edges\n"); exit(1); }
        // walk path from eu[bad] to ev[bad]
        int u = eu[bad], target = ev[bad], prev = -1, cur = u, np = 0;
        int cand[2 * MAXN], nc = 0;
        while (cur != target) {
            int nx = (deg[cur] > 0 && nb[cur][0] != prev) ? nb[cur][0] : nb[cur][1];
            if (deg[cur] == 2 && nb[cur][0] == prev && nb[cur][1] == prev) nx = nb[cur][1];
            int t = edgetag(cur, nx);
            if (t >= 0 && t != newx) cand[nc++] = t;
            prev = cur; cur = nx; np++;
            if (np > n + 5) { fprintf(stderr, "internal: walk\n"); exit(1); }
        }
        if (nc == 0) return 0;
        int victim = cand[xr() % nc];
        if (mate[victim] >= 0) rempair(victim);
    }
}

static int savemate[MAXN], savedp[MAXN], savenp;

int main(int argc, char **argv) {
    n = atoi(argv[1]); H = (n - 1) / 2; INF = n;
    rng = strtoull(argv[2], 0, 10) * 2654435761ULL + 88172645463325252ULL;
    double maxsec = atof(argv[3]);
    double pdown = argc > 4 ? atof(argv[4]) : 0.05;
    for (int x = 0; x < MAXN; x++) { mate[x] = -1; dp[x] = -1; }
    npairs = 0;
    time_t t0 = time(0);
    long long it = 0; int best = 0;
    int unc[MAXN];
    for (;;) {
        it++;
        if ((it & 0xffff) == 0) {
            if (difftime(time(0), t0) > maxsec) break;
        }
        int nu = 0;
        for (int x = 1; x < n; x++) if (mate[x] < 0) unc[nu++] = x;
        if (nu == 0) {
            printf("SOL");
            for (int x = 1; x < n; x++) if (x < mate[x]) printf(" %d,%d", x, mate[x]);
            printf("\n"); fflush(stdout);
            fprintf(stderr, "found after %lld iterations, %lds\n", it, (long)(time(0) - t0));
            return 0;
        }
        memcpy(savemate, mate, sizeof mate); memcpy(savedp, dp, sizeof dp); savenp = npairs;
        int old = npairs;
        int x = unc[xr() % nu];
        int y;
        do { y = 1 + xr() % (n - 1); } while (y == x);
        if (mate[y] >= 0) rempair(y);
        int d = dcls(y - x);
        if (dp[d] >= 0) rempair(dp[d]);
        addpair(x, y);
        newx = x; newy = y;
        int ok = 1;
        for (int i = 1; i <= H && ok; i++) {
            if (mate[newx] != newy) break; // new pair itself got ejected? (cannot happen)
            ok = fixgraph(i);
        }
        int delta = npairs - old;
        if (!ok || (delta < 0 && (double)(xr() % 1000000) / 1e6 >= pow(pdown, -delta))) {
            memcpy(mate, savemate, sizeof mate); memcpy(dp, savedp, sizeof dp); npairs = savenp;
        }
        if (npairs > best) { best = npairs; }
        if ((it % 5000000) == 0) { fprintf(stderr, "it=%lld np=%d best=%d t=%lds\n", it, npairs, best, (long)(time(0) - t0)); }
    }
    fprintf(stderr, "timeout: it=%lld best=%d/%d\n", it, best, H);
    return 1;
}
