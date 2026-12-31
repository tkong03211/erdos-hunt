// Simulated annealing search for WOWII 389a (ceil variant; main when 4|n).
// Maximises score = gamma2 - (RHS_ceil + 1); score >= 0 is a counterexample.
// gamma2 exact by branch & bound. Moves: toggle an edge / move an edge endpoint,
// rejecting disconnected graphs. Lean-faithful RHS: M*(d_{(n+3)/4} + |A2|) - 1.
// Usage: sa389 n iters seed [init.g6]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

typedef uint64_t u64;
#define MAXN 64
static int n;
static u64 adj[MAXN];

static inline int pc(u64 x) { return __builtin_popcountll(x); }

// ---------- exact 2-domination decision ----------
static long nodes;
static int dom2(u64 I, u64 X, int t) {
  nodes++;
  int need[MAXN];
  int tot = 0, best_v = -1, best_opts = 1 << 30, sz = pc(I);
  u64 unsat = 0;
  for (int v = 0; v < n; v++) {
    if ((I >> v) & 1) { need[v] = 0; continue; }
    int c = pc(adj[v] & I);
    need[v] = c >= 2 ? 0 : 2 - c;
    if (need[v]) { unsat |= 1ULL << v; tot += need[v]; }
  }
  if (!unsat) return 1;
  if (sz >= t) return 0;
  int maxgain = 0;
  u64 cand = ~(I | X) & ((n == 64) ? ~0ULL : ((1ULL << n) - 1));
  for (u64 c = cand; c; c &= c - 1) {
    int w = __builtin_ctzll(c);
    int g = need[w] + pc(adj[w] & unsat);
    if (g > maxgain) maxgain = g;
  }
  if (maxgain == 0) return 0;
  if (sz + (tot + maxgain - 1) / maxgain > t) return 0;
  for (u64 u = unsat; u; u &= u - 1) {
    int v = __builtin_ctzll(u);
    int avail = pc(adj[v] & cand);
    int selfok = !((X >> v) & 1);
    if (!selfok && avail < need[v]) return 0;
    int opts = selfok + avail;
    if (opts < best_opts) { best_opts = opts; best_v = v; }
  }
  int v = best_v;
  u64 X2 = X;
  if (!((X >> v) & 1)) {
    if (dom2(I | (1ULL << v), X, t)) return 1;
    X2 |= 1ULL << v;
  }
  u64 U = adj[v] & cand;
  while (U) {
    int u = __builtin_ctzll(U); U &= U - 1;
    // remaining need check: v excluded, needs need[v] from (U plus u)
    if (pc(adj[v] & ~(I | X2)) < need[v]) return 0;
    if (dom2(I | (1ULL << u), X2, t)) return 1;
    X2 |= 1ULL << u;
  }
  return 0;
}

static int greedy_ub(void) {
  u64 in = 0; int need[MAXN];
  for (int i = 0; i < n; i++) need[i] = 2;
  int sz = 0;
  for (;;) {
    int tot = 0;
    for (int i = 0; i < n; i++) if (!((in >> i) & 1) && need[i] > 0) tot++;
    if (!tot) return sz;
    int bv = -1, bs = -1;
    for (int v = 0; v < n; v++) {
      if ((in >> v) & 1) continue;
      int s = need[v] > 0 ? need[v] : 0;
      for (u64 nb = adj[v] & ~in; nb; nb &= nb - 1) if (need[__builtin_ctzll(nb)] > 0) s++;
      if (s > bs) { bs = s; bv = v; }
    }
    in |= 1ULL << bv; sz++;
    for (u64 nb = adj[bv]; nb; nb &= nb - 1) need[__builtin_ctzll(nb)]--;
  }
}

static int gamma2(void) {
  int g = greedy_ub();
  while (g > 0 && dom2(0, 0, g - 1)) g--;
  return g;
}
// is gamma2 >= T ?  (cheaper than full computation)
static int gamma2_ge(int T) { if (T <= 0) return 1; return !dom2(0, 0, T - 1); }

static int cmpint(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
static int rhs_ceil(int *Mo, int *qo, int *ao) {
  int sd[MAXN], a = 0;
  for (int i = 0; i < n; i++) { sd[i] = pc(adj[i]); if (sd[i] <= 2) a++; }
  qsort(sd, n, sizeof(int), cmpint);
  int M = 0;
  for (int i = 0; i < n;) { int j = i; while (j < n && sd[j] == sd[i]) j++; if (j - i > M) M = j - i; i = j; }
  int k = (n + 3) / 4;
  int q = sd[k - 1];
  *Mo = M; *qo = q; *ao = a;
  return M * (q + a) - 1;
}

static int connected(void) {
  u64 seen = 1, fr = 1, all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
  while (fr) { u64 nf = 0; for (u64 f = fr; f; f &= f - 1) nf |= adj[__builtin_ctzll(f)]; nf &= ~seen; seen |= nf; fr = nf; }
  return seen == all;
}

static void print_g6(FILE *fp) {
  char buf[1024]; int p = 0; buf[p++] = 63 + n;
  int bit = 0, val = 0;
  for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
    val = (val << 1) | ((adj[i] >> j) & 1); bit++;
    if (bit == 6) { buf[p++] = 63 + val; bit = 0; val = 0; }
  }
  if (bit) { val <<= (6 - bit); buf[p++] = 63 + val; }
  buf[p] = 0; fprintf(fp, "%s", buf);
}
static int parse_g6(const char *s) {
  const unsigned char *p = (const unsigned char *)s;
  n = *p++ - 63;
  for (int i = 0; i < n; i++) adj[i] = 0;
  int bit = 0, val = 0;
  for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
    if (bit == 0) { val = *p++ - 63; bit = 6; }
    bit--;
    if ((val >> bit) & 1) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; }
  }
  return n;
}

static u64 rs;
static inline u64 rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

// score: gamma2 - (rhs+1), but cap expensive computation: compute gamma2 exactly.
static double score(int *g_out, int *rhs_out) {
  int M, q, a;
  int rhs = rhs_ceil(&M, &q, &a);
  int g = gamma2();
  *g_out = g; *rhs_out = rhs;
  // secondary smooth term: prefer smaller M*(q+a) and larger g
  return (double)(g - (rhs + 1));
}

int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "-g")) { // batch: print gamma2 per graph6 line
    char line[4096];
    while (fgets(line, sizeof line, stdin)) { line[strcspn(line, "\r\n")] = 0; if (!*line) continue; parse_g6(line); printf("%s %d\n", line, gamma2()); }
    return 0;
  }
  if (argc > 1 && !strcmp(argv[1], "-s")) { // fixed degree sequence: -s iters seed d1,d2,...
    long iters = atol(argv[2]); rs = strtoull(argv[3], 0, 10) * 2654435761ULL + 88172645463325252ULL;
    int deg[MAXN]; n = 0; char *p = argv[4];
    while (*p) { deg[n++] = strtol(p, &p, 10); if (*p == ',') p++; }
    // Havel-Hakimi
    for (int i = 0; i < n; i++) adj[i] = 0;
    int rem[MAXN]; for (int i = 0; i < n; i++) rem[i] = deg[i];
    for (;;) {
      int v = -1; for (int i = 0; i < n; i++) if (rem[i] > 0 && (v < 0 || rem[i] > rem[v])) v = i;
      if (v < 0) break;
      int d = rem[v]; rem[v] = 0;
      for (int c = 0; c < d; c++) {
        int u = -1; for (int i = 0; i < n; i++) if (i != v && rem[i] > 0 && !((adj[v] >> i) & 1) && (u < 0 || rem[i] > rem[u])) u = i;
        if (u < 0) { fprintf(stderr, "not graphical\n"); return 1; }
        adj[v] |= 1ULL << u; adj[u] |= 1ULL << v; rem[u]--;
      }
    }
    int M, q, a; int rhs = rhs_ceil(&M, &q, &a); int T = rhs + 1;
    u64 save[MAXN]; int conn = connected(); int g = conn ? gamma2() : -1; int best = -1;
    for (long it = 0; it < iters; it++) {
      double temp = 0.6 * pow(0.05 / 0.6, (double)it / iters);
      int A = rnd() % n, C = rnd() % n; if (A == C) continue;
      int r = rnd() % pc(adj[A]); u64 x = adj[A]; while (r--) x &= x - 1; int B = __builtin_ctzll(x);
      r = rnd() % pc(adj[C]); x = adj[C]; while (r--) x &= x - 1; int Dd = __builtin_ctzll(x);
      if (B == C || Dd == A || B == Dd || ((adj[A] >> Dd) & 1) || ((adj[C] >> B) & 1)) continue;
      memcpy(save, adj, sizeof(u64) * n);
      adj[A] &= ~(1ULL << B); adj[B] &= ~(1ULL << A); adj[C] &= ~(1ULL << Dd); adj[Dd] &= ~(1ULL << C);
      adj[A] |= 1ULL << Dd; adj[Dd] |= 1ULL << A; adj[C] |= 1ULL << B; adj[B] |= 1ULL << C;
      int c2 = connected(); int g2 = c2 ? gamma2() : g - 1; // disconnected: allowed transiently with penalty
      if (!c2) { memcpy(adj, save, sizeof(u64) * n); continue; }
      if (g2 >= g || urand() < exp((g2 - g) / temp)) {
        g = g2;
        if (g > best) { best = g; printf("it=%ld g2=%d T=%d ", it, g, T); print_g6(stdout); printf("\n"); fflush(stdout); }
        if (g >= T) { printf("COUNTEREXAMPLE "); print_g6(stdout); printf(" g2=%d rhs_ceil=%d n=%d\n", g, rhs, n); return 0; }
      } else memcpy(adj, save, sizeof(u64) * n);
    }
    printf("final best=%d T=%d M=%d q=%d a=%d\n", best, T, M, q, a);
    return 0;
  }
  if (argc < 4) { fprintf(stderr, "usage: sa389 n iters seed [init.g6]\n"); return 1; }
  n = atoi(argv[1]); long iters = atol(argv[2]); rs = strtoull(argv[3], 0, 10) * 2654435761ULL + 88172645463325252ULL;
  if (argc > 4) parse_g6(argv[4]);
  else {
    // random connected graph: random tree + extra edges, degrees spread
    for (int i = 0; i < n; i++) adj[i] = 0;
    for (int i = 1; i < n; i++) { int j = rnd() % i; adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; }
    int extra = n + rnd() % (2 * n);
    for (int e = 0; e < extra; e++) { int i = rnd() % n, j = rnd() % n; if (i != j) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; } }
  }
  int g, rhs;
  double cur = score(&g, &rhs), best = cur;
  double T0 = 1.0, T1 = 0.05;
  u64 save[MAXN];
  time_t t0 = time(0);
  for (long it = 0; it < iters; it++) {
    double temp = T0 * pow(T1 / T0, (double)it / iters);
    memcpy(save, adj, sizeof(u64) * n);
    int mv = rnd() % 3;
    if (mv == 0) { // toggle edge
      int i = rnd() % n, j = rnd() % n; if (i == j) continue;
      adj[i] ^= 1ULL << j; adj[j] ^= 1ULL << i;
    } else if (mv == 1) { // move endpoint: edge (i,j) -> (i,k)
      int i = rnd() % n; if (!adj[i]) continue;
      int cnt = pc(adj[i]); int r = rnd() % cnt; u64 x = adj[i]; while (r--) x &= x - 1; int j = __builtin_ctzll(x);
      int k = rnd() % n; if (k == i || ((adj[i] >> k) & 1)) continue;
      adj[i] &= ~(1ULL << j); adj[j] &= ~(1ULL << i); adj[i] |= 1ULL << k; adj[k] |= 1ULL << i;
    } else { // double edge swap (degree preserving)
      int a = rnd() % n, c = rnd() % n; if (a == c || !adj[a] || !adj[c]) continue;
      int r = rnd() % pc(adj[a]); u64 x = adj[a]; while (r--) x &= x - 1; int b = __builtin_ctzll(x);
      r = rnd() % pc(adj[c]); x = adj[c]; while (r--) x &= x - 1; int d = __builtin_ctzll(x);
      if (b == c || d == a || b == d || ((adj[a] >> d) & 1) || ((adj[c] >> b) & 1)) continue;
      adj[a] &= ~(1ULL << b); adj[b] &= ~(1ULL << a); adj[c] &= ~(1ULL << d); adj[d] &= ~(1ULL << c);
      adj[a] |= 1ULL << d; adj[d] |= 1ULL << a; adj[c] |= 1ULL << b; adj[b] |= 1ULL << c;
    }
    if (!connected()) { memcpy(adj, save, sizeof(u64) * n); continue; }
    int g2, r2;
    double s = score(&g2, &r2);
    if (s >= cur || urand() < exp((s - cur) / temp)) {
      cur = s; g = g2; rhs = r2;
      if (s > best) {
        best = s;
        printf("it=%ld best=%.0f g2=%d rhs=%d ", it, best, g, rhs); print_g6(stdout); printf("\n"); fflush(stdout);
      }
      if (s >= 0) {
        printf("COUNTEREXAMPLE "); print_g6(stdout); printf(" g2=%d rhs_ceil=%d n=%d\n", g, rhs, n); fflush(stdout);
        return 0;
      }
    } else memcpy(adj, save, sizeof(u64) * n);
  }
  printf("final best=%.0f nodes=%ld time=%lds\n", best, nodes, (long)(time(0) - t0));
  return 0;
}
