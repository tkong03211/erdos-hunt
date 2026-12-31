// WOWII 389a evaluator mirroring the formal-conjectures Lean definitions.
//   degreeSequence G   = degrees sorted nondecreasing (List.sort (<=))
//   sortedDegree G k   = degreeSequence.getD (k-1) 0   (k-1 is 0-based; Nat subtraction)
//   degreeSequenceMultiplicity = max over d in seq of count(d)
//   A2 = {v | deg v <= 2}
//   IsKDominating 2 D  = forall v notin D, 2 <= |N(v) cap D|
//   kDominationNumber 2 = min |D|
//   main  (4|n): gamma2 <= M*(d_{n/4} + |A2|) - 1
//   ceil       : gamma2 <= M*(d_{(n+3)/4} + |A2|) - 1
//   floor      : gamma2 <= M*(d_{max 1 (n/4)} + |A2|) - 1
// Reads graph6 lines on stdin. Prints violations of ceil (and main when 4|n);
// with -f also checks floor (validation). Connectedness assumed (use geng -c).
// Usage: eval389 [-f] [-a]   (-a: print every graph's stats)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 64
typedef uint64_t u64;
static int n;
static u64 adj[MAXN];
static int deg[MAXN];

static int parse_g6(const char *s) {
  const unsigned char *p = (const unsigned char *)s;
  if (*p == '>') return -1;
  int N = *p++ - 63;
  if (N > 62) return -1;
  n = N;
  for (int i = 0; i < n; i++) adj[i] = 0;
  int bit = 0, val = 0;
  for (int j = 1; j < n; j++)
    for (int i = 0; i < j; i++) {
      if (bit == 0) { val = *p++ - 63; bit = 6; }
      bit--;
      if ((val >> bit) & 1) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; }
    }
  return n;
}

// ---- exact: does a 2-dominating set of size <= t exist? ----
// DFS over vertices in order; state: in-set mask, out-set mask.
static int order[MAXN];
static int pos_of[MAXN];
static u64 later_mask[MAXN + 1]; // vertices at order positions >= i
static int best;

static int feasible_out(u64 in, u64 decided, int v) {
  // v is out: needs 2 nbrs in D; possible nbrs = in or undecided
  u64 nb = adj[v];
  int c = __builtin_popcountll(nb & in);
  if (c >= 2) return 1;
  int u = __builtin_popcountll(nb & ~decided);
  return c + u >= 2;
}

static int dfs(int i, u64 in, u64 out, int sz, int t) {
  if (sz > t) return 0;
  u64 decided = in | out;
  // check all out vertices still feasible
  u64 o = out;
  // lower bound: each out vertex needing more nbrs... simple check
  while (o) {
    int v = __builtin_ctzll(o); o &= o - 1;
    if (!feasible_out(in, decided, v)) return 0;
  }
  if (i == n) return 1;
  int v = order[i];
  u64 bit = 1ULL << v;
  // try out first (keeps sets small), then in
  if (dfs(i + 1, in, out | bit, sz, t)) return 1;
  if (sz + 1 <= t && dfs(i + 1, in | bit, out, sz + 1, t)) return 1;
  return 0;
}

static int has2dom(int t) {
  // order: vertices sorted by degree ascending (low-degree constraints decided early)
  for (int i = 0; i < n; i++) order[i] = i;
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
      if (deg[order[j]] < deg[order[i]]) { int x = order[i]; order[i] = order[j]; order[j] = x; }
  // vertices of degree <=1 must be in D
  u64 in = 0; int sz = 0;
  for (int i = 0; i < n; i++) if (deg[i] < 2) { in |= 1ULL << i; sz++; }
  if (sz > t) return 0;
  int k = 0;
  int ord2[MAXN];
  for (int i = 0; i < n; i++) if (!((in >> order[i]) & 1)) ord2[k++] = order[i];
  // run dfs over remaining
  int m = k;
  // temporarily reuse order with offset
  int saved_n = n;
  (void)saved_n;
  // simple wrapper: dfs over ord2
  // implement iterative via recursion with custom order
  for (int i = 0; i < m; i++) order[i] = ord2[i];
  // dfs uses i==n termination; emulate by setting a local count
  // (we copy into a struct-less approach: pad order with fixed in-vertices handled)
  // To keep code simple, append forced vertices at end as "in" already: dfs terminates at m.
  extern int dfs_m(int i, int m, u64 in, u64 out, int sz, int t);
  return dfs_m(0, m, in, 0, sz, t);
}

int dfs_m(int i, int m, u64 in, u64 out, int sz, int t) {
  if (sz > t) return 0;
  u64 decided = in | out;
  u64 o = out;
  while (o) {
    int v = __builtin_ctzll(o); o &= o - 1;
    if (!feasible_out(in, decided, v)) return 0;
  }
  if (i == m) return 1;
  int v = order[i];
  u64 bit = 1ULL << v;
  if (dfs_m(i + 1, m, in, out | bit, sz, t)) return 1;
  if (sz + 1 <= t && dfs_m(i + 1, m, in | bit, out, sz + 1, t)) return 1;
  return 0;
}

static int greedy_ub(void) {
  // greedy: repeatedly add vertex that most reduces deficiency
  u64 in = 0; int need[MAXN];
  for (int i = 0; i < n; i++) need[i] = 2;
  int sz = 0;
  for (;;) {
    int tot = 0;
    for (int i = 0; i < n; i++) if (!((in >> i) & 1)) tot += need[i] > 0 ? need[i] : 0;
    if (tot == 0) return sz;
    int bv = -1, bs = -1;
    for (int v = 0; v < n; v++) {
      if ((in >> v) & 1) continue;
      int s = need[v] > 0 ? need[v] : 0;
      u64 nb = adj[v] & ~in;
      while (nb) { int u = __builtin_ctzll(nb); nb &= nb - 1; if (need[u] > 0) s++; }
      if (s > bs) { bs = s; bv = v; }
    }
    in |= 1ULL << bv; sz++;
    u64 nb = adj[bv];
    while (nb) { int u = __builtin_ctzll(nb); nb &= nb - 1; need[u]--; }
  }
}

static int gamma2(void) {
  int ub = greedy_ub();
  int g = ub;
  while (g > 0 && has2dom(g - 1)) g--;
  return g;
}

static int cmpint(const void *a, const void *b) { return *(int *)a - *(int *)b; }

int main(int argc, char **argv) {
  int dofloor = 0, all = 0;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "-f")) dofloor = 1;
    if (!strcmp(argv[i], "-a")) all = 1;
  }
  char line[4096];
  long cnt = 0, vceil = 0, vmain = 0, vfloor = 0, exact_calls = 0;
  long best_gap_ceil = -1000;
  while (fgets(line, sizeof line, stdin)) {
    line[strcspn(line, "\r\n")] = 0;
    if (parse_g6(line) < 0) continue;
    cnt++;
    int sd[MAXN], a2 = 0;
    for (int i = 0; i < n; i++) { deg[i] = __builtin_popcountll(adj[i]); sd[i] = deg[i]; if (deg[i] <= 2) a2++; }
    qsort(sd, n, sizeof(int), cmpint);
    int M = 0;
    for (int i = 0; i < n; i++) { int c = 0; for (int j = 0; j < n; j++) if (sd[j] == sd[i]) c++; if (c > M) M = c; }
#define SDEG(k) ( ((k) == 0 ? 0 : (k) - 1) < n ? sd[(k) == 0 ? 0 : (k) - 1] : 0 )
    int kc = (n + 3) / 4, kf = n / 4 < 1 ? 1 : n / 4;
    int rhs_c = M * (SDEG(kc) + a2) - 1;
    int rhs_f = M * (SDEG(kf) + a2) - 1;
    int thr = dofloor ? (rhs_f < rhs_c ? rhs_f : rhs_c) : rhs_c;
    int ub = greedy_ub();
    int g = -1;
    if (all) { g = gamma2(); }
    else if (ub > thr) {
      exact_calls++;
      if (!has2dom(thr)) g = gamma2(); // violation of at least thr
    }
    if (g >= 0) {
      int gap = g - rhs_c;
      if (gap > best_gap_ceil) best_gap_ceil = gap;
      int vc = g > rhs_c, vf = g > rhs_f, vm = (n % 4 == 0) && vc;
      vceil += vc; vfloor += vf; vmain += vm;
      if (all || vc || (dofloor && vf))
        printf("%s n=%d M=%d qc=%d qf=%d A2=%d g2=%d rhs_ceil=%d rhs_floor=%d%s%s%s\n", line, n, M,
               SDEG(kc), SDEG(kf), a2, g, rhs_c, rhs_f, vc ? " VIOL_CEIL" : "", vm ? " VIOL_MAIN" : "",
               vf ? " VIOL_FLOOR" : "");
    }
  }
  fprintf(stderr, "graphs=%ld exact_calls=%ld viol_ceil=%ld viol_main=%ld viol_floor=%ld\n", cnt, exact_calls,
          vceil, vmain, vfloor);
  return 0;
}
