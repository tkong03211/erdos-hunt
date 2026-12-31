"""Exact CEGAR search over a whole degree *profile* (M, q, a) for WOWII 389a.

Decides: is there a connected graph on n vertices with
   max degree multiplicity <= M,  d_k <= q (k = ceil(n/4) unless overridden),
   #{v : deg v <= 2} <= a,   and gamma_2 >= T := M*(q+a) ?
Any counterexample to the ceil variant (or main, when 4|n) whose exact parameters are
(M,q,a) satisfies this (its gamma_2 >= M(q+a) = RHS+1).  UNSAT => none with these parameters.

Encoding: edge vars e_uv; per-vertex full totalizer o_v[j] <=> deg(v) >= j; vertices are
sorted by degree (o_v[j] -> o_{v+1}[j]); multiplicity <= M via deg(v+M) >= deg(v)+1;
gamma_2 >= T and connectivity added lazily (cuts).
Usage: python cegar2.py n M q a [k]
"""
import sys, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from cegar import two_dom_set, components

def totalizer(lits, pool, clauses):
    """Return list r[1..m] (index 0 unused, None) with r[j] <=> sum(lits) >= j."""
    if len(lits) == 1:
        return [None, lits[0]]
    mid = len(lits) // 2
    A = totalizer(lits[:mid], pool, clauses)
    B = totalizer(lits[mid:], pool, clauses)
    p, q = len(A) - 1, len(B) - 1
    m = p + q
    R = [None] + [pool.id() for _ in range(m)]
    for i in range(p + 1):
        for j in range(q + 1):
            # a_i & b_j -> r_{i+j}
            if i + j >= 1:
                c = [R[i + j]]
                if i: c.append(-A[i])
                if j: c.append(-B[j])
                clauses.append(c)
            # r_{i+j+1} -> a_{i+1} | b_{j+1}
            if i + j + 1 <= m:
                c = [-R[i + j + 1]]
                if i + 1 <= p: c.append(A[i + 1])
                if j + 1 <= q: c.append(B[j + 1])
                clauses.append(c)
    return R

def two_dom_sets(n, adj, t, limit):
    """Up to `limit` distinct 2-dominating sets of size <= t (blocking clauses)."""
    from pysat.card import CardEnc, EncType
    pool = IDPool()
    x = [pool.id(("x", v)) for v in range(n)]
    cl = []
    for v in range(n):
        nb = sorted(adj[v])
        if len(nb) < 2:
            cl.append([x[v]]); continue
        for u in nb:
            cl.append([x[v]] + [x[w] for w in nb if w != u])
    card = CardEnc.atmost(lits=x, bound=t, vpool=pool, encoding=EncType.seqcounter)
    out = []
    with Cadical153(bootstrap_with=cl + card.clauses) as s:
        while len(out) < limit and s.solve():
            m = set(l for l in s.get_model() if l > 0)
            D = [v for v in range(n) if x[v] in m]
            out.append(D)
            s.add_clause([-x[v] for v in D])   # block D and its supersets
    return out

def run(n, M, q, a, k=None, verbose=True, T=None, timeout=None, multi=20, indep=True):
    if k is None:
        k = (n + 3) // 4
    if T is None:
        T = M * (q + a)
    pool = IDPool()
    E = {}
    for u in range(n):
        for v in range(u + 1, n):
            E[(u, v)] = E[(v, u)] = pool.id(("e", u, v))
    cl = []
    O = []
    for v in range(n):
        O.append(totalizer([E[(v, u)] for u in range(n) if u != v], pool, cl))
    def o(v, j):  # literal for deg(v) >= j ; j>=1
        return O[v][j]
    for v in range(n):
        cl.append([o(v, 1)])
        if v + 1 < n:
            for j in range(1, n):
                cl.append([-o(v, j), o(v + 1, j)])
    if a < n:
        cl.append([o(a, 3)])          # vertices a..n-1 have degree >= 3
    if q + 1 <= n - 1:
        cl.append([-o(k - 1, q + 1)])  # d_k <= q
    for v in range(n - M):
        w = v + M
        cl.append([o(w, 1)])
        for j in range(1, n - 1):
            cl.append([-o(v, j), o(w, j + 1)])
        cl.append([-o(v, n - 1)])     # deg(v)=n-1 would need deg(w)>=n
    if indep:
        # gamma_2 >= T forces: every set S of n-T+1 vertices of degree >= 2 spans an edge
        # (else V \ S is 2-dominating of size T-1). Vertices a..n-1 have degree >= 3.
        import itertools
        hi = list(range(a, n))
        sz = n - T + 1
        if 0 < sz <= len(hi):
            from math import comb
            if comb(len(hi), sz) <= 200000:
                for S in itertools.combinations(hi, sz):
                    cl.append([E[(u, v)] for u, v in itertools.combinations(S, 2)])
    s = Cadical153(bootstrap_with=cl)
    it = 0; ncuts = 0; nconn = 0; t0 = time.time()
    while True:
        it += 1
        if timeout and time.time() - t0 > timeout:
            if verbose: print(f"TIMEOUT after {it} iters {ncuts} cuts", flush=True)
            return "timeout", it, ncuts
        if not s.solve():
            if verbose:
                print(f"UNSAT n={n} M={M} q={q} a={a} k={k} T={T}: {it} iters, {ncuts} D-cuts, {nconn} conn-cuts, {time.time()-t0:.1f}s", flush=True)
            return None, it, ncuts
        m = set(l for l in s.get_model() if l > 0)
        adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if E[(u, v)] in m:
                    adj[u].add(v); adj[v].add(u)
        comps = components(n, adj)
        if len(comps) > 1:
            for C in comps:
                Cs = set(C)
                s.add_clause([E[(u, v)] for u in C for v in range(n) if v not in Cs])
            nconn += 1
            continue
        Ds_list = two_dom_sets(n, adj, T - 1, multi)
        D = Ds_list[0] if Ds_list else None
        if D is None:
            if verbose:
                print(f"FOUND n={n} M={M} q={q} a={a} k={k} T={T} after {it} iters", flush=True)
                print("adj", [sorted(x) for x in adj], flush=True)
            return adj, it, ncuts
        for D in Ds_list:
            Ds = set(D)
            ys = []
            for v in range(n):
                if v in Ds:
                    continue
                y = pool.id(("y", ncuts, v))
                ys.append(y)
                nb = [E[(v, u)] for u in D]
                for i in range(len(nb)):
                    for j in range(i + 1, len(nb)):
                        s.add_clause([-y, -nb[i], -nb[j]])
            s.add_clause(ys)
            ncuts += 1
        if verbose and ncuts % 1000 == 0:
            print(f"  iter {it} cuts {ncuts} {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:]]
    run(*args)
