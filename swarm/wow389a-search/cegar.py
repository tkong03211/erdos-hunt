"""Exact search: is there a connected graph with a given degree sequence and gamma_2 >= T?

Counterexample-guided (CEGAR) SAT:
  vars e_{uv}; vertex i has degree seq[i] exactly (cardinality encoding).
  Loop: SAT -> graph G.
     if G disconnected: add cut clause (some edge leaves component C).
     else find a 2-dominating set D of size T-1 in G (SAT with fixed G). If none: G is a
       witness (gamma_2 >= T). Otherwise add "D is not 2-dominating":
       OR_{v notin D} y_{D,v},  y_{D,v} -> at most one of {e_{vu} : u in D}.
  UNSAT => no such graph (with this exact degree sequence, labelled by vertex order).
Usage: python cegar.py "3,3,4,4,5,5,6,6,7,7,8,8,9,9" T
"""
import sys, itertools, time
from pysat.solvers import Cadical153, Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def two_dom_set(n, adj, t):
    """Return a 2-dominating set of size <= t, or None. adj: list of sets."""
    pool = IDPool()
    x = [pool.id(("x", v)) for v in range(n)]
    cl = []
    for v in range(n):
        nb = sorted(adj[v])
        if len(nb) < 2:
            cl.append([x[v]])
            continue
        for u in nb:
            cl.append([x[v]] + [x[w] for w in nb if w != u])
    card = CardEnc.atmost(lits=x, bound=t, vpool=pool, encoding=EncType.seqcounter)
    with Cadical153(bootstrap_with=cl + card.clauses) as s:
        if s.solve():
            m = set(l for l in s.get_model() if l > 0)
            return [v for v in range(n) if x[v] in m]
    return None

def components(n, adj):
    seen = [False] * n
    comps = []
    for s in range(n):
        if seen[s]:
            continue
        st = [s]; seen[s] = True; c = []
        while st:
            v = st.pop(); c.append(v)
            for u in adj[v]:
                if not seen[u]:
                    seen[u] = True; st.append(u)
        comps.append(c)
    return comps

def run(seq, T, verbose=True, maxiter=10**7, multi=20):
    n = len(seq)
    pool = IDPool()
    E = {}
    for u in range(n):
        for v in range(u + 1, n):
            E[(u, v)] = E[(v, u)] = pool.id(("e", u, v))
    s = Cadical153()
    for v in range(n):
        lits = [E[(v, u)] for u in range(n) if u != v]
        enc = CardEnc.equals(lits=lits, bound=seq[v], vpool=pool, encoding=EncType.seqcounter)
        for c in enc.clauses:
            s.add_clause(c)
    # symmetry breaking (weak): among vertices of equal degree, none.
    it = 0; t0 = time.time(); ncuts = 0; nconn = 0
    while it < maxiter:
        it += 1
        if not s.solve():
            if verbose:
                print(f"UNSAT after {it} iters, {ncuts} D-cuts, {nconn} conn-cuts, {time.time()-t0:.1f}s", flush=True)
            return None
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
        from cegar2 import two_dom_sets
        DL = two_dom_sets(n, adj, T - 1, multi)
        D = DL[0] if DL else None
        if D is None:
            if verbose:
                print(f"FOUND after {it} iters: gamma2 >= {T}", flush=True)
            return adj
        # pad D to exactly T-1 (supersets of 2-dom sets are 2-dom; cut for padded is weaker,
        # so use D as found - fewer elements => stronger cut is NOT valid; keep D itself)
        for D in DL:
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
        if verbose and ncuts % 500 == 0:
            print(f"  iter {it} cuts {ncuts} {time.time()-t0:.1f}s", flush=True)
    return "timeout"

if __name__ == "__main__":
    seq = [int(x) for x in sys.argv[1].split(",")]
    T = int(sys.argv[2])
    r = run(seq, T)
    if isinstance(r, list):
        n = len(seq)
        print("adj", [sorted(a) for a in r])
