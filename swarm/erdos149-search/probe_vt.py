#!/usr/bin/env python3
"""Probe vertex-transitive 4-regular (and Delta<=4) Cayley graphs: circulants C_n(a,b),
Cayley graphs on Z_p x Z_q and dihedral groups. For each: exact sq (SAT) if DSATUR > threshold,
otherwise record DSATUR upper bound. Reports max exact sq found and any graph with sq >= 21.
usage: probe_vt.py NMAX
"""
import sys, itertools, time
import networkx as nx
from sat_verify import conflict_graph, colourable


def dsatur(H):
    if H.number_of_nodes() == 0:
        return 0
    c = nx.coloring.greedy_color(H, strategy='saturation_largest_first')
    return max(c.values()) + 1


def exact(H, ub):
    k = ub
    while k > 0 and colourable(H, k - 1, 'cadical153'):
        k -= 1
    return k


def cayley(elems, op, inv, S):
    G = nx.Graph()
    G.add_nodes_from(elems)
    for g in elems:
        for s in S:
            h = op(g, s)
            if h != g:
                G.add_edge(g, h)
    return G


def gens(NMAX):
    # circulants
    for n in range(5, NMAX + 1):
        for a, b in itertools.combinations(range(1, n // 2 + 1), 2):
            G = nx.circulant_graph(n, [a, b])
            if max(d for _, d in G.degree()) <= 4 and nx.is_connected(G):
                yield f'circ({n};{a},{b})', G
    # Z_p x Z_q, S = {±x, ±y}
    for p in range(2, NMAX + 1):
        for q in range(p, NMAX // p + 1):
            el = [(i, j) for i in range(p) for j in range(q)]
            op = lambda g, s, p=p, q=q: ((g[0] + s[0]) % p, (g[1] + s[1]) % q)
            seen = set()
            for x in el[1:]:
                for y in el[1:]:
                    if x >= y:
                        continue
                    S = {x, ((-x[0]) % p, (-x[1]) % q), y, ((-y[0]) % p, (-y[1]) % q)}
                    G = cayley(el, op, None, S)
                    if max(d for _, d in G.degree()) > 4 or not nx.is_connected(G):
                        continue
                    key = nx.weisfeiler_lehman_graph_hash(G)
                    if key in seen:
                        continue
                    seen.add(key)
                    yield f'ZxZ({p},{q};{x},{y})', G
    # dihedral D_k (order 2k): elements (r,f): r^i f^f ; S from rotations & reflections
    for k in range(3, NMAX // 2 + 1):
        el = [(i, f) for i in range(k) for f in range(2)]
        def op(g, s, k=k):
            i, f = g; j, e = s
            return ((i + (j if f == 0 else -j)) % k, f ^ e)
        def inv(s, k=k):
            j, e = s
            return ((-j) % k, 0) if e == 0 else s
        seen = set()
        cands = el[1:]
        for T in itertools.combinations(cands, 2):
            for T2 in [T] + [tuple(T) + (t,) for t in cands if t not in T]:
                S = set()
                for s in T2:
                    S.add(s); S.add(inv(s))
                if len(S) > 4:
                    continue
                G = cayley(el, op, inv, S)
                if max(d for _, d in G.degree()) > 4 or not nx.is_connected(G):
                    continue
                key = nx.weisfeiler_lehman_graph_hash(G)
                if key in seen:
                    continue
                seen.add(key)
                yield f'Dih({k};{sorted(S)})', G


def main():
    NMAX = int(sys.argv[1])
    t0 = time.time()
    best = 0; cnt = 0; hard = 0; top = []
    for name, G in gens(NMAX):
        cnt += 1
        E, H = conflict_graph(G)
        ub = dsatur(H)
        if ub <= 16:
            continue
        hard += 1
        s = exact(H, ub)
        if s >= 17:
            top.append((s, name, nx.to_graph6_bytes(G, header=False).decode().strip()))
        best = max(best, s)
        if s >= 21:
            print('COUNTEREXAMPLE', name, top[-1][2], flush=True)
    top.sort(reverse=True)
    print(f'# probe_vt NMAX={NMAX}: graphs {cnt}, DSATUR>16: {hard}, max exact sq among those {best}, time {time.time()-t0:.0f}s')
    for t in top[:30]:
        print(*t)


if __name__ == '__main__':
    main()
