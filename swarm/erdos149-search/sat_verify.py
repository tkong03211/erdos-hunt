#!/usr/bin/env python3
"""Independent strong-chromatic-index computation via SAT (pysat), for cross-checking sqcheck.c.

Conflict relation (Lean: SimpleGraph.StronglyIndependent): distinct edges e,f conflict iff
some endpoint of e equals or is adjacent to some endpoint of f.

usage: sat_verify.py [--solver cadical153|glucose4|minisat22] < graphs.g6
   lines may be '<sq> <g6>' (as output by sqcheck -t) -- then the claimed sq is checked.
"""
import sys, itertools, argparse
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc


def conflict_graph(G):
    E = [tuple(e) for e in G.edges()]
    H = nx.Graph()
    H.add_nodes_from(range(len(E)))
    for i, j in itertools.combinations(range(len(E)), 2):
        if any(u == v or G.has_edge(u, v) for u in E[i] for v in E[j]):
            H.add_edge(i, j)
    return E, H


def colourable(H, k, solver):
    if H.number_of_nodes() == 0:
        return True
    if k <= 0:
        return False
    clique = max(nx.find_cliques(H), key=len)
    if len(clique) > k:
        return False
    var = lambda v, c: v * k + c + 1
    with Solver(name=solver) as s:
        for v in H.nodes():
            s.add_clause([var(v, c) for c in range(k)])
        for u, v in H.edges():
            for c in range(k):
                s.add_clause([-var(u, c), -var(v, c)])
        for i, v in enumerate(clique):  # symmetry breaking
            s.add_clause([var(v, i)])
        return s.solve()


def sq(G, solver):
    E, H = conflict_graph(G)
    k = max((len(c) for c in nx.find_cliques(H)), default=0)
    while not colourable(H, k, solver):
        k += 1
    return k


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--solver', default='cadical153')
    a = ap.parse_args()
    bad = 0; cnt = 0
    for line in sys.stdin:
        parts = line.split()
        if not parts:
            continue
        g6 = parts[-1]
        claimed = int(parts[0]) if len(parts) > 1 and parts[0].isdigit() else None
        G = nx.from_graph6_bytes(g6.encode())
        s = sq(G, a.solver)
        cnt += 1
        ok = claimed is None or claimed == s
        if not ok:
            bad += 1
        print(s, g6, 'maxdeg', max(d for _, d in G.degree()), '' if ok else f'MISMATCH claimed {claimed}')
    print(f'# checked {cnt}, mismatches {bad}', file=sys.stderr)


if __name__ == '__main__':
    main()
