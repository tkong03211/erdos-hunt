#!/usr/bin/env python3
"""Emit graph6 of connected Cayley graphs with max degree <= 4 (degree = |S|, S = S^-1, 1 notin S)
on groups of order <= NMAX:  cyclic Z_n (circulants), Z_p x Z_q, dihedral D_k, and
metacyclic Z_n x| Z_m (x -> r x).  Pipe through `labelg -q | sort -u` to deduplicate.
usage: gen_cayley.py NMAX
"""
import sys, itertools
import networkx as nx


def emit(elems, mul, inv, S):
    idx = {g: i for i, g in enumerate(elems)}
    G = nx.Graph()
    G.add_nodes_from(range(len(elems)))
    for g in elems:
        for s in S:
            G.add_edge(idx[g], idx[mul(g, s)])
    if nx.is_connected(G) and max(d for _, d in G.degree()) <= 4:
        sys.stdout.write(nx.to_graph6_bytes(G, header=False).decode())


def all_S(elems, ident, inv):
    """inverse-closed connection sets of size 3 or 4"""
    nonid = [g for g in elems if g != ident]
    classes = []
    seen = set()
    for g in nonid:
        if g in seen:
            continue
        c = frozenset({g, inv(g)})
        seen |= c
        classes.append(c)
    for r in range(1, 5):
        for combo in itertools.combinations(classes, r):
            S = frozenset().union(*combo)
            if 3 <= len(S) <= 4:
                yield S


def group_generic(elems, ident, mul, inv):
    for S in all_S(elems, ident, inv):
        emit(elems, mul, inv, S)


def main():
    NMAX = int(sys.argv[1])
    for n in range(5, NMAX + 1):
        # cyclic
        el = list(range(n))
        group_generic(el, 0, lambda a, b, n=n: (a + b) % n, lambda a, n=n: (-a) % n)
        # Z_p x Z_q with p | q (other abelian groups up to iso are of this form for 2 factors)
        for p in range(2, n):
            if n % p == 0 and (n // p) % p == 0:
                q = n // p
                el = [(i, j) for i in range(p) for j in range(q)]
                group_generic(el, (0, 0), lambda a, b, p=p, q=q: ((a[0] + b[0]) % p, (a[1] + b[1]) % q),
                              lambda a, p=p, q=q: ((-a[0]) % p, (-a[1]) % q))
        # metacyclic Z_k x| Z_m: (a,i)*(b,j) = (a + r^i b, i+j), r^m = 1 mod k  (includes dihedral, r=-1)
        for m in range(2, n):
            if n % m:
                continue
            k = n // m
            if k < 3:
                continue
            for r in range(2, k):
                if pow(r, m, k) != 1 or __import__('math').gcd(r, k) != 1:
                    continue
                el = [(a, i) for a in range(k) for i in range(m)]
                def mul(x, y, k=k, m=m, r=r):
                    return ((x[0] + pow(r, x[1], k) * y[0]) % k, (x[1] + y[1]) % m)
                def inv(x, k=k, m=m, r=r):
                    i2 = (-x[1]) % m
                    return ((-pow(r, i2, k) * x[0]) % k, i2)
                group_generic(el, (0, 0), mul, inv)


if __name__ == '__main__':
    main()
