"""Degree-sequence filter for WOWII 389a (main / ceil).

Theorem (probabilistic, see REPORT.md section 3): for every graph G and every p in (0,1),
    gamma_2(G) <= F_p(G) := a + sum_{v : deg v >= 3} h_p(deg v),
    h_p(d) = min(1, p + (1-p) * [(1-p)^d + d p (1-p)^(d-1)]),
where a = #{v : deg v <= 2}.  (Put every vertex of degree <= 2, and every vertex with
h_p(d) = 1, into D; put every other vertex into D independently with probability p; then add
each vertex that has fewer than two neighbours in D.)

Hence if min_p F_p < m (q + a), the conjecture holds for EVERY realisation of the degree
sequence, and that sequence can be discarded by a counterexample search.

Usage:  python filter.py ceil 3 3 4 4 5 5 ...   (or 'main'); prints F, RHS+1 and verdict.
"""
import sys


def h(p, d):
    if d <= 2:
        return 1.0
    g = (1 - p) ** d + d * p * (1 - p) ** (d - 1)
    return min(1.0, p + (1 - p) * g)


def F(degs, grid=2000):
    return min(sum(h(i / grid, d) for d in degs) for i in range(1, grid))


def params(degs, mode):
    degs = sorted(degs)
    n = len(degs)
    m = max(degs.count(d) for d in set(degs))
    a = sum(1 for d in degs if d <= 2)
    k = (n + 3) // 4 if mode == "ceil" else max(1, n // 4)
    return n, m, degs[k - 1], a


def survives(degs, mode="ceil"):
    """True if the filter cannot exclude this degree sequence."""
    n, m, q, a = params(degs, mode)
    return F(degs) >= m * (q + a)


if __name__ == "__main__":
    mode = sys.argv[1]
    degs = [int(x) for x in sys.argv[2:]]
    n, m, q, a = params(degs, mode)
    f = F(degs)
    print(f"n={n} m={m} q={q} a={a} F={f:.3f} m(q+a)={m*(q+a)} ->",
          "EXCLUDED (no counterexample with this degree sequence)" if f < m * (q + a)
          else "survives filter")
