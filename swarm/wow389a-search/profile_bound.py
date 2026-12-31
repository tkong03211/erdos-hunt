"""Profile (degree-sequence) upper bound on gamma_2 via a random set + alteration.

Pick D0 by including each vertex independently w.p. p, then add every vertex v that is
not in D0 and has <= 1 neighbour in D0.  The result is 2-dominating and
  E|D| = sum_v f(d_v, p),  f(d,p) = p + (1-p) * [(1-p)^d + d p (1-p)^(d-1)].
f is non-increasing in d, so if the sorted degrees dominate a vector w pointwise,
gamma_2 <= min_p sum_i f(w_i, p).

For a counterexample to 389a (ceil, or main when 4|n) with parameters
M (max multiplicity), q = d_k (k = ceil(n/4)), a = |{deg <= 2}|, we need
gamma_2 >= M*(q+a).  Pointwise lower bound on sorted degrees:
  positions 1..a: values in {1,2}, each value <= M times -> w_i = 1 + floor((i-1)/M)
  positions a+1..n: values >= 3, each value <= M times -> w_i >= 3 + floor((i-a-1)/M)
  positions >= k: w_i >= q.
Also a < k unless q <= 2, etc. We enumerate all (M,q,a) and report which survive.
"""
import math, sys

def f(d, p):
    return p + (1 - p) * ((1 - p) ** d + d * p * (1 - p) ** (d - 1))

def minE(w):
    best = float(len(w))
    # golden/grid search on p
    for i in range(1, 400):
        p = i / 400
        e = sum(f(d, p) for d in w)
        if e < best:
            best = e
    return best

def surviving(n):
    k = (n + 3) // 4
    out = []
    for M in range(2, n):
        for a in range(0, min(2 * M, n) + 1):
            for q in range(1, n):
                rhs1 = M * (q + a)
                if rhs1 > n - 1:  # gamma_2 <= n-1 for connected n>=3 (not all-in needed)
                    break
                # consistency of q and a
                if q <= 2 and a < k:
                    continue
                if q >= 3 and a >= k:
                    continue
                w = []
                ok = True
                for i in range(1, n + 1):
                    if i <= a:
                        x = 1 + (i - 1) // M
                    else:
                        x = 3 + (i - a - 1) // M
                    if i >= k:
                        x = max(x, q)
                    if i <= k:
                        # d_i <= q for i <= k
                        if x > q:
                            ok = False
                            break
                    if x > n - 1:
                        ok = False
                        break
                    w.append(x)
                if not ok:
                    continue
                E = minE(w)
                if math.floor(E + 1e-9) >= rhs1:
                    out.append((M, q, a, rhs1, round(E, 3)))
    return out

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        s = surviving(n)
        print(n, len(s), s[:12], flush=True)
