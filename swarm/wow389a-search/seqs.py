"""Enumerate degree sequences that could possibly host a counterexample to 389a (ceil).

A sorted sequence d_1<=...<=d_n (n>2, all d_i>=1) with M = max multiplicity, q = d_k
(k = ceil(n/4)), a = #{d_i <= 2}, T = M*(q+a) survives iff
  * it is graphical (Erdos-Gallai), d_i <= n-1, and
  * floor(min_p E_d(p)) >= T, where E_d(p) = sum_i f(d_i,p) is the random-set+alteration
    upper bound on gamma_2 (see profile_bound.py).
Any counterexample graph has a surviving degree sequence.
"""
import math, sys

PGRID = [i / 200 for i in range(1, 200)]

def f(d, p):
    return p + (1 - p) * ((1 - p) ** d + d * p * (1 - p) ** (d - 1))

FT = {}
def ftab(n):
    if n not in FT:
        FT[n] = [[f(d, p) for p in PGRID] for d in range(n)]
    return FT[n]

def graphical(seq):
    s = sorted(seq, reverse=True)
    if sum(s) % 2:
        return False
    n = len(s)
    for r in range(1, n + 1):
        lhs = sum(s[:r])
        rhs = r * (r - 1) + sum(min(x, r) for x in s[r:])
        if lhs > rhs:
            return False
    return True

def stats(seq):
    n = len(seq)
    s = sorted(seq)
    k = (n + 3) // 4
    M = max(s.count(x) for x in s)
    q = s[k - 1]
    a = sum(1 for x in s if x <= 2)
    return M, q, a, M * (q + a)

def enum(n, Mmax=None):
    """Yield surviving sorted sequences of length n."""
    tab = ftab(n)
    k = (n + 3) // 4
    res = []
    if Mmax is None:
        Mmax = n - 1
    for M in range(2, Mmax + 1):
        # recursive: build nondecreasing seq with each value <= M times
        seq = []
        def lower_rest(pos, last, cnt_last):
            # pointwise minimum completion from position pos given last value & its count
            out = []
            v, c = last, cnt_last
            for _ in range(pos, n):
                if c >= M:
                    v, c = v + 1, 0
                out.append(v)
                c += 1
            return out
        def rec(pos, last, cnt_last, Esum):
            # Esum: list over p of sum f(seq_i,p)
            if pos == n:
                s = seq
                if max(s.count(x) for x in s) != M:
                    return
                Mx, q, a, T = stats(s)
                E = min(Esum)
                if math.floor(E + 1e-9) >= T and graphical(s):
                    res.append((tuple(s), M, q, a, T, round(E, 3)))
                return
            # candidate values for seq[pos]
            vmin = max(1, last)
            for v in range(vmin, n):
                c = cnt_last + 1 if v == last else 1
                if c > M:
                    continue
                seq.append(v)
                # current partial stats lower bound for T: q >= seq[k-1] if pos>=k-1,
                # a determined once v>=3.
                comp = lower_rest(pos + 1, v, c)
                if comp and comp[-1] > n - 1:
                    # every completion needs a degree > n-1: infeasible (also for larger v>=3)
                    seq.pop()
                    if v >= 3:
                        break
                    continue
                full = seq + comp
                a = sum(1 for x in full if x <= 2)
                q = full[k - 1]
                Tlb = M * (q + a)  # T for completion; any other completion has q>=, a same-or-?
                # a can only decrease if later entries >2 -- the completion is pointwise minimal,
                # so it maximises a; but T is increasing in q and a... use safe bound:
                a_fixed = sum(1 for x in seq if x <= 2)
                q_lb = full[k - 1]
                Tsafe = M * (q_lb + a_fixed)
                Eub = [Esum[j] + tab[v][j] + sum(tab[x][j] for x in comp) for j in range(len(PGRID))]
                if math.floor(min(Eub) + 1e-9) < Tsafe:
                    seq.pop()
                    # larger v only lowers E and raises q; a_fixed is unchanged once v>=3
                    if v >= 3:
                        break
                    continue
                Enew = [Esum[j] + tab[v][j] for j in range(len(PGRID))]
                rec(pos + 1, v, c, Enew)
                seq.pop()
        rec(0, 0, 0, [0.0] * len(PGRID))
    return res

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        r = enum(n)
        print(f"n={n} surviving_sequences={len(r)}", flush=True)
        for x in r:
            print("  ", x, flush=True)
