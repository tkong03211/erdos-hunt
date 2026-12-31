"""Degree-preserving annealing on degree sequences that survive the random-set bound.
For each n and each surviving (M,q,a) profile: take the pointwise-minimal sequence and up to
R random perturbations (raising a few top degrees) that still survive and are graphical;
run `sa389 -s` (double-edge swaps, exact gamma2) with several seeds.
Usage: python seq_sa_batch.py nlo nhi R seeds iters outfile
"""
import sys, random, subprocess, math, os
from profile_bound import surviving, minE
from seqs import graphical, stats

HERE = os.path.dirname(os.path.abspath(__file__))

def minimal_seq(n, M, q, a):
    k = (n + 3) // 4
    w = []
    for i in range(1, n + 1):
        x = 1 + (i - 1) // M if i <= a else 3 + (i - a - 1) // M
        if i >= k:
            x = max(x, q)
        w.append(x)
    # respect multiplicity <= M after the q-floor
    out = []
    for x in w:
        while out.count(x) >= M:
            x += 1
        out.append(x)
    return sorted(out)

def ok(seq, M, q, a):
    s = sorted(seq)
    if max(s) > len(s) - 1 or not graphical(s):
        return False
    Mx, qx, ax, T = stats(s)
    if (Mx, qx, ax) != (M, q, a):
        return False
    return math.floor(minE(s) + 1e-9) >= T

def main():
    lo, hi, R, seeds, iters, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    rng = random.Random(1)
    for n in range(lo, hi + 1):
        for (M, q, a, T, E) in surviving(n):
            base = minimal_seq(n, M, q, a)
            cands = []
            if sum(base) % 2 == 0 and ok(base, M, q, a):
                cands.append(base)
            tries = 0
            while len(cands) < R + 1 and tries < 400:
                tries += 1
                s = list(base)
                for _ in range(rng.randint(1, 3)):
                    i = rng.randrange(n - n // 2, n)
                    s[i] += rng.randint(1, 2)
                s = sorted(s)
                if ok(s, M, q, a) and s not in cands:
                    cands.append(s)
            for s in cands:
                best = -1; line = ""
                for sd in range(1, seeds + 1):
                    r = subprocess.run([os.path.join(HERE, "sa389"), "-s", str(iters), str(sd), ",".join(map(str, s))],
                                       capture_output=True, text=True).stdout
                    if "COUNTEREXAMPLE" in r:
                        with open(out, "a") as fh:
                            fh.write("!!! " + r)
                    for L in r.splitlines():
                        if L.startswith("it="):
                            g = int(L.split("g2=")[1].split()[0])
                            if g > best:
                                best, line = g, L
                with open(out, "a") as fh:
                    fh.write(f"n={n} M={M} q={q} a={a} T={T} E={E} seq={s} best_g2={best} gap={best-T} [{line}]\n")

if __name__ == "__main__":
    main()
