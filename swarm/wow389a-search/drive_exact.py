"""For each n, list the (M,q,a) profiles not excluded by the random-set bound
(profile_bound.surviving) and decide each with the exact CEGAR (cegar2.run).
Usage: python drive_exact.py n_lo n_hi [timeout_per_profile_s]
Appends results to bounds.log.
"""
import sys, time, os
from profile_bound import surviving
import cegar2

LOG = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bounds.log")

def log(msg):
    with open(LOG, "a") as fh:
        fh.write(msg + "\n")
    print(msg, flush=True)

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    to = float(sys.argv[3]) if len(sys.argv) > 3 else None
    for n in range(lo, hi + 1):
        t0 = time.time()
        surv = surviving(n)
        log(f"[exact-profile] n={n}: {len(surv)} (M,q,a) profiles survive random-set bound: {[(M,q,a) for (M,q,a,_,_) in surv]}")
        allok = True
        for (M, q, a, T, E) in sorted(surv, key=lambda x: x[3]):
            t1 = time.time()
            res, it, nc = cegar2.run(n, M, q, a, verbose=False, timeout=to)
            dt = time.time() - t1
            if res is None:
                log(f"[exact-profile] n={n} M={M} q={q} a={a} T={T}: UNSAT (no graph with gamma2>=T) iters={it} cuts={nc} {dt:.1f}s")
            elif res == "timeout":
                allok = False
                log(f"[exact-profile] n={n} M={M} q={q} a={a} T={T}: TIMEOUT iters={it} cuts={nc} {dt:.1f}s")
            else:
                allok = False
                log(f"[exact-profile] n={n} M={M} q={q} a={a} T={T}: FOUND graph adj={[sorted(x) for x in res]}")
        log(f"[exact-profile] n={n} done in {time.time()-t0:.1f}s; {'ALL EXCLUDED' if allok else 'NOT fully excluded'}")
