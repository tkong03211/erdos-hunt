#!/usr/bin/env python3
"""Generate a Lean instance file from a starter ('SOL x,y ...') in Z_n.
Usage: gen_lean.py n 'SOL ...' ModuleSuffix theorem_name"""
import sys

n = int(sys.argv[1])
toks = sys.argv[2].split()
assert toks[0] == 'SOL'
name = sys.argv[3]
thm = sys.argv[4]
st = [0] * n
ps = [0] * n
for t in toks[1:]:
    x, y = map(int, t.split(','))
    st[x], st[y] = y, x
for a in range(1, n):
    ps[(a - st[a]) % n] = a
assert sorted(ps[1:]) == list(range(1, n)), "not a starter"
m = n + 1
assert m % 2 == 0
half = m // 2
print(f"""import ErdosHunt.P1FStarter

/-!
# A perfect 1-factorization of K_{m}

Starter-induced over `ℤ/{n} ∪ {{∞}}`. Starter pairs:
{' '.join(toks[1:])}

Verified by kernel evaluation (`decide +kernel`) of the checks of `ErdosHunt.P1FStarter`.
-/

namespace P1F{name}

/-- starter partner table -/
def stL : List ℕ := {st}
/-- difference -> element table -/
def psL : List ℕ := {ps}

def st (x : ℕ) : ℕ := stL.getD x 0
def ps (d : ℕ) : ℕ := psL.getD d 0

theorem c1 : P1FStarter.check1 {n} st ps = true := by decide +kernel
theorem c2 : P1FStarter.check2 {n} st ps = true := by decide +kernel
theorem c3 : P1FStarter.check3 {n} ps = true := by decide +kernel
theorem cI : P1FStarter.checkInj {n} = true := by decide +kernel
theorem cS : P1FStarter.checkSurj {n} = true := by decide +kernel
theorem c4 : P1FStarter.check4 {n} st = true := by decide +kernel

/-- `K_{m}` has a perfect 1-factorization (the instance `n = {half}` of Kotzig's conjecture as stated
in formal-conjectures). -/
theorem {thm} :
    ∃ c : Sym2 (Fin (2 * {half})) → Fin (2 * {half} - 1), OneFactorization.IsPerfectOneFactorization c :=
  ⟨_, P1FStarter.isPerfect (n := {n}) (by decide) c1 c2 c3 cI cS c4⟩

/-- Same statement with literal sizes. -/
theorem {thm}' :
    ∃ c : Sym2 (Fin {m}) → Fin {n}, OneFactorization.IsPerfectOneFactorization c :=
  {thm}

end P1F{name}
""")
