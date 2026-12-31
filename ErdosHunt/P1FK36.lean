import ErdosHunt.P1FStarter

/-!
# A perfect 1-factorization of K_36

Starter-induced over `ℤ/35 ∪ {∞}`. Starter pairs:
1,18 2,28 3,7 4,15 5,10 6,25 8,14 9,31 11,26 12,33 13,16 17,29 19,21 20,30 22,23 24,32 27,34

Verified by kernel evaluation (`decide +kernel`) of the checks of `ErdosHunt.P1FStarter`.
-/

namespace P1FK36

/-- starter partner table -/
def stL : List ℕ := [0, 18, 28, 7, 15, 10, 25, 3, 14, 31, 5, 26, 33, 16, 8, 4, 13, 29, 1, 21, 30, 19, 23, 22, 32, 6, 11, 34, 2, 17, 20, 9, 24, 12, 27]
/-- difference -> element table -/
def psL : List ℕ := [0, 23, 21, 16, 7, 10, 14, 34, 32, 2, 30, 15, 29, 9, 12, 26, 6, 18, 1, 25, 11, 33, 31, 17, 4, 20, 28, 24, 27, 8, 5, 3, 13, 19, 22]

def st (x : ℕ) : ℕ := stL.getD x 0
def ps (d : ℕ) : ℕ := psL.getD d 0

theorem c1 : P1FStarter.check1 35 st ps = true := by decide +kernel
theorem c2 : P1FStarter.check2 35 st ps = true := by decide +kernel
theorem c3 : P1FStarter.check3 35 ps = true := by decide +kernel
theorem cI : P1FStarter.checkInj 35 = true := by decide +kernel
theorem cS : P1FStarter.checkSurj 35 = true := by decide +kernel
theorem c4 : P1FStarter.check4 35 st = true := by decide +kernel

/-- `K_36` has a perfect 1-factorization (the instance `n = 18` of Kotzig's conjecture as stated
in formal-conjectures). -/
theorem perfect_one_factorization_K36 :
    ∃ c : Sym2 (Fin (2 * 18)) → Fin (2 * 18 - 1), OneFactorization.IsPerfectOneFactorization c :=
  ⟨_, P1FStarter.isPerfect (n := 35) (by decide) c1 c2 c3 cI cS c4⟩

/-- Same statement with literal sizes. -/
theorem perfect_one_factorization_K36' :
    ∃ c : Sym2 (Fin 36) → Fin 35, OneFactorization.IsPerfectOneFactorization c :=
  perfect_one_factorization_K36

end P1FK36

