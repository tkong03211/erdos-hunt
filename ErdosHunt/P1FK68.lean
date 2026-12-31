import ErdosHunt.P1FStarter

/-!
# A perfect 1-factorization of K_68

Starter-induced over `ℤ/67 ∪ {∞}`. Starter pairs:
1,66 2,65 3,64 4,63 5,62 6,61 7,60 8,59 9,58 10,57 11,56 12,55 13,54 14,53 15,52 16,51 17,50 18,49 19,48 20,47 21,46 22,45 23,44 24,43 25,42 26,41 27,40 28,39 29,38 30,37 31,36 32,35 33,34

Verified by kernel evaluation (`decide +kernel`) of the checks of `ErdosHunt.P1FStarter`.
-/

namespace P1FK68

/-- starter partner table -/
def stL : List ℕ := [0, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
/-- difference -> element table -/
def psL : List ℕ := [0, 34, 1, 35, 2, 36, 3, 37, 4, 38, 5, 39, 6, 40, 7, 41, 8, 42, 9, 43, 10, 44, 11, 45, 12, 46, 13, 47, 14, 48, 15, 49, 16, 50, 17, 51, 18, 52, 19, 53, 20, 54, 21, 55, 22, 56, 23, 57, 24, 58, 25, 59, 26, 60, 27, 61, 28, 62, 29, 63, 30, 64, 31, 65, 32, 66, 33]

def st (x : ℕ) : ℕ := stL.getD x 0
def ps (d : ℕ) : ℕ := psL.getD d 0

theorem c1 : P1FStarter.check1 67 st ps = true := by decide +kernel
theorem c2 : P1FStarter.check2 67 st ps = true := by decide +kernel
theorem c3 : P1FStarter.check3 67 ps = true := by decide +kernel
theorem cI : P1FStarter.checkInj 67 = true := by decide +kernel
theorem cS : P1FStarter.checkSurj 67 = true := by decide +kernel
theorem c4 : P1FStarter.check4 67 st = true := by decide +kernel

/-- `K_68` has a perfect 1-factorization (the instance `n = 34` of Kotzig's conjecture as stated
in formal-conjectures). -/
theorem perfect_one_factorization_K68 :
    ∃ c : Sym2 (Fin (2 * 34)) → Fin (2 * 34 - 1), OneFactorization.IsPerfectOneFactorization c :=
  ⟨_, P1FStarter.isPerfect (n := 67) (by decide) c1 c2 c3 cI cS c4⟩

/-- Same statement with literal sizes. -/
theorem perfect_one_factorization_K68' :
    ∃ c : Sym2 (Fin 68) → Fin 67, OneFactorization.IsPerfectOneFactorization c :=
  perfect_one_factorization_K68

end P1FK68

