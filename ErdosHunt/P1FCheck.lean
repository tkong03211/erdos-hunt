import FormalConjectures.Wikipedia.OneFactorization

/-!
# Kernel-checkable certificates for perfect 1-factorizations

This file turns an explicit, computable description of a 1-factorization of `K_m`
into a proof of `OneFactorization.IsPerfectOneFactorization`.

A certificate is a pair of functions `p col : ℕ → ℕ → ℕ` on vertices `0, …, m-1` and
colours `0, …, m-2`:

* `p i v` is the partner of vertex `v` in colour class (1-factor) `i`;
* `col u v` is the colour of the edge `uv`.

`checkP1F m p col : Bool` checks, using only `List.range`, `List.all`, `Nat` arithmetic and
`Nat` bit operations (all of which the kernel evaluates efficiently, the `Nat` operations
being GMP-accelerated):

1. `2 ≤ m`;
2. `localOK`: for every colour `i` and vertex `v`, `p i v < m`, `p i v ≠ v` and
   `col v (p i v) = i`;
3. `symmOK`: `col u v = col v u` for all `u, v`;
4. `edgeOK`: for `u ≠ v`, `col u v < m - 1` and `p (col u v) u = v`;
5. `hamOK`: for every two colours `i < j`, the walk from `0` alternating colours `i` and `j`
   visits every vertex within `m` steps (visited set kept as a bitmask).

`checkP1F_sound` shows that `checkP1F (k + 2) p col = true` implies
`IsPerfectOneFactorization (decode k col)`.  The total cost is `O(m^3)` cheap kernel steps,
so a concrete instance is closed by `decide +kernel` (no `native_decide`, no extra axioms).

The section `Starter` provides `p` and `col` computed from a starter in `ℤ_{2t+1}`
(vertex `2t+1` is `∞`), which is the format produced by starter searches.
-/

namespace P1FCheck

open SimpleGraph OneFactorization

/-- `force n f = f n`, but the kernel first evaluates `n` to a numeral, so that the walk below
does not build (and repeatedly re-evaluate) nested unevaluated terms. -/
def force {α : Sort*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

/-- Walk `fuel` steps from `v`, alternately using colour classes `i` and `j`, recording the
visited vertices in the bitmask `mask`. -/
def walkMask (p : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, mask => mask
  | fuel + 1, i, j, v, mask =>
    force (p i v) fun w ↦ force (mask ||| (1 <<< w)) fun mask' ↦ walkMask p fuel j i w mask'

lemma force_eq {α : Sort*} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

lemma walkMask_succ (p : ℕ → ℕ → ℕ) (fuel i j v mask : ℕ) :
    walkMask p (fuel + 1) i j v mask = walkMask p fuel j i (p i v) (mask ||| (1 <<< p i v)) := by
  simp only [walkMask, force_eq]

/-- Every colour class is a fixed-point-free map on `range m`, coloured consistently. -/
def localOK (m : ℕ) (p col : ℕ → ℕ → ℕ) : Bool :=
  (List.range (m - 1)).all fun i => (List.range m).all fun v =>
    decide (p i v < m) && !decide (p i v = v) && decide (col v (p i v) = i)

/-- The colouring is symmetric. -/
def symmOK (m : ℕ) (col : ℕ → ℕ → ℕ) : Bool :=
  (List.range m).all fun u => (List.range m).all fun v => decide (col u v = col v u)

/-- Every edge `uv` has a colour `< m - 1` and `v` is the partner of `u` in that colour. -/
def edgeOK (m : ℕ) (p col : ℕ → ℕ → ℕ) : Bool :=
  (List.range m).all fun u => (List.range m).all fun v =>
    decide (u = v) || (decide (col u v < m - 1) && decide (p (col u v) u = v))

/-- For all colours `i < j` the alternating walk from `0` visits all `m` vertices. -/
def hamOK (m : ℕ) (p : ℕ → ℕ → ℕ) : Bool :=
  (List.range (m - 1)).all fun i => (List.range (m - 1)).all fun j =>
    decide (j ≤ i) || decide (walkMask p m i j 0 1 = 2 ^ m - 1)

/-- The full certificate check. -/
def checkP1F (m : ℕ) (p col : ℕ → ℕ → ℕ) : Bool :=
  decide (2 ≤ m) && localOK m p col && symmOK m col && edgeOK m p col && hamOK m p

/-- The edge colouring of `K_{k+2}` described by `col`. -/
def decode (k : ℕ) (col : ℕ → ℕ → ℕ) : Sym2 (Fin (k + 2)) → Fin (k + 2 - 1) :=
  Sym2.lift ⟨fun u v ↦ ⟨col (min u.1 v.1) (max u.1 v.1) % (k + 1), by
      have : col (min u.1 v.1) (max u.1 v.1) % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
      omega⟩,
    fun u v ↦ by simp only [min_comm, max_comm]⟩

section Soundness

variable {k : ℕ} {p col : ℕ → ℕ → ℕ}

lemma decode_val (u v : Fin (k + 2)) :
    (decode k col s(u, v)).val = col (min u.1 v.1) (max u.1 v.1) % (k + 1) := rfl

lemma col_minmax (hs : symmOK (k + 2) col = true) (a b : ℕ) (ha : a < k + 2) (hb : b < k + 2) :
    col (min a b) (max a b) = col a b := by
  simp only [symmOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hs
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; exact hs b hb a ha

lemma decode_val' (hs : symmOK (k + 2) col = true) (u v : Fin (k + 2)) :
    (decode k col s(u, v)).val = col u.1 v.1 % (k + 1) := by
  rw [decode_val, col_minmax hs _ _ u.2 v.2]

lemma walkMask_spec (i j : Fin (k + 2 - 1))
    (R : ℕ → Prop)
    (hR : ∀ a v, v < k + 2 → (a = i.1 ∨ a = j.1) → R v →
      p a v < k + 2 ∧ R (p a v)) :
    ∀ fuel a b v mask, (a = i.1 ∨ a = j.1) → (b = i.1 ∨ b = j.1) → v < k + 2 → R v →
      (∀ w, mask.testBit w = true → R w) →
      ∀ w, (walkMask p fuel a b v mask).testBit w = true → R w := by
  intro fuel
  induction fuel with
  | zero => intro a b v mask _ _ _ _ hm; exact hm
  | succ n ih =>
    intro a b v mask ha hb hv hRv hm
    obtain ⟨hlt, hRp⟩ := hR a v hv ha hRv
    rw [walkMask_succ]
    refine ih b a (p a v) _ hb ha hlt hRp ?_
    intro w hw
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq] at hw
    rcases hw with hw | rfl
    · exact hm w hw
    · exact hRp

lemma isOneFactorization_of (hs : symmOK (k + 2) col = true)
    (he : edgeOK (k + 2) p col = true) : IsOneFactorization (decode k col) := by
  simp only [edgeOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at he
  intro u v w huv huw hvw hc
  have hc' := congrArg Fin.val hc
  rw [decode_val' hs, decode_val' hs] at hc'
  have h1 := (he u.1 u.2 v.1 v.2).resolve_left (fun h ↦ huv (Fin.ext h))
  have h2 := (he u.1 u.2 w.1 w.2).resolve_left (fun h ↦ huw (Fin.ext h))
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc'
  apply hvw
  apply Fin.ext
  rw [← h1.2, ← h2.2, hc']

/-- The union graph of colour classes `i` and `j`. -/
abbrev unionGraph (k : ℕ) (col : ℕ → ℕ → ℕ) (i j : Fin (k + 2 - 1)) : SimpleGraph (Fin (k + 2)) :=
  SimpleGraph.fromRel fun u v ↦ decode k col s(u, v) = i ∨ decode k col s(u, v) = j

lemma step_adj (hl : localOK (k + 2) p col = true) (hs : symmOK (k + 2) col = true)
    (i j : Fin (k + 2 - 1)) (a w : ℕ) (ha : a = i.1 ∨ a = j.1) (hw : w < k + 2) :
    ∃ h : p a w < k + 2, (unionGraph k col i j).Adj ⟨w, hw⟩ ⟨p a w, h⟩ := by
  simp only [localOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at hl
  have hak : a < k + 2 - 1 := by rcases ha with rfl | rfl <;> omega
  obtain ⟨⟨hlt, hne⟩, hcol⟩ := hl a hak w hw
  refine ⟨hlt, ?_⟩
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ hne (congrArg Fin.val h).symm, Or.inl ?_⟩
  have hval : (decode k col s((⟨w, hw⟩ : Fin (k + 2)), ⟨p a w, hlt⟩)).val = a := by
    rw [decode_val' hs]; simp only; rw [hcol, Nat.mod_eq_of_lt (by omega)]
  rcases ha with rfl | rfl
  · left; exact Fin.ext hval
  · right; exact Fin.ext hval

lemma walkMask_full (R : ℕ → Prop) (i j : Fin (k + 2 - 1))
    (hR : ∀ a v, v < k + 2 → (a = i.1 ∨ a = j.1) → R v → p a v < k + 2 ∧ R (p a v))
    (h0 : R 0) (hfull : walkMask p (k + 2) i.1 j.1 0 1 = 2 ^ (k + 2) - 1) :
    ∀ w, w < k + 2 → R w := by
  have hwalk := walkMask_spec (p := p) i j R hR (k + 2) i.1 j.1 0 1 (Or.inl rfl) (Or.inr rfl)
    (by omega) h0 (by
      intro w hw
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at hw
      subst hw; exact h0)
  rw [hfull] at hwalk
  intro w hw
  exact hwalk w (by simp [hw])

lemma connected_symm (i j : Fin (k + 2 - 1)) (h : (unionGraph k col i j).Connected) :
    (unionGraph k col j i).Connected := by
  have e : (fun u v ↦ decode k col s(u, v) = j ∨ decode k col s(u, v) = i) =
      (fun u v ↦ decode k col s(u, v) = i ∨ decode k col s(u, v) = j) := by
    funext u v; exact propext or_comm
  simp only [unionGraph] at h ⊢
  rw [e]; exact h

theorem checkP1F_sound (h : checkP1F (k + 2) p col = true) :
    IsPerfectOneFactorization (decode k col) := by
  simp only [checkP1F, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hl⟩, hs⟩, he⟩, hh⟩ := h
  refine ⟨isOneFactorization_of hs he, ?_⟩
  have key : ∀ i j : Fin (k + 2 - 1), i.1 < j.1 → (unionGraph k col i j).Connected := by
    intro i j hij
    let R : ℕ → Prop := fun a ↦ ∃ ha : a < k + 2, (unionGraph k col i j).Reachable 0 ⟨a, ha⟩
    have hR : ∀ a v, v < k + 2 → (a = i.1 ∨ a = j.1) → R v → p a v < k + 2 ∧ R (p a v) := by
      intro a v hv ha ⟨_, hreach⟩
      obtain ⟨hlt, hadj⟩ := step_adj hl hs i j a v ha hv
      exact ⟨hlt, hlt, hreach.trans hadj.reachable⟩
    have hfull : walkMask p (k + 2) i.1 j.1 0 1 = 2 ^ (k + 2) - 1 := by
      simp only [hamOK, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        decide_eq_true_eq] at hh
      exact (hh i.1 i.2 j.1 j.2).resolve_left (by omega)
    have hall := walkMask_full R i j hR ⟨by omega, Reachable.refl _⟩ hfull
    refine (connected_iff_exists_forall_reachable _).mpr ⟨0, fun w ↦ ?_⟩
    obtain ⟨_, hr⟩ := hall w.1 w.2
    exact hr
  intro i j hij
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with h | h
  · exact key i j h
  · exact connected_symm j i (key j i h)

/-- The form a search result is plugged into. -/
theorem exists_of_checkP1F (h : checkP1F (k + 2) p col = true) :
    ∃ c : Sym2 (Fin (k + 2)) → Fin (k + 2 - 1), IsPerfectOneFactorization c :=
  ⟨decode k col, checkP1F_sound h⟩

/- ### Cyclic certificates

If the factorization is invariant under `σ : v ↦ v + 1 (mod N)`, `∞ = N ↦ ∞`, mapping colour
`i` to colour `i + 1`, then `F_i ∪ F_j = σ^i (F_0 ∪ F_{j-i})`, so only the `N - 1` unions
`F_0 ∪ F_d` need a walk. This is the case for every starter-induced factorization. -/

/-- `σ^s` on `ℤ_N ∪ {∞}`, `∞ = N`. -/
def shiftBy (N s v : ℕ) : ℕ := if v = N then N else (v + s) % N

/-- `F_{i+1} = σ (F_i)`: `p (i + 1) (σ v) = σ (p i v)`. -/
def cyclicOK (N : ℕ) (p : ℕ → ℕ → ℕ) : Bool :=
  (List.range N).all fun i => (List.range (N + 1)).all fun v =>
    decide (p ((i + 1) % N) (shiftBy N 1 v) = shiftBy N 1 (p i v))

/-- For every `0 < d < N` the alternating walk in `F_0 ∪ F_d` visits all `N + 1` vertices. -/
def hamOKCyclic (N : ℕ) (p : ℕ → ℕ → ℕ) : Bool :=
  (List.range N).all fun d => decide (d = 0) || decide (walkMask p (N + 1) 0 d 0 1 = 2 ^ (N + 1) - 1)

/-- The certificate check for a cyclic (e.g. starter-induced) factorization of `K_{N+1}`:
`O(N^2)` table checks and only `N - 1` Hamiltonicity walks. -/
def checkCyclicP1F (N : ℕ) (p col : ℕ → ℕ → ℕ) : Bool :=
  decide (1 ≤ N) && localOK (N + 1) p col && symmOK (N + 1) col && edgeOK (N + 1) p col &&
    cyclicOK N p && hamOKCyclic N p

lemma shiftBy_lt {N : ℕ} (hN : 0 < N) (s v : ℕ) : shiftBy N s v < N + 1 := by
  unfold shiftBy; split
  · omega
  · have := Nat.mod_lt (v + s) hN; omega

lemma shiftBy_zero {N v : ℕ} (hv : v < N + 1) : shiftBy N 0 v = v := by
  unfold shiftBy; split
  · omega
  · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

lemma shiftBy_succ {N : ℕ} (hN : 0 < N) (s v : ℕ) :
    shiftBy N (s + 1) v = shiftBy N 1 (shiftBy N s v) := by
  unfold shiftBy
  by_cases hv : v = N
  · simp [hv]
  · have h1 : (v + s) % N ≠ N := by have := Nat.mod_lt (v + s) hN; omega
    simp only [hv, h1, ite_false]
    rw [Nat.add_mod ((v + s) % N), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma cyclic_iter {N : ℕ} {p : ℕ → ℕ → ℕ} (hN : 0 < N) (hc : cyclicOK N p = true) :
    ∀ s i v, i < N → v < N + 1 → p i v < N + 1 →
      p ((i + s) % N) (shiftBy N s v) = shiftBy N s (p i v) := by
  simp only [cyclicOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  intro s
  induction s with
  | zero =>
    intro i v hi hv hpv
    rw [Nat.add_zero, Nat.mod_eq_of_lt hi, shiftBy_zero hv, shiftBy_zero hpv]
  | succ s ih =>
    intro i v hi hv hpv
    have hi' : (i + s) % N < N := Nat.mod_lt _ hN
    have := hc ((i + s) % N) hi' (shiftBy N s v) (shiftBy_lt hN s v)
    rw [shiftBy_succ hN s v, shiftBy_succ hN s (p i v), ← ih i v hi hv hpv, ← this,
      Nat.mod_add_mod, Nat.add_assoc]

theorem checkCyclicP1F_sound (h : checkCyclicP1F (k + 1) p col = true) :
    IsPerfectOneFactorization (decode k col) := by
  simp only [checkCyclicP1F, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, hl⟩, hs⟩, he⟩, hc⟩, hh⟩ := h
  have hl : localOK (k + 2) p col = true := hl
  have hs : symmOK (k + 2) col = true := hs
  have he : edgeOK (k + 2) p col = true := he
  refine ⟨isOneFactorization_of hs he, ?_⟩
  have hN : 0 < k + 1 := k.succ_pos
  have key : ∀ i j : Fin (k + 2 - 1), i.1 < j.1 → (unionGraph k col i j).Connected := by
    intro i j hij
    have hi : i.1 < k + 1 := by have := i.2; omega
    have hj : j.1 < k + 1 := by have := j.2; omega
    set s := i.1
    let d : Fin (k + 2 - 1) := ⟨j.1 - s, by omega⟩
    let z : Fin (k + 2 - 1) := ⟨0, by omega⟩
    let x0 : Fin (k + 2) := ⟨shiftBy (k + 1) s 0, shiftBy_lt hN s 0⟩
    let R : ℕ → Prop := fun v ↦ ∃ hv : shiftBy (k + 1) s v < k + 2,
      (unionGraph k col i j).Reachable x0 ⟨shiftBy (k + 1) s v, hv⟩
    have hR : ∀ a v, v < k + 2 → (a = z.1 ∨ a = d.1) → R v → p a v < k + 2 ∧ R (p a v) := by
      intro a v hv ha ⟨_, hreach⟩
      have haN : a < k + 1 := by rcases ha with rfl | rfl <;> simp [z, d]; omega
      have hlt : p a v < k + 2 := by
        simp only [localOK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hl
        exact (hl a (by omega) v hv).1.1
      have hrot := cyclic_iter hN hc s a v haN hv hlt
      have ha' : (a + s) % (k + 1) = i.1 ∨ (a + s) % (k + 1) = j.1 := by
        rcases ha with rfl | rfl
        · left; simp only [z, Nat.zero_add]; exact Nat.mod_eq_of_lt hi
        · right; simp only [d]; rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt hj
      obtain ⟨hlt', hadj⟩ := step_adj hl hs i j _ _ ha' (shiftBy_lt hN s v)
      refine ⟨hlt, shiftBy_lt hN s _, hreach.trans ?_⟩
      have e : (⟨shiftBy (k + 1) s (p a v), shiftBy_lt hN s _⟩ : Fin (k + 2)) =
          ⟨p ((a + s) % (k + 1)) (shiftBy (k + 1) s v), hlt'⟩ := Fin.ext hrot.symm
      rw [e]; exact hadj.reachable
    have hfull : walkMask p (k + 2) z.1 d.1 0 1 = 2 ^ (k + 2) - 1 := by
      simp only [hamOKCyclic, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        decide_eq_true_eq] at hh
      exact (hh d.1 (by simp [d]; omega)).resolve_left (by simp [d]; omega)
    have hall := walkMask_full R z d hR ⟨shiftBy_lt hN s 0, Reachable.refl _⟩ hfull
    refine (connected_iff_exists_forall_reachable _).mpr ⟨x0, fun w ↦ ?_⟩
    -- every vertex is `σ^s v` for some `v`
    by_cases hw : w.1 = k + 1
    · obtain ⟨_, hr⟩ := hall (k + 1) (by omega)
      have e : w = ⟨shiftBy (k + 1) s (k + 1), shiftBy_lt hN s _⟩ := by
        apply Fin.ext; simp [shiftBy, hw]
      rw [e]; exact hr
    · have hwN : w.1 < k + 1 := by have := w.2; omega
      obtain ⟨_, hr⟩ := hall ((w.1 + (k + 1) - s) % (k + 1))
        (by have := Nat.mod_lt (w.1 + (k + 1) - s) hN; omega)
      have e : w = ⟨shiftBy (k + 1) s ((w.1 + (k + 1) - s) % (k + 1)), shiftBy_lt hN s _⟩ := by
        apply Fin.ext
        have hne : (w.1 + (k + 1) - s) % (k + 1) ≠ k + 1 := by
          have := Nat.mod_lt (w.1 + (k + 1) - s) hN; omega
        simp only [shiftBy, hne, ite_false]
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
          Nat.mod_eq_of_lt hwN]
      rw [e]; exact hr
  intro i j hij
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with h | h
  · exact key i j h
  · exact connected_symm j i (key j i h)

/-- Cyclic version of `exists_of_checkP1F`: the API for starter search results. -/
theorem exists_of_checkCyclicP1F (h : checkCyclicP1F (k + 1) p col = true) :
    ∃ c : Sym2 (Fin (k + 2)) → Fin (k + 2 - 1), IsPerfectOneFactorization c :=
  ⟨decode k col, checkCyclicP1F_sound h⟩

end Soundness

/- ## Starter-induced 1-factorizations

Vertices are `ℤ_N ∪ {∞}` with `N = 2t + 1` odd, encoded as `0, …, N-1` and `∞ = N`, so
`m = N + 1`. A starter is a list of `t` pairs `(a, b)` partitioning `ℤ_N \ {0}` whose
differences `±(b - a)` cover `ℤ_N \ {0}`. Then `F_0 = {{0, ∞}} ∪ S` and `F_i = F_0 + i`.
Nothing about the starter needs to be proven: `checkP1F` checks the induced tables. -/

section Starter

/-- Partner of `x` in the starter (or `0` if `x` is not covered). -/
def starterPartner (S : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  match S with
  | [] => 0
  | (a, b) :: S => if a = x then b else if b = x then a else starterPartner S x

/-- The element `a` with `{a, a + d} ∈ S` (differences mod `N`), or `0` if none. -/
def starterBase (N : ℕ) (S : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  match S with
  | [] => 0
  | (a, b) :: S =>
    if (b + N - a) % N = d then a else if (a + N - b) % N = d then b else starterBase N S d

/-- Partner of `v` in `F_i`. -/
def starterP (N : ℕ) (S : List (ℕ × ℕ)) (i v : ℕ) : ℕ :=
  if v = N then i
  else
    let x := (v + N - i) % N
    if x = 0 then N else (starterPartner S x + i) % N

/-- Colour of the edge `uv`: the `i` with `uv ∈ F_i`. -/
def starterCol (N : ℕ) (S : List (ℕ × ℕ)) (u v : ℕ) : ℕ :=
  if u = N then v
  else if v = N then u
  else (u + N - starterBase N S ((v + N - u) % N)) % N

end Starter

/- ### Packed tables (fast path)

The list-based `starterP`/`starterCol` cost `O(t)` kernel arithmetic per evaluation. For large
orders, pack the starter into two numerals (8 bits per entry, so `N < 256`):
`Q` stores the partner of each `x ∈ ℤ_N \ {0}` and `B` stores, for each difference `d`, the
element `a` with `{a, a + d}` in the starter. Lookups are then three GMP operations.
`packTable` computes the numerals (use `#eval` or the Python generator to print them). -/

/-- Entry `x` of a packed table (8 bits per entry). -/
def lookup (T x : ℕ) : ℕ := (T >>> (8 * x)) % 256

/-- A general packed `m`-column table (row-major, 8 bits per entry), for certificates that are
not starter-induced: use `tableFn m TP` as `p` and `tableFn m TC` as `col` in `checkP1F`. -/
def tableFn (m T a b : ℕ) : ℕ := lookup T (a * m + b)

/-- Pack `f 0, …, f (n - 1)` into a numeral, 8 bits per entry. -/
def packTable (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range n).foldr (fun x acc ↦ acc ||| (f x % 256) <<< (8 * x)) 0

/-- Partner table of a starter. -/
def starterQ (N : ℕ) (S : List (ℕ × ℕ)) : ℕ := packTable N (starterPartner S)

/-- Base-of-difference table of a starter. -/
def starterB (N : ℕ) (S : List (ℕ × ℕ)) : ℕ := packTable N (starterBase N S)

/-- Partner of `v` in `F_i`, from the packed partner table `Q`. -/
def packedP (N Q i v : ℕ) : ℕ :=
  if v = N then i
  else
    let x := (v + N - i) % N
    if x = 0 then N else (lookup Q x + i) % N

/-- Colour of `uv`, from the packed base table `B`. -/
def packedCol (N B u v : ℕ) : ℕ :=
  if u = N then v
  else if v = N then u
  else (u + N - lookup B ((v + N - u) % N)) % N


end P1FCheck
