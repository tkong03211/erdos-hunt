import FormalConjectures.Wikipedia.OneFactorization

/-!
# Starter-induced perfect 1-factorizations, checked by kernel computation

Let `n` be odd and let `S` be a starter in `ℤ/n`: a partition of `ℤ/n ∖ {0}` into pairs `{x, y}`
whose differences `±(x - y)` cover every nonzero element exactly once. On the vertex set
`ℤ/n ∪ {∞}` (encoded as `Fin (n + 1)`, `∞ = n`) the 1-factors `F_i = (S ∪ {{0, ∞}}) + i` form a
1-factorization of `K_{n+1}`; it is perfect iff `F_0 ∪ F_k` is a Hamiltonian cycle for every
`k ≠ 0` (translation `x ↦ x + 1` permutes the factors cyclically).

This file proves, once and for all, that a handful of Boolean checks on the starter (all
evaluated by `decide +kernel` on concrete instances, no `native_decide`) imply
`OneFactorization.IsPerfectOneFactorization` for the explicit colouring `starterColoring`.

The starter is given by `st : ℕ → ℕ` (`st x` = partner of `x`) and `ps : ℕ → ℕ` (`ps d` = the
element `a` of a starter pair with `a - st a ≡ d`). Nothing about these tables is assumed:
the checks verify everything that is used.
-/

namespace P1FStarter

open SimpleGraph

/-- Colour of the edge `{u, v}` (with `u, v ≤ n`, `n` playing the role of `∞`). -/
def colN (n : ℕ) (ps : ℕ → ℕ) (u v : ℕ) : ℕ :=
  if u = n then v % n else if v = n then u % n else (u + n - ps ((u + n - v) % n)) % n

/-- Symmetrised colour. -/
def cN (n : ℕ) (ps : ℕ → ℕ) (u v : ℕ) : ℕ := colN n ps (min u v) (max u v) % n

/-- The vertex matched to `u` in the 1-factor of colour `i`. -/
def partnerN (n : ℕ) (st : ℕ → ℕ) (u i : ℕ) : ℕ :=
  if u = n then i else if u = i then n else (st ((u + n - i) % n) + i) % n

/-- Translation `x ↦ x + 1`, fixing `∞ = n`. -/
def sigmaN (n : ℕ) (u : ℕ) : ℕ := if u = n then n else (u + 1) % n

/-- Translation `x ↦ x + i`, fixing `∞ = n`. -/
def tauN (n : ℕ) (i : ℕ) (u : ℕ) : ℕ := if u = n then n else (u + i) % n

/-- The alternating walk in `F_0 ∪ F_k` starting at `u`, of length `f`. -/
def wlist (n : ℕ) (st : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → Bool → List ℕ
  | 0, u, _ => [u]
  | f + 1, u, b => u :: wlist n st k f (partnerN n st u (if b then k else 0)) (!b)

/-- `partnerN` inverts the colouring: the edge `{u, v}` of colour `i` joins `u` to its
`i`-partner. -/
def check1 (n : ℕ) (st ps : ℕ → ℕ) : Bool :=
  (List.range (n + 1)).all fun u => (List.range (n + 1)).all fun v =>
    u == v || partnerN n st u (cN n ps u v) == v

/-- Each colour-`i` partner is a different vertex joined by an edge of colour `i`. -/
def check2 (n : ℕ) (st ps : ℕ → ℕ) : Bool :=
  (List.range (n + 1)).all fun u => (List.range n).all fun i =>
    decide (partnerN n st u i < n + 1) && partnerN n st u i != u &&
      cN n ps u (partnerN n st u i) == i

/-- Translation shifts colours by one. -/
def check3 (n : ℕ) (ps : ℕ → ℕ) : Bool :=
  (List.range (n + 1)).all fun u => (List.range (n + 1)).all fun v =>
    u == v || cN n ps (sigmaN n u) (sigmaN n v) == (cN n ps u v + 1) % n

/-- Translation is injective on `{0, …, n}`. -/
def checkInj (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun u => (List.range (n + 1)).all fun v =>
    sigmaN n u != sigmaN n v || u == v

/-- Translation is surjective on `{0, …, n}`. -/
def checkSurj (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun w => (List.range (n + 1)).any fun u => sigmaN n u == w

/-- The alternating walk from `∞` in `F_0 ∪ F_k` visits every vertex, for each `k ≠ 0`. -/
def coversAll (N : ℕ) (L : List ℕ) : Bool := (List.range N).all fun w => L.contains w

def check4 (n : ℕ) (st : ℕ → ℕ) : Bool :=
  (List.range n).all fun k => k == 0 || coversAll (n + 1) (wlist n st k n n false)

section Generic

variable {n : ℕ} {st ps : ℕ → ℕ}

lemma cN_comm (u v : ℕ) : cN n ps u v = cN n ps v u := by
  simp only [cN, min_comm, max_comm]

lemma cN_lt (hn : 0 < n) (u v : ℕ) : cN n ps u v < n := Nat.mod_lt _ hn

/-- The colouring of `K_{n+1}` induced by the starter. -/
def starterColoring (n : ℕ) (hn : 0 < n) (ps : ℕ → ℕ) : Sym2 (Fin (n + 1)) → Fin (n + 1 - 1) :=
  Sym2.lift ⟨fun u v => ⟨cN n ps u.val v.val, by have := cN_lt (ps := ps) hn u.val v.val; omega⟩,
    fun u v => by simp only [cN_comm (n := n) (ps := ps) u.val v.val]⟩

lemma starterColoring_val (hn : 0 < n) (u v : Fin (n + 1)) :
    (starterColoring n hn ps s(u, v)).val = cN n ps u.val v.val := rfl

lemma of_check1 (h : check1 n st ps = true) {u v : ℕ} (hu : u < n + 1) (hv : v < n + 1)
    (huv : u ≠ v) : partnerN n st u (cN n ps u v) = v := by
  simp only [check1, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  exact (h u hu v hv).resolve_left huv

lemma of_check2 (h : check2 n st ps = true) {u i : ℕ} (hu : u < n + 1) (hi : i < n) :
    partnerN n st u i < n + 1 ∧ partnerN n st u i ≠ u ∧ cN n ps u (partnerN n st u i) = i := by
  simp only [check2, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h u hu i hi
  exact ⟨h1, h2, h3⟩

lemma of_check3 (h : check3 n ps = true) {u v : ℕ} (hu : u < n + 1) (hv : v < n + 1)
    (huv : u ≠ v) : cN n ps (sigmaN n u) (sigmaN n v) = (cN n ps u v + 1) % n := by
  simp only [check3, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  exact (h u hu v hv).resolve_left huv

lemma of_checkInj (h : checkInj n = true) {u v : ℕ} (hu : u < n + 1) (hv : v < n + 1)
    (huv : sigmaN n u = sigmaN n v) : u = v := by
  simp only [checkInj, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at h
  exact (h u hu v hv).resolve_left (not_not.mpr huv)

lemma of_checkSurj (h : checkSurj n = true) {w : ℕ} (hw : w < n + 1) :
    ∃ u, u < n + 1 ∧ sigmaN n u = w := by
  simp only [checkSurj, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq] at h
  exact h w hw

lemma of_check4 (h : check4 n st = true) {k : ℕ} (hk0 : k ≠ 0) (hk : k < n) {w : ℕ}
    (hw : w < n + 1) : w ∈ wlist n st k n n false := by
  simp only [check4, coversAll, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  exact ((h k hk).resolve_left hk0) w hw

lemma sigmaN_lt (hn : 0 < n) {u : ℕ} (_hu : u < n + 1) : sigmaN n u < n + 1 := by
  unfold sigmaN; split_ifs
  · omega
  · have := Nat.mod_lt (u + 1) hn; omega

lemma tauN_lt (hn : 0 < n) (i : ℕ) {u : ℕ} (_hu : u < n + 1) : tauN n i u < n + 1 := by
  unfold tauN; split_ifs
  · omega
  · have := Nat.mod_lt (u + i) hn; omega

lemma tauN_succ (hn : 0 < n) (i u : ℕ) : tauN n (i + 1) u = sigmaN n (tauN n i u) := by
  unfold tauN sigmaN
  by_cases hu : u = n
  · simp [hu]
  · have : (u + i) % n ≠ n := (Nat.mod_lt _ hn).ne
    simp only [hu, ite_false, this, Nat.mod_add_mod, Nat.add_assoc]

lemma tauN_zero {u : ℕ} (hu : u < n + 1) : tauN n 0 u = u := by
  unfold tauN; split_ifs with h
  · exact h.symm
  · simp only [Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)

lemma tauN_inj (hn : 0 < n) (hI : checkInj n = true) (i : ℕ) {u v : ℕ} (hu : u < n + 1)
    (hv : v < n + 1) (h : tauN n i u = tauN n i v) : u = v := by
  induction i with
  | zero => rwa [tauN_zero hu, tauN_zero hv] at h
  | succ i ih =>
    rw [tauN_succ hn, tauN_succ hn] at h
    exact ih (of_checkInj hI (tauN_lt hn i hu) (tauN_lt hn i hv) h)

lemma tauN_surj (hn : 0 < n) (hS : checkSurj n = true) (i : ℕ) {w : ℕ} (hw : w < n + 1) :
    ∃ u, u < n + 1 ∧ tauN n i u = w := by
  induction i generalizing w with
  | zero => exact ⟨w, hw, tauN_zero hw⟩
  | succ i ih =>
    obtain ⟨w', hw', rfl⟩ := of_checkSurj hS hw
    obtain ⟨u, hu, rfl⟩ := ih hw'
    exact ⟨u, hu, tauN_succ hn i u⟩

lemma tauN_col (hn : 0 < n) (h3 : check3 n ps = true) (hI : checkInj n = true) (i : ℕ)
    {u v : ℕ} (hu : u < n + 1) (hv : v < n + 1) (huv : u ≠ v) :
    cN n ps (tauN n i u) (tauN n i v) = (cN n ps u v + i) % n := by
  induction i with
  | zero =>
    rw [tauN_zero hu, tauN_zero hv, Nat.add_zero, Nat.mod_eq_of_lt (cN_lt hn u v)]
  | succ i ih =>
    rw [tauN_succ hn, tauN_succ hn,
      of_check3 h3 (tauN_lt hn i hu) (tauN_lt hn i hv)
        (fun h => huv (tauN_inj hn hI i hu hv h)), ih, Nat.mod_add_mod, Nat.add_assoc]

/-- The graph `F_a ∪ F_b` on `Fin (n + 1)`, colours as natural numbers. -/
def Gn (n : ℕ) (ps : ℕ → ℕ) (a b : ℕ) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun u v => cN n ps u.val v.val = a ∨ cN n ps u.val v.val = b

lemma Gn_adj {a b : ℕ} {u v : Fin (n + 1)} :
    (Gn n ps a b).Adj u v ↔ u ≠ v ∧ (cN n ps u.val v.val = a ∨ cN n ps u.val v.val = b) := by
  simp only [Gn, fromRel_adj, cN_comm (n := n) (ps := ps) v.val u.val, or_self]

lemma walk_reachable (hn : 0 < n) (h2 : check2 n st ps = true) {k : ℕ} (hk : k < n)
    (root : Fin (n + 1)) :
    ∀ (f u : ℕ) (b : Bool) (hu : u < n + 1), (Gn n ps 0 k).Reachable root ⟨u, hu⟩ →
      ∀ w ∈ wlist n st k f u b, ∃ hw : w < n + 1, (Gn n ps 0 k).Reachable root ⟨w, hw⟩ := by
  intro f
  induction f with
  | zero =>
    intro u b hu hr w hw
    simp only [wlist, List.mem_singleton] at hw
    subst hw; exact ⟨hu, hr⟩
  | succ f ih =>
    intro u b hu hr w hw
    simp only [wlist, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨hu, hr⟩
    · have hcn : (if b then k else 0) < n := by split_ifs <;> omega
      obtain ⟨hp, hpu, hpc⟩ := of_check2 h2 hu hcn
      refine ih _ (!b) hp (hr.trans (Adj.reachable ?_)) w hw
      rw [Gn_adj]
      refine ⟨fun h => hpu (congrArg Fin.val h).symm, ?_⟩
      show cN n ps u (partnerN n st u (if b then k else 0)) = 0 ∨
        cN n ps u (partnerN n st u (if b then k else 0)) = k
      rw [hpc]
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl

lemma Gn_zero_connected (hn : 0 < n) (h2 : check2 n st ps = true) (h4 : check4 n st = true)
    {k : ℕ} (hk0 : k ≠ 0) (hk : k < n) : (Gn n ps 0 k).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨n, by omega⟩, ?_⟩
  intro w
  obtain ⟨_, h⟩ := walk_reachable (st := st) hn h2 hk ⟨n, by omega⟩ n n false (by omega)
    (Reachable.refl _) w.val (of_check4 h4 hk0 hk w.isLt)
  exact h

lemma Gn_connected (hn : 0 < n) (h2 : check2 n st ps = true) (h3 : check3 n ps = true)
    (hI : checkInj n = true) (hS : checkSurj n = true) (h4 : check4 n st = true)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) : (Gn n ps i j).Connected := by
  set k := (j + n - i) % n with hk
  have hkj : (k + i) % n = j := by
    rw [hk, Nat.mod_add_mod, show j + n - i + i = j + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hi] at hkj; exact hij hkj
  have hkn : k < n := Nat.mod_lt _ hn
  have hG := Gn_zero_connected (ps := ps) hn h2 h4 hk0 hkn
  let τ : Fin (n + 1) → Fin (n + 1) := fun u => ⟨tauN n i u.val, tauN_lt hn i u.isLt⟩
  let φ : Gn n ps 0 k →g Gn n ps i j :=
    { toFun := τ
      map_rel' := by
        intro u v huv
        rw [Gn_adj] at huv ⊢
        obtain ⟨hne, hc⟩ := huv
        have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
        refine ⟨fun h => hne' (tauN_inj hn hI i u.isLt v.isLt (congrArg Fin.val h)), ?_⟩
        show cN n ps (tauN n i u.val) (tauN n i v.val) = i ∨
          cN n ps (tauN n i u.val) (tauN n i v.val) = j
        rw [tauN_col hn h3 hI i u.isLt v.isLt hne']
        rcases hc with hc | hc
        · left; rw [hc, Nat.zero_add, Nat.mod_eq_of_lt hi]
        · right; rw [hc, hkj] }
  refine (connected_iff_exists_forall_reachable _).mpr ⟨φ ⟨n, by omega⟩, ?_⟩
  intro w
  obtain ⟨u, hu, hw⟩ := tauN_surj hn hS i w.isLt
  have : φ ⟨u, hu⟩ = w := Fin.ext hw
  rw [← this]
  exact (hG.preconnected _ _).map φ

theorem isPerfect (hn : 0 < n) (h1 : check1 n st ps = true) (h2 : check2 n st ps = true)
    (h3 : check3 n ps = true) (hI : checkInj n = true) (hS : checkSurj n = true)
    (h4 : check4 n st = true) :
    OneFactorization.IsPerfectOneFactorization (starterColoring n hn ps) := by
  refine ⟨?_, ?_⟩
  · intro u v w huv huw hvw hc
    have hc' := congrArg Fin.val hc
    rw [starterColoring_val, starterColoring_val] at hc'
    have hv := of_check1 h1 u.isLt v.isLt (fun h => huv (Fin.ext h))
    have hw := of_check1 h1 u.isLt w.isLt (fun h => huw (Fin.ext h))
    rw [hc'] at hv
    exact hvw (Fin.ext (hv.symm.trans hw))
  · intro i j hij
    have hi : i.val < n := by have := i.isLt; omega
    have hj : j.val < n := by have := j.isLt; omega
    have hG := Gn_connected (ps := ps) hn h2 h3 hI hS h4 hi hj (fun h => hij (Fin.ext h))
    have : (SimpleGraph.fromRel fun u v ↦ starterColoring n hn ps s(u, v) = i ∨
        starterColoring n hn ps s(u, v) = j) = Gn n ps i.val j.val := by
      ext u v
      simp only [fromRel_adj, Gn, Fin.ext_iff, starterColoring_val]
    rw [this]; exact hG

end Generic

end P1FStarter
