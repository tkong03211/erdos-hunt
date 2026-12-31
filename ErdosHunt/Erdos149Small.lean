import FormalConjectures.ErdosProblems.«149»

/-!
# Erdős Problem 149: small cases and structural lemmas

Partial results towards `Erdos149.erdos_149`, proved against the exact formal-conjectures
definitions `SimpleGraph.strongChromaticIndex` / `SimpleGraph.StronglyIndependent`.

* `Erdos149Small.strongChromaticIndex_eq_zero_of_maxDegree_eq_zero`: edgeless graphs have `sq = 0`.
* `Erdos149Small.erdos_149_maxDegree_le_two`: the conjecture (literal FC statement) for `Δ ≤ 2`.
* `Erdos149Small.erdos_149_of_card_edgeSet_le`: the conjecture holds if `|E| ≤ 5Δ²/4`.
* `Erdos149Small.strongChromaticIndex_mono`: `H ≤ G → sq(H) ≤ sq(G)`.
* `Erdos149Small.strongChromaticIndex_le_of_degenerate`: degeneracy (core) bound.
* `Erdos149Small.exists_core_of_counterexample`: any counterexample contains a nonempty set
  `S` of edges in which every edge conflicts with at least `⌊5Δ²/4⌋` other edges of `S`
  (for `Δ = 4`: a "20-core" of the conflict graph `L(G)²`).
-/

open Finset SimpleGraph

namespace Erdos149Small

variable {V : Type*}

/- ### Basic facts -/

/-- A graph with no edges has strong chromatic index `0`. -/
theorem strongChromaticIndex_eq_zero_of_edgeSet_empty [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∀ u v, ¬ G.Adj u v) : G.strongChromaticIndex = 0 := by
  have hc : G.IsStrongEdgeColoring (k := 0) (fun e => absurd e.2 (by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ u v => exact h u v)) := by
    intro e
    exact absurd e.2 (by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ u v => exact h u v)
  exact Nat.eq_zero_of_le_zero (G.strongChromaticIndex_le_of_coloring _ hc)

theorem strongChromaticIndex_eq_zero_of_maxDegree_eq_zero [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree = 0) : G.strongChromaticIndex = 0 := by
  apply strongChromaticIndex_eq_zero_of_edgeSet_empty
  intro u v huv
  have h1 : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩
  have h2 := G.degree_le_maxDegree u
  omega

/-- The literal Erdős–Nešetřil bound for `Δ ≤ 2` (FC statement, restricted to `maxDegree ≤ 2`).
For `Δ = 1, 2` it follows from the greedy bound `2Δ² - 2Δ + 1 ∈ {1, 5}`; `Δ = 0` needs the
edgeless case since the greedy bound gives `1`. Sharp at `Δ = 2` by `C₅` (`c5Blowup 1`). -/
theorem erdos_149_maxDegree_le_two (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.maxDegree ≤ 2) :
    (G.strongChromaticIndex : ℝ) ≤ 5 / 4 * (G.maxDegree : ℝ) ^ 2 := by
  classical
  have hgr := G.strongChromaticIndex_le_two_mul_sq
  interval_cases hD : G.maxDegree
  · rw [strongChromaticIndex_eq_zero_of_maxDegree_eq_zero G hD]; norm_num
  · have : G.strongChromaticIndex ≤ 1 := by simpa using hgr
    have : (G.strongChromaticIndex : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  · have : G.strongChromaticIndex ≤ 5 := by simpa using hgr
    have : (G.strongChromaticIndex : ℝ) ≤ 5 := by exact_mod_cast this
    linarith

/-- Natural-number form of the conjectured bound: since `sq` is a natural number,
`sq ≤ (5/4)Δ²` (over `ℝ`) iff `sq ≤ ⌊5Δ²/4⌋`. -/
theorem real_bound_iff (s D : ℕ) : (s : ℝ) ≤ 5 / 4 * (D : ℝ) ^ 2 ↔ s ≤ 5 * D ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  constructor
  · intro h
    have : ((s * 4 : ℕ) : ℝ) ≤ ((5 * D ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((s * 4 : ℕ) : ℝ) ≤ ((5 * D ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith

/-- The conjecture holds trivially whenever `|E(G)| ≤ 5Δ²/4`. -/
theorem erdos_149_of_card_edgeSet_le (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet]
    (h : (Fintype.card G.edgeSet : ℝ) ≤ 5 / 4 * (G.maxDegree : ℝ) ^ 2) :
    (G.strongChromaticIndex : ℝ) ≤ 5 / 4 * (G.maxDegree : ℝ) ^ 2 :=
  le_trans (by exact_mod_cast G.strongChromaticIndex_le_card_edgeSet) h

/-- Hence a counterexample has more than `5Δ/2` vertices (handshake: `2|E| ≤ nΔ`).
For `Δ = 4` this gives `n ≥ 11`. -/
theorem card_gt_of_counterexample (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (h : ¬ (G.strongChromaticIndex : ℝ) ≤ 5 / 4 * (G.maxDegree : ℝ) ^ 2) :
    5 * G.maxDegree < 2 * Fintype.card V := by
  classical
  have hE : ¬ (Fintype.card G.edgeSet : ℝ) ≤ 5 / 4 * (G.maxDegree : ℝ) ^ 2 :=
    fun h' => h (erdos_149_of_card_edgeSet_le V G h')
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ v, G.degree v ≤ ∑ _v : V, G.maxDegree :=
    Finset.sum_le_sum (fun v _ => G.degree_le_maxDegree v)
  rw [sum_const, card_univ, smul_eq_mul, hsum] at hle
  rw [← edgeFinset_card] at hE
  have hD : 0 < G.maxDegree := by
    rcases Nat.eq_zero_or_pos G.maxDegree with h0 | h0
    · exfalso; apply h
      rw [strongChromaticIndex_eq_zero_of_maxDegree_eq_zero G h0, h0]; norm_num
    · exact h0
  have hE' : 5 * G.maxDegree ^ 2 < 4 * G.edgeFinset.card := by
    have : ¬ ((4 * G.edgeFinset.card : ℕ) : ℝ) ≤ ((5 * G.maxDegree ^ 2 : ℕ) : ℝ) := by
      push_cast; intro h'; exact hE (by linarith)
    exact_mod_cast not_le.1 this
  -- 5 D² < 4|E| ≤ 2 n D
  have : 5 * G.maxDegree * G.maxDegree < 2 * Fintype.card V * G.maxDegree := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right this


/-- Any graph with an edge has `sq ≥ 1` (so `sq` is not degenerate via `sInf ∅ = 0`). -/
theorem one_le_strongChromaticIndex_of_adj [Fintype V] (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) : 1 ≤ G.strongChromaticIndex := by
  classical
  obtain ⟨c, -⟩ := G.exists_strongEdgeColoring
  have := (c ⟨s(u, v), huv⟩).pos
  omega

/-- Audit example: `sq(K₂) = 1`. -/
theorem strongChromaticIndex_K2 : (⊤ : SimpleGraph (Fin 2)).strongChromaticIndex = 1 := by
  classical
  refine le_antisymm ?_ (one_le_strongChromaticIndex_of_adj _ (u := 0) (v := 1) (by decide))
  have h := (⊤ : SimpleGraph (Fin 2)).strongChromaticIndex_le_two_mul_sq
  rw [maxDegree_top] at h
  simpa using h

/- ### Monotonicity -/

/-- The strong chromatic index is monotone under taking subgraphs on the same vertex type
(deleting edges; deleting a vertex = deleting all its edges). -/
theorem strongChromaticIndex_mono [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    H.strongChromaticIndex ≤ G.strongChromaticIndex := by
  classical
  obtain ⟨c, hc⟩ := G.exists_strongEdgeColoring
  let ι : H.edgeSet → G.edgeSet := fun e => ⟨e.1, edgeSet_mono hHG e.2⟩
  refine H.strongChromaticIndex_le_of_coloring (c ∘ ι) ?_
  intro e f hef hcol
  have hne : ι e ≠ ι f := fun h => hef (Subtype.ext (by simpa [ι] using congrArg Subtype.val h))
  have := hc (ι e) (ι f) hne hcol
  intro u hu v hv
  obtain ⟨h1, h2⟩ := this u hu v hv
  exact ⟨h1, fun h => h2 (hHG h)⟩

/- ### Degeneracy ("core") bound -/

open scoped Classical in
/-- Degeneracy greedy colouring: if every nonempty finite set `s` contains a point with at most
`d` conflicts inside `s`, then `d + 1` colours suffice. -/
theorem exists_coloring_of_degenerate {α : Type*} [Fintype α]
    (R : α → α → Prop) (hR : ∀ a b, R a b → R b a) (d : ℕ)
    (hd : ∀ s : Finset α, s.Nonempty → ∃ a ∈ s, (s.filter (fun b => b ≠ a ∧ R a b)).card ≤ d) :
    ∃ c : α → Fin (d + 1), ∀ a b, a ≠ b → R a b → c a ≠ c b := by
  have key : ∀ n, ∀ s : Finset α, s.card = n → ∃ c : α → Fin (d + 1),
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b → c a ≠ c b := by
    intro n
    induction n with
    | zero =>
      intro s hs
      exact ⟨fun _ => 0, by simp [card_eq_zero.1 hs]⟩
    | succ n ih =>
      intro s hs
      obtain ⟨x, hxs, hx⟩ := hd s (card_pos.1 (by omega))
      obtain ⟨c, hc⟩ := ih (s.erase x) (by rw [card_erase_of_mem hxs]; omega)
      have hsub : (s.erase x).filter (fun b => R x b) ⊆ s.filter (fun b => b ≠ x ∧ R x b) := by
        intro b hb
        simp only [mem_filter, mem_erase] at hb ⊢
        exact ⟨hb.1.2, hb.1.1, hb.2⟩
      have hlt : (((s.erase x).filter (fun b => R x b)).image c).card <
          (univ : Finset (Fin (d + 1))).card := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans ((card_le_card hsub).trans hx))
      obtain ⟨col, -, hcol⟩ := exists_mem_notMem_of_card_lt_card hlt
      refine ⟨Function.update c x col, ?_⟩
      intro a ha b hb hab hRab
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact absurd (hax.trans hbx.symm) hab
      · subst hax
        rw [Function.update_self, Function.update_of_ne hbx]
        intro h
        exact hcol (mem_image.2 ⟨b, mem_filter.2 ⟨mem_erase.2 ⟨hbx, hb⟩, hRab⟩, h.symm⟩)
      · subst hbx
        rw [Function.update_self, Function.update_of_ne hax]
        intro h
        exact hcol (mem_image.2 ⟨a, mem_filter.2 ⟨mem_erase.2 ⟨hax, ha⟩, hR _ _ hRab⟩, h⟩)
      · rw [Function.update_of_ne hax, Function.update_of_ne hbx]
        exact hc a (mem_erase.2 ⟨hax, ha⟩) b (mem_erase.2 ⟨hbx, hb⟩) hab hRab
  obtain ⟨c, hc⟩ := key _ univ rfl
  exact ⟨c, fun a b hab h => hc a (mem_univ _) b (mem_univ _) hab h⟩

open scoped Classical in
/-- **Core bound.** If every nonempty set `S` of edges contains an edge that is not strongly
independent of at most `d` other edges of `S`, then `sq(G) ≤ d + 1`. -/
theorem strongChromaticIndex_le_of_degenerate [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ S : Finset G.edgeSet, S.Nonempty →
      ∃ e ∈ S, (S.filter (fun f => f ≠ e ∧ ¬ G.StronglyIndependent e.1 f.1)).card ≤ d) :
    G.strongChromaticIndex ≤ d + 1 := by
  obtain ⟨c, hc⟩ := exists_coloring_of_degenerate
    (fun e f : G.edgeSet => ¬ G.StronglyIndependent e.1 f.1)
    (fun a b h h' => h h'.symm) d
    (fun S hS => by obtain ⟨e, he, h⟩ := hd S hS; exact ⟨e, he, by convert h⟩)
  refine G.strongChromaticIndex_le_of_coloring c ?_
  intro e f hef hcol
  by_contra h
  exact hc e f hef h hcol

open scoped Classical in
/-- **Core of a counterexample.** If `G` violates the Erdős–Nešetřil bound, there is a nonempty
set `S` of edges such that every `e ∈ S` fails to be strongly independent of at least
`⌊5Δ²/4⌋` other edges of `S`. For `Δ = 4`: every edge of `S` has `≥ 20` conflicts inside `S`,
i.e. the 20-core of the conflict graph `L(G)²` is nonempty. -/
theorem exists_core_of_counterexample (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (h : ¬ (G.strongChromaticIndex : ℝ) ≤ 5 / 4 * (G.maxDegree : ℝ) ^ 2) :
    ∃ S : Finset G.edgeSet, S.Nonempty ∧ ∀ e ∈ S,
      5 * G.maxDegree ^ 2 / 4 ≤
        (S.filter (fun f => f ≠ e ∧ ¬ G.StronglyIndependent e.1 f.1)).card := by
  rw [real_bound_iff] at h
  by_contra hS
  push Not at hS
  rcases Nat.eq_zero_or_pos G.maxDegree with h0 | hpos
  · apply h
    rw [strongChromaticIndex_eq_zero_of_maxDegree_eq_zero G h0]
    exact Nat.zero_le _
  · have h4 : 1 ≤ 5 * G.maxDegree ^ 2 / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    apply h
    have := strongChromaticIndex_le_of_degenerate G (5 * G.maxDegree ^ 2 / 4 - 1) (by
      intro S hSne
      obtain ⟨e, he, hlt⟩ := hS S hSne
      exact ⟨e, he, by omega⟩)
    omega

end Erdos149Small
