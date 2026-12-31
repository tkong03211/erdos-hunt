import FormalConjectures.WrittenOnTheWallII.GraphConjecture389a

/-!
# WOWII Conjecture 389a: partial results

Partial results towards `WrittenOnTheWallII.GraphConjecture389a.conjecture389a` and
`conjecture389a.variants.ceil`. Notation: `m = degreeSequenceMultiplicity G`,
`q = sortedDegree G k`, `a = #{v | deg v ≤ 2}`.

* `two_le_degreeSequenceMultiplicity`: a connected graph on `n ≥ 2` vertices has `m ≥ 2`.
* `bound_of_le_two_mul`: for any index `k`, if `n + 1 ≤ 2 (q + a)` then
  `γ₂ ≤ m (q + a) - 1`.
* `two_mul_A2_ge_of_card_edges_le`: a connected graph with `|E| ≤ n` has `n ≤ 2a`.
* `conjecture389a_of_card_edges_le`, `conjecture389a_ceil_of_card_edges_le`: both the main
  statement and the ceil variant hold for connected graphs with at most `n` edges
  (in particular for all trees and all unicyclic graphs).
-/

namespace ErdosHunt.WOW389a

open SimpleGraph WrittenOnTheWallII.GraphConjecture389a

variable {α : Type*} [Fintype α]

/-- `x ∈ l → x ≤ l.max?.getD 0` for lists of naturals. -/
lemma le_max?_getD_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.max?.getD 0 := by
  cases h : l.max? with
  | none => simp_all
  | some z =>
    rw [List.max?_eq_some_iff] at h
    simpa using h.2 x hx

lemma degreeSequence_count (G : SimpleGraph α) [DecidableRel G.Adj] (d : ℕ) :
    (degreeSequence G).count d = (Finset.univ.filter fun v => G.degree v = d).card := by
  unfold degreeSequence
  rw [← Multiset.coe_count, Multiset.sort_eq, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

lemma degreeSequence_length (G : SimpleGraph α) [DecidableRel G.Adj] :
    (degreeSequence G).length = Fintype.card α := by
  unfold degreeSequence
  rw [Multiset.length_sort]
  simp [Finset.card_univ]

lemma mem_degreeSequence {G : SimpleGraph α} [DecidableRel G.Adj] {d : ℕ}
    (hd : d ∈ degreeSequence G) : ∃ v, G.degree v = d := by
  unfold degreeSequence at hd
  rw [Multiset.mem_sort, Multiset.mem_map] at hd
  obtain ⟨v, -, hv⟩ := hd
  exact ⟨v, hv⟩

/-- Every vertex of a connected graph on at least two vertices has positive degree. -/
lemma degree_pos_of_connected {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 ≤ Fintype.card α) (v : α) : 0 < G.degree v := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact h.preconnected.degree_pos_of_nontrivial v

/-- Pigeonhole: a connected graph on `n ≥ 2` vertices has two vertices of equal degree,
hence the largest multiplicity in its degree sequence is at least `2`. -/
theorem two_le_degreeSequenceMultiplicity {G : SimpleGraph α} [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 ≤ Fintype.card α) : 2 ≤ degreeSequenceMultiplicity G := by
  classical
  have hmaps : ∀ v ∈ (Finset.univ : Finset α),
      G.degree v ∈ Finset.Icc 1 (Fintype.card α - 1) := by
    intro v _
    have h1 := degree_pos_of_connected h hn v
    have h2 := G.degree_lt_card_verts v
    simp only [Finset.mem_Icc]; omega
  have hlt : (Finset.Icc 1 (Fintype.card α - 1)).card < (Finset.univ : Finset α).card := by
    simp [Finset.card_univ]; omega
  obtain ⟨u, -, v, -, huv, hdeg⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hc : 2 ≤ (degreeSequence G).count (G.degree u) := by
    rw [degreeSequence_count]
    have : ({u, v} : Finset α) ⊆ Finset.univ.filter fun w => G.degree w = G.degree u := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [hdeg]
    calc 2 = ({u, v} : Finset α).card := (Finset.card_pair huv).symm
      _ ≤ _ := Finset.card_le_card this
  have hmem : G.degree u ∈ degreeSequence G := by
    unfold degreeSequence
    rw [Multiset.mem_sort, Multiset.mem_map]
    exact ⟨u, Finset.mem_univ_val u, rfl⟩
  unfold degreeSequenceMultiplicity
  refine le_trans hc (le_max?_getD_of_mem ?_)
  exact List.mem_map.mpr ⟨_, hmem, rfl⟩

/-- **Trivial regime.** For any quartile index `k`, if `n + 1 ≤ 2 (q + a)` then the 389a bound
holds (because `γ₂ ≤ n` and `m ≥ 2`). -/
theorem bound_of_le_two_mul (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) (k : ℕ)
    (hk : Fintype.card α + 1 ≤
      2 * (sortedDegree G k + (Finset.univ.filter fun v => G.degree v ≤ 2).card)) :
    (G.kDominationNumber 2 : ℤ) ≤ degreeSequenceMultiplicity G *
      (sortedDegree G k + (Finset.univ.filter fun v => G.degree v ≤ 2).card) - 1 := by
  have hm := two_le_degreeSequenceMultiplicity h (by omega)
  have hg := G.kDominationNumber_le_card 2
  have hmx := Nat.mul_le_mul_right
    (sortedDegree G k + (Finset.univ.filter fun v => G.degree v ≤ 2).card) hm
  have key : G.kDominationNumber 2 + 1 ≤ degreeSequenceMultiplicity G *
      (sortedDegree G k + (Finset.univ.filter fun v => G.degree v ≤ 2).card) := by omega
  have key' : ((G.kDominationNumber 2 + 1 : ℕ) : ℤ) ≤ ((degreeSequenceMultiplicity G *
      (sortedDegree G k + (Finset.univ.filter fun v => G.degree v ≤ 2).card) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr key
  push_cast at key'
  linarith

/-- In a connected graph with at most `n` edges, at least half the vertices have degree `≤ 2`. -/
theorem two_mul_A2_ge_of_card_edges_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 ≤ Fintype.card α) (hE : G.edgeFinset.card ≤ Fintype.card α) :
    Fintype.card α ≤ 2 * (Finset.univ.filter fun v => G.degree v ≤ 2).card := by
  set A := Finset.univ.filter fun v => G.degree v ≤ 2
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hpt : ∀ v, (if G.degree v ≤ 2 then 1 else 3) ≤ G.degree v := by
    intro v
    have := degree_pos_of_connected h hn v
    split_ifs <;> omega
  have hlow : ∑ v, (if G.degree v ≤ 2 then 1 else 3) ≤ ∑ v, G.degree v :=
    Finset.sum_le_sum fun v _ => hpt v
  have hite : ∑ v : α, (if G.degree v ≤ 2 then 1 else 3) = A.card + 3 * (Fintype.card α - A.card) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset α)) (fun v => G.degree v ≤ 2)
    rw [Finset.card_univ] at hc
    simp only [A]
    omega
  have hA : A.card ≤ Fintype.card α := by
    simpa [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset α) _
  omega

/-- `sortedDegree G k ≥ 1` for `1 ≤ k ≤ n` in a connected graph on `n ≥ 2` vertices. -/
lemma one_le_sortedDegree {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 ≤ Fintype.card α) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card α) :
    1 ≤ sortedDegree G k := by
  unfold sortedDegree
  have hlen : k - 1 < (degreeSequence G).length := by rw [degreeSequence_length]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  obtain ⟨v, hv⟩ := mem_degreeSequence (List.getElem_mem hlen)
  rw [← hv]
  exact degree_pos_of_connected h hn v

/-- Conjecture 389a (main statement, `4 ∣ n`) holds for connected graphs with `|E| ≤ n`,
in particular for trees and unicyclic graphs. -/
theorem conjecture389a_of_card_edges_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α) (h4 : 4 ∣ Fintype.card α)
    (hE : G.edgeFinset.card ≤ Fintype.card α) :
    let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
    (G.kDominationNumber 2 : ℤ) ≤
      degreeSequenceMultiplicity G * (sortedDegree G (Fintype.card α / 4) + A2.card) - 1 := by
  intro A2
  have hA := two_mul_A2_ge_of_card_edges_le G h (by omega) hE
  have hq := one_le_sortedDegree h (by omega) (k := Fintype.card α / 4)
    (by omega) (by omega)
  exact bound_of_le_two_mul G h hn _ (by omega)

/-- Conjecture 389a, ceil variant, holds for connected graphs with `|E| ≤ n`. -/
theorem conjecture389a_ceil_of_card_edges_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α)
    (hE : G.edgeFinset.card ≤ Fintype.card α) :
    let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
    (G.kDominationNumber 2 : ℤ) ≤ degreeSequenceMultiplicity G *
      (sortedDegree G ((Fintype.card α + 3) / 4) + A2.card) - 1 := by
  intro A2
  have hA := two_mul_A2_ge_of_card_edges_le G h (by omega) hE
  have hq := one_le_sortedDegree h (by omega) (k := (Fintype.card α + 3) / 4)
    (by omega) (by omega)
  exact bound_of_le_two_mul G h hn _ (by omega)

end ErdosHunt.WOW389a
