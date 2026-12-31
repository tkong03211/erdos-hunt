# WOWII 389a (main `4 ∣ n` and `variants.ceil`): PROVE agent report

**Status: PARTIAL.** There is no full proof and no counterexample. The conjecture is proved
(on paper) for all graphs outside an explicit residual regime. A Lean proof covers the sparse
case |E| ≤ n, which includes trees and unicyclic graphs.

Notation:

- G is connected with n > 2 vertices.
- m = `degreeSequenceMultiplicity` ≥ 2.
- k is the quartile index: k = n/4 (main), k = ⌈n/4⌉ (ceil). In both cases n ≤ 4k.
- q = d_k.
- a = #{v : deg v ≤ 2}.
- RHS = m(q+a) − 1.
- A counterexample needs γ₂ ≥ m(q+a).

## 1. Elementary facts

- **F1.** m ≥ 2. A connected graph has all degrees in [1, n−1], so pigeonhole applies.
  (Lean: `two_le_degreeSequenceMultiplicity`.)
- **F2.** γ₂ ≤ n. So the bound is trivial when 2(q+a) ≥ n+1. (Lean: `bound_of_le_two_mul`.)
- **F3.** If |E| ≤ n, then n ≤ 2a, because Σdeg ≥ 3(n−a) + a. Together with q ≥ 1 this puts
  the graph in the trivial case. So **trees and unicyclic graphs satisfy both statements.**
  (Lean: `conjecture389a_of_card_edges_le`, `conjecture389a_ceil_of_card_edges_le`.)
- **F4 (h-index lemma).** Let S be a set of vertices with deg v ≥ |S|+1 for every v ∈ S. Then
  V∖S is 2-dominating, so γ₂ ≤ n − |S|. In general γ₂ = n − max{|S| : every v ∈ S has at
  least 2 neighbours outside S}.
- **F5.** Every vertex of degree ≤ 2 lies among the first k−1 positions when q ≥ 3. Each
  degree value occurs at most m times. Together these give k ≤ a + m(q−2) and a ≤ 2m.
- **F6.** For q ≥ 3: RHS ≥ k + 2m − 1 + (m−1)a ≥ n/4 + a + 3. A counterexample therefore
  always needs γ₂ > n/4 + 2m + (m−1)a − 1.

## 2. The case q ≤ 2 is closed

- **q = 1.** There are at least k leaves, so m ≥ k and a ≥ k. Then RHS ≥ k(k+1) − 1 ≥ n − 1 ≥ γ₂
  once k ≥ 3. A connected graph on n ≥ 3 vertices has γ₂ ≤ n−1.
- **q = 2.** Here m ≥ ⌈k/2⌉ and a ≥ k, which leaves only k ≤ 4 (n ≤ 16) and forces m = 2.
  - For k = 3 (n = 11, 12): a = 3, and at least 6 vertices have degree ≥ 4. F4 gives
    γ₂ ≤ n−3 ≤ 9 = RHS.
  - For k = 4 (n = 13..16): a = 4, and at least n−10 vertices have degree ≥ 6. F4 gives
    γ₂ ≤ 11 = RHS.
- **n ≤ 10.** Exhaustive check with geng plus exact γ₂ (`g2.c`):
  - ceil: no violation for n ≤ 10 (11,716,571 graphs at n = 10); the maximum of γ₂ − RHS is −2.
  - main: no violation for n = 4, 8.
  - floor: sanity check reproduces the known counterexample `J??FFfwt{__` (gap +1).

## 3. Main theorem (paper proof): degree-sequence filter, and q ≥ 19 ⇒ true

**Lemma (random alteration).** For every graph and every p ∈ (0,1):

  γ₂ ≤ F_p := a + Σ_{deg v ≥ 3} h_p(deg v), where h_p(d) = min(1, p + (1−p)[(1−p)^d + dp(1−p)^{d−1}]).

Proof:

1. Put every vertex of degree ≤ 2 into D, and every vertex with h_p = 1.
2. Put each other vertex into D independently with probability p.
3. Add every vertex that has at most one neighbour in D.

Every neighbour is in D with probability ≥ p, independently, so a vertex of degree d is added
with probability at most (1−p)·P(Bin(d,p) ≤ 1). Taking expectations gives the bound.

The bound was checked against exact γ₂ on all connected graphs with 7 vertices (`chk.py`).

**Consequence.** If min_p F_p < m(q+a), then *no realisation of that degree sequence is a
counterexample*. The tool `filter.py` implements this test.

**Worst case.** h_p is decreasing, n − a ≤ 3a + 4m(q−2), and each value occurs at most m times.
So F_p ≤ a + m·Σ_{d=3}^{4q−6+⌈3a/m⌉} h_p(d). Optimising p numerically (`q0d.py`, with an analytic
tail argument for m > 60):

- **q ≥ 19 ⇒ the conjecture holds** (main and ceil, every m, every a).
- **q = 3 ⇒ it holds unless m = 2** (and a ∈ {1..4}, n ≤ 24).
- For 4 ≤ q ≤ 18 the worst case fails, but only narrowly. At a = 0, Σh/q is 1.11 at q = 4,
  1.18 at q = 10 and 1.01 at q = 18.

## 4. Residual regime: where a counterexample must live

A counterexample to main or ceil must satisfy all of the following:

1. **3 ≤ q ≤ 18.** At q = 3 it additionally needs m = 2, a ∈ {1..4}, n ≤ 24.
2. **a is small.** For m ≤ 8, the packed worst cases survive only with a ≤ 4, and usually a ≤ 2
   (table in `resid.py`).
3. **The degree sequence is close to perfectly packed.**
   - n ≈ 4k. For ceil this means n ≡ 0 or nearly 0 mod 4; for main it is automatic.
   - The bottom quartile uses every value 3..q about m times each.
   - The top 3/4 of vertices use consecutive values q+1 … ≈ 4q−6, also about m times each.
   - So degrees are roughly uniform on [3, ~4q], with every multiplicity close to m.
   - Precisely: min_p F_p(seq) ≥ m(q+a). **Use `filter.py` to prune degree sequences.**
4. **γ₂ ≥ m(q+a) ≈ n·q/(4(q−2))**, i.e. roughly 0.5n at q = 4, 0.42n at q = 5, 0.31n at q = 10.
   This is a very high 2-domination ratio for graphs with δ ≥ 3 and average degree about 2q.
   - For context, exhaustive search finds γ₂ ≤ n/2 for all δ ≥ 3 graphs with n ≤ 10 and all
     cubic graphs with n ≤ 16. That suggests (but does not prove) that q = 4 needs a graph at
     the δ≥3 extremal ratio while having degrees spread over 3..10.
5. Additionally: q ≥ 3 forces RHS ≥ n/4 + a + 3 (F6), and γ₂ ≤ n − h, where h is the
   h-index-type quantity of F4.

## 5. Constructions tried

- **Packed worst-case sequences.** These have degrees 3..4q−6, each exactly m times, n = 4m(q−2).
  Random connected realisations were followed by a degree-preserving double-edge-swap
  hill-climb on exact γ₂ (MaxSAT, `g2sat.py`, 300 steps).
  | q | m | n  | best γ₂ | needed |
  |---|---|----|---------|--------|
  | 4 | 2 | 16 | 5       | 8      |
  | 4 | 3 | 24 | 8       | 12     |
  | 4 | 4 | 32 | 10      | 16     |
  | 5 | 2 | 24 | 7       | 10     |
  | 5 | 3 | 36 | 11      | 15     |
  | 6 | 2 | 32 | 9       | 12     |

  The gap is 3–6, far from a violation.
- **Floor witness `J??FFfwt{__`** (degrees 1,1,3,3,4,4,5,5,6,6,8, γ₂ = 6).
  - It works for floor only: the floor index lands on a leaf (q = 1), so RHS = 2(1+2)−1 = 5.
  - Under ceil, q = 3 and RHS = 9. The filter already excludes its degree sequence for ceil
    (F = 7.6 < 10).
  - The trick needs #leaves ≥ k, and that forces m ≥ k. RHS is then at least k(k+1) − 1. So
    the trick cannot scale to n ≥ 9 for ceil or main (Section 2).
- **Heuristic** (not proved). Gadget and "dense core + sparse periphery" designs fail. A
  high-degree vertex next to low-degree vertices caps their LP-dual weight. Per-degree-class
  gadgets give γ₂ ≈ m·Σ_d c(d) with c(d) ≈ (ln d)/d, against a needed m·q.

**Assessment: I lean towards the main and ceil statements being TRUE.** The residual is a narrow
band, but it is infinite in m. Closing it needs a structural argument beyond degree-sequence
counting, e.g. a better alteration step, or a proof that γ₂ ≤ n/2 for δ ≥ 3 combined with
spread degrees.

## 6. Lean status

File `ErdosHunt/WOW389aProof.lean`, registered in `ErdosHunt.lean`.

- `two_le_degreeSequenceMultiplicity`: m ≥ 2 for connected G with n ≥ 2.
- `bound_of_le_two_mul`: for any index k, n+1 ≤ 2(q+a) implies the 389a bound.
- `two_mul_A2_ge_of_card_edges_le`: |E| ≤ n implies n ≤ 2a.
- `conjecture389a_of_card_edges_le`: the exact FC main statement, plus the hypothesis |E| ≤ n.
- `conjecture389a_ceil_of_card_edges_le`: the exact FC ceil statement, plus the hypothesis |E| ≤ n.

Build and checks:

- `lake build` passes.
- `scripts/check_clean.sh` passes.
- `scripts/axioms.lean` reports only [propext, Classical.choice, Quot.sound].
- No `native_decide`.
- Build fix: the root module `ErdosHunt` was not matched by the lib glob `ErdosHunt.+`, so
  `import ErdosHunt` in `scripts/axioms.lean` failed. I added `"ErdosHunt"` to `globs` in
  `lakefile.toml`.

Not formalised: the q ≤ 2 argument (it needs the n ≤ 10 enumeration) and the probabilistic
lemma.

## Files

All files are in `swarm/wow389a-prove/`:

- `filter.py`: degree-sequence filter.
- `g2.c`: exhaustive geng filter with exact γ₂.
- `g2sat.py`: MaxSAT γ₂ and hill-climb.
- `q0d.py`, `resid.py`: worst-case regime computations.
- `chk.py`: checks the lemma against exact γ₂.
