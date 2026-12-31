# Erdős #149 (strong chromatic index, sq(G) ≤ 5Δ²/4): PROVE agent report

**Status: partial.** The formalization is faithful (no exploitable quirk). The conjecture is now
proved in Lean for Δ ≤ 2, along with a set of structural lemmas, the main one being the
**core-of-a-counterexample** theorem. Computationally (geng plus a Python script, not Lean-verified), **every graph with Δ ≤ 4 on at
most 13 vertices has sq ≤ 20.** A counterexample therefore needs at least 14 vertices.

## 1. Formalization audit (`Erdos149.erdos_149`)

Definitions are in `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean`.

- `StronglyIndependent e f := ∀ u ∈ e, ∀ v ∈ f, u ≠ v ∧ ¬ G.Adj u v`. This is correct: the edges
  are disjoint and no edge joins them, i.e. {e, f} is an induced matching.
- `IsStrongEdgeColoring c` (with `c : G.edgeSet → Fin k`) requires distinct edges of the same
  colour to be strongly independent. Correct.
- `strongChromaticIndex := sInf {k | ∃ c : G.edgeSet → Fin k, IsStrongEdgeColoring c}`.
  - **sInf ∅ = 0 pitfall: not an issue.** For finite V the set is nonempty, because an
    injective colouring with |E| colours always works (`exists_strongEdgeColoring`). So the
    infimum is attained.
  - Edgeless graph: k = 0 works (the empty function on an empty edge set), so sq = 0, and Δ = 0
    gives 0 ≤ 0. Proved: `strongChromaticIndex_eq_zero_of_maxDegree_eq_zero`.
  - Any graph with an edge has sq ≥ 1 (`one_le_strongChromaticIndex_of_adj`). K₂ has sq = 1 and
    Δ = 1, so 1 ≤ 1.25 (`strongChromaticIndex_K2`).
  - Matchings (Δ = 1) give sq = 1. Paths and cycles (Δ = 2) give sq ≤ 5 via greedy; P₄ has 3,
    C₅ has 5 = 5/4·4 (tight, `variants.sharp` with t = 1). Stars K₁,Δ give sq = Δ ≤ 5Δ²/4.
- `maxDegree` (Mathlib, Fintype V) is the maximum degree, or 0 for empty V. This is the right
  notion. The statement quantifies over `DecidableRel` instances, which is harmless.
- `V : Type` (universe 0) only, which loses no generality for finite graphs.
- **Strength:** FC states 5/4·Δ² for every Δ, matching the erdosproblems.com phrasing. The
  original Erdős–Nešetřil conjecture is stronger for odd Δ, (5Δ²−2Δ+1)/4, e.g. 10 versus 11.25
  for Δ = 3. So the FC statement is the weaker, erdosproblems form, and a counterexample to FC
  needs sq > 5Δ²/4 (for Δ = 4, sq ≥ 21).
- Over ℝ the inequality is equivalent to `sq ≤ 5Δ²/4` with ℕ floor division (`real_bound_iff`),
  so there is no real-number rounding quirk.

**Verdict:** the formalization is faithful. The literal statement is neither trivially true nor
trivially false for small graphs. Existing variants: the greedy bound 2Δ²−2Δ+1 (proved),
HJK22 1.772Δ² (sorry), Δ ≤ 3 ⇒ sq ≤ 10 (sorry), and sharpness via C₅[t] (proved).

## 2. Lean results: `ErdosHunt/Erdos149Small.lean`, namespace `Erdos149Small`

No sorry, admit, axiom or `native_decide`. `#print axioms` gives only propext, Classical.choice
and Quot.sound (`scripts/axioms.lean`).

| theorem | content |
|---|---|
| `erdos_149_maxDegree_le_two` | **the FC statement for `maxDegree ≤ 2`** (sharp via C₅) |
| `strongChromaticIndex_eq_zero_of_edgeSet_empty` / `_of_maxDegree_eq_zero` | edgeless ⇒ sq = 0 |
| `one_le_strongChromaticIndex_of_adj`, `strongChromaticIndex_K2` | audit sanity checks |
| `real_bound_iff` | `(s:ℝ) ≤ 5/4·D² ↔ s ≤ 5*D^2/4` |
| `erdos_149_of_card_edgeSet_le` | the conjecture holds whenever \|E\| ≤ 5Δ²/4 |
| `card_gt_of_counterexample` | a counterexample has 2n > 5Δ (Δ = 4 ⇒ n ≥ 11) |
| `strongChromaticIndex_mono` | H ≤ G ⇒ sq(H) ≤ sq(G) |
| `exists_coloring_of_degenerate` | general degeneracy greedy colouring |
| `strongChromaticIndex_le_of_degenerate` | conflict graph d-degenerate ⇒ sq ≤ d+1 |
| `exists_core_of_counterexample` | **a counterexample has a nonempty edge set S in which every edge conflicts with ≥ ⌊5Δ²/4⌋ others of S** (Δ = 4: the 20-core of L(G)² is nonempty) |

Infrastructure: `lakefile.toml` globs changed to `["ErdosHunt", "ErdosHunt.+"]` so that the root
module `ErdosHunt` builds and `scripts/axioms.lean` (`import ErdosHunt`) works. Also,
`scripts/check_axioms.py` prints OK when given a log with no `#print axioms` output at all,
for example after an import error. Check that the log contains output before trusting it.

## 3. Structure of a Δ = 4 counterexample (sq ≥ 21), to guide the search

Notation: conf(e) is the number of edges f ≠ e that are not strongly independent of e, i.e. the
degree of e in L(G)². For e = uv and S = N(u) ∪ N(v) (which contains u and v):

  **conf(uv) = Σ_{x∈S} d(x) − e(G[S]) − 1.**

The following reductions are self-contained (elementary, except that (R1) is the Lean core theorem).

- **(R1) Core reduction (exact filter).** Let C be the 20-core of L(G)², obtained by repeatedly
  deleting edges with fewer than 20 conflicts among the remaining edges. Then
  **sq(G) ≥ 21 ⟺ χ(L(G)²[C]) ≥ 21**, by degeneracy. If C is empty, sq ≤ 20 immediately with no
  SAT call; otherwise SAT-check only C.
- **(R2) Localization.** For U ⊆ V, two edges inside U conflict in G[U] iff they conflict in G.
  Adjacency only involves their endpoints, so L(G[U])² is the induced subgraph L(G)²[E(G[U])].
  Take a component C′ of L(G)²[C] with χ ≥ 21 and let U be the set of endpoints of C′. Then
  **H = G[U] is also a counterexample, and H is connected, with every vertex on a core edge.**
- **(R3) Degree conditions on core edges uv** (Δ = 4). conf(uv) ≤ 4(d(u)+d(v)−2), so
  d(u)+d(v) ≥ 7. In H this gives **δ ≥ 3** (so `geng -c -d3 -D4` suffices).
  - If d(u) = 3: conf(uv) ≤ 20 − 4t, where t is the number of common neighbours of u and v.
    Equality is forced: d(v) = 4, every other vertex of S has degree 4, there is no triangle,
    and there is no edge between N(u)−v and N(v)−u (so no C₄ through uv). In particular, **the
    degree-3 vertices of H form an independent set.**
  - If d(u) = d(v) = 4: conf = 24 − 4t − def − x ≥ 20, where def = Σ_{x∈S}(4 − d(x)) and x is
    the number of edges among the outer neighbours (N(u)∪N(v))∖{u,v}. So **each core edge is in
    at most one triangle**. If it is in a triangle, all of S has degree 4 and the outer
    neighbours span no edges. Otherwise there are at most 4 extra edges (triangles at u or v plus
    C₄s through uv, plus the degree deficit). For comparison, C₅[2] has x = 5, which gives
    conf = 19, so its core is empty.
- **(R4) Brooks.** Some component of L(G)²[C] has a vertex of degree ≥ 21, or is K₂₁ (a strong
  clique of 21 edges).
- **Literature** (from the team research notes; not re-verified):
  - Huang–Santana–Yu (EJC 25(3) P3.31, arXiv 1806.07012) prove sq ≤ 21 for Δ = 4. The proof
    takes a minimum counterexample and partitions V = L ∪ M ∪ R.
  - Lv–Li–Yu show sq ≤ 20 if two degree-3 vertices are within distance 4. This is stronger
    than our independence condition.
  - Bensmail–Bonamy–Hocquard: Δ = 4 and mad < 51/13 ⇒ sq ≤ 20.
  - Cranston (2006): sq ≤ 22.

**Computation** (`swarm/erdos149-prove/core_lib.py` and `coresat.py`, which read graph6 from
stdin and report the 20-core plus a CaDiCaL 20-colourability check of the core; the conflict
function was cross-checked against the definition on 200 random graphs):

| graphs | count | nonempty 20-core | core 20-colourable |
|---|---|---|---|
| connected, 3 ≤ d ≤ 4, n = 10 | 4,414 | 0 | – |
| connected, 3 ≤ d ≤ 4, n = 11 | 35,452 | 0 | – |
| connected, 3 ≤ d ≤ 4, n = 12 | 327,041 | 4 (all 4-regular, core = all 24 edges) | 4/4 |
| connected, 3 ≤ d ≤ 4, n = 13 | 3,325,439 | 19 (all 4-regular) | 19/19 |
| 4-regular connected, n = 13 | 10,778 | 19 | 19/19 |
| 4-regular connected, n = 14 | 88,168 | 170 | 170/170 |

Consequences:
- With (R2) and (R3), **every graph with Δ ≤ 4 on ≤ 13 vertices has sq ≤ 20**, so a counterexample has n ≥ 14. Graphs with
  Δ ≤ 3 have conf ≤ 12, hence an empty core.
- **The 20-core filter discards about 99.8% of 4-regular graphs** without any SAT call. When
  the core is nonempty it was the whole edge set in every case seen.
- For n ≥ 14, only 4-regular graphs or graphs with a few independent degree-3 vertices
  can have a nonempty core. Suggested search pipeline: `geng -c -d3 -D4 n`, then discard graphs
  whose degree-3 vertices are not independent, then compute the 20-core, then SAT only on
  nonempty cores.
