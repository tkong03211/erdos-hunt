# STATUS.md: run of 2026-12-30/31

**Result: no candidate was resolved.** No counterexample was found and no full proof was obtained. Phase 3 (independent verification, merge, WRITEUP, draft PR and comment) did not run, because there was nothing to verify.

Each target got a search agent and a prove agent on separate branches. Every branch builds in CI with no sorry/admit/axiom. All Lean theorems use only `propext`, `Classical.choice` and `Quot.sound`, and **no `native_decide`**. The branch results below are partial and have **not** been independently verified or merged into `main`.

| Target | Branches | Outcome |
|---|---|---|
| WOWII 389a (main + ceil) | `wow389a-search`, `wow389a-prove` | partial; looks true |
| Perfect 1-factorization of K₆₆ | `p1f66-search`, `p1f66-prove` | partial; search out of laptop reach |
| Erdős #149 (strong chromatic index, Δ = 4) | `erdos149-search`, `erdos149-prove` | partial; no counterexample |

Each branch has `swarm/<branch>/REPORT.md` with the full details and `bounds.log` where relevant.

---

## 1. WOWII Conjecture 389a: γ₂(G) ≤ |M|(q + |A₂|) − 1

### Exhaustive results (search agent)
- No violation of main or ceil for **any connected graph with n ≤ 11**. At n = 11 that is 1,006,700,565 graphs.
  - The same run found 613 graphs violating the floor variant at n = 11, consistent with the known floor refutation (PR #10203).
  - Two γ₂ solvers agree on all 261,080 connected 9-vertex graphs.
- For n = 12, 13, 14 and 17, ceil was proved by combining two steps:
  - a γ₂ upper bound that depends only on the degree sequence,
  - an exact lazy-cut SAT run on the one degree pattern that survives at n = 14 (UNSAT in 12 s).
- So **ceil holds for n ≤ 14 and for n = 17, and main holds for n ∈ {4, 8, 12}.**
- The first open main case is n = 16, with 2 degree patterns left. n = 15 is incomplete: about 1,680 degree sequences remain.

### Heuristic results
Simulated annealing on n = 12–24, over both free graphs and fixed degree sequences, always stopped **2–4 short** of a violation.

### Prove agent
Proved on paper:
- |M| ≥ 2 always.
- The bound holds whenever |E| ≤ n.
- Cases q ≤ 2 and q ≥ 19 are closed, and q = 3 is closed unless |M| = 2.

So a counterexample needs 4 ≤ q ≤ 18, |A₂| ≤ 4, and a degree sequence that is close to uniform.

### Lean
`ErdosHunt/WOW389aProof.lean` on `wow389a-prove` proves both main and ceil for connected graphs with |E| ≤ n, which covers trees and unicyclic graphs.

### Assessment
The conjecture is probably true. A full proof needs a structural γ₂ bound, for example γ₂ ≤ n/2 when δ ≥ 3, to handle the q = 4 patterns.

## 2. Perfect 1-factorization of K₆₆ (Kotzig)

### Literature (prove agent)
K₆₆ is **genuinely open**: no known family (p+1, 2p), sporadic list or product construction covers it. The 24 Dec 2026 claim for K₆₄ is plausible but **unverified**, because its starter table could not be retrieved.

### New negative lemma (search agent)
No starter over Z₆₅ that is invariant under a non-identity multiplier can give a perfect 1-factorization. The same holds for Z₆₉, Z₇₅ and Z₇₇, and for even starters in Z₆₄.
- Reason: such a multiplier would be a symmetry of a required Hamiltonian cycle that fixes two adjacent vertices.
- This explains the empty multiplier search for Z₆₃ reported in the K₆₄ preprint. Exhaustive runs confirm it.

### Search
- Backtracking finds perfect starters for every odd order from 11 to 35.
- Cost roughly triples for each +2 in order, so Z₆₅ extrapolates to more than 10¹⁴ nodes.
- Two Z₆₅ runs (about 8·10⁸ and 5·10⁷ nodes) found nothing. Pike's merging method for K₅₆ needs 4 | (2n−2), so it does not apply to K₆₆.

### Lean
Two kernel-checkable certificate checkers are ready. Both use `decide +kernel` and **no `native_decide`**:
- `ErdosHunt/P1FCheck.lean` (`p1f66-prove`): the cyclic version checks K₆₈ in about 5 s.
- `ErdosHunt/P1FStarter.lean` (`p1f66-search`).

If a Z₆₅ perfect starter is ever found, `swarm/p1f66-prove/p1f_emit.py starter 65 "…" K66` writes the full proof.

## 3. Erdős #149, Δ = 4 (sq ≤ 20?)

### Formalization audit (prove agent)
The FC statement is faithful: there is no `sInf ∅` trap, and the small cases are correct. For odd Δ the FC bound (5/4)Δ² is slightly weaker than the original Erdős–Nešetřil bound.

### Exhaustive results (search agent)
The checker mirrors the Lean conflict relation and was validated against known values and an independent SAT check on 2,533 graphs.
- **Every graph with Δ ≤ 4 on ≤ 14 vertices has sq ≤ 20.** This uses the reduction to connected graphs with δ ≥ 3, about 40M graphs, and the n = 13 count matches the prove agent's.
- **Every connected 4-regular graph on ≤ 17 vertices has sq ≤ 20.** At n = 17 that is 86,221,634 graphs.
- Exact maxima of sq over 4-regular graphs for n = 5..16: 10, 12, 14, 16, 18, 20, 17, 15, 16, 17, 17, 17.
  - Only C₅[2] (sq 20) and C₉(1,3) (sq 18) reach 18 or more.
- 1,907 Cayley graphs of order ≤ 64, and local search on n ≤ 40, never beat C₅[2].
- I found no prior published exhaustive search of this kind, so these ranges are new computational evidence. They are not Lean-verified.

### Lean
`ErdosHunt/Erdos149Small.lean` on `erdos149-prove` contains:
- `erdos_149_maxDegree_le_two` (sharp by C₅).
- The conjecture whenever |E| ≤ 5Δ²/4.
- Subgraph monotonicity.
- A degeneracy bound.
- `exists_core_of_counterexample`: any counterexample has a nonempty ⌊5Δ²/4⌋-core in its conflict graph.

---

## Infrastructure notes
- Fixed during the run: the root `ErdosHunt` module is now built, and `check_axioms.py` now fails on Lean errors or empty output. Both fixes are on `main`.
- Branches are pushed to `origin` and not merged. Consider merging the partial Lean results after an independent review pass.

## Next 3 candidates (recommended)

1. **MathOverflow 514705**: the weighted Frankl strengthening, which explicitly asks for a counterexample.
   - A witness (F, m, rational x) is checkable by `decide`.
   - For m = 1 the condition is linear in x, so an LP-driven search over all union-closed families on ≤ 6–7 points is cheap and has not been done; prior work is only random sampling.
   - Lean: `FormalConjectures/Mathoverflow/514705.lean`, `mathoverflow_514705`.
2. **WOWII 133, C₄-free branch** (plus 40 and 180, which have no claims).
   - Cheap checks on cages and generalized polygons (Heawood, Tutte–Coxeter, Hoffman–Singleton) were never run.
   - The WOWII 389a C evaluator and the γ-solver toolchain can be reused directly.
3. **Erdős #273**: a covering system with moduli p−1, p ≥ 5.
   - The witness is very easy to check in Lean.
   - Prior exact search stopped at lcm < 8·10⁶; the next step is SAT/ILP at structured lcms around 10⁷–10⁹, using the "two disjoint coverings with 2q+1 prime" reformulation.

Lower-priority continuations of the current targets:
- Finish WOWII 389a at n = 15/16 exactly. This would extend the verified range, not settle the conjecture.
- Verify the K₆₄ claim once its starter table is obtainable.
- Erdős #149 at n = 18 for 4-regular graphs: about 50 CPU-hours, or a better generator.
