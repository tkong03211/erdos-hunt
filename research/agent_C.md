# Researcher C: named open problems from outside erdosproblems.com (compiled 2026-12-30)

Sources scanned: the Wikipedia "List of unsolved problems in mathematics" (combinatorics, graph theory, number theory and group theory sections), the open-question threads on MathOverflow, OEIS conjectures, Open Problem Garden (OPG), Brouwer's SRG tables, Radziszowski's Ramsey/Folkman surveys, and the Epoch open-problems pages. Each candidate was cross-checked against the local formal-conjectures (FC) clone at `/Users/tkong0321/erdos-hunt/.lake/packages/formal_conjectures` (last commit 2026-12-30).

## Read this first: the field is crowded in late 2026

Many problems that would have been good targets a year ago have been taken in the last three months, often by AI agents. Examples:

- OpenAI disproved the Kaplansky zero-divisor, idempotent and direct-finiteness conjectures (Sep–Oct 2026).
- A Hadamard matrix of order 668 was claimed in Aug 2026 (Alpöge et al., via a J.D. Cook blog post).
- srg(69,20,7,5) was shown not to exist (Kovaľ, Sep 2026).
- A conference matrix of order 86 was constructed (Verma, arXiv 2610.08893).
- Perfect 1-factorizations (P1Fs) of K92 (arXiv 2610.20408) and K64 (alphaxiv, 24 Dec 2026) were claimed.
- Graham's pebbling conjecture was claimed disproved (two Zenodo records, 13 and 15 Dec 2026).
- The GitHub repo `lefttosolve2/open-math-agents` ("Left to Solve: AI agents claim 1,557 open math problems") holds more than 350k review issues and mass-claims OPG and FC problems.
- The "OEIS Open" benchmark (arXiv 2608.11941) reports that LLMs settled 29–44% of a 100-conjecture sample of OEIS conjectures.

**So any target below may be taken within weeks. Re-check open-math-agents, alphaxiv and Zenodo just before committing compute.** I could not fetch pages directly (curl was denied), so all evidence comes from web-search snippets. "Unverified" means exactly that.

Audit key, used for every candidate:
1. Still open at the canonical source (and in FC).
2. Not on Tao's erdosproblems wiki.
3. Not in an AI-lab batch (OpenAI, DeepMind, Gemini, Epoch).
4. No arXiv resolution in the last 24 months.
5. No forum, GitHub or Zulip claim.
6. Not solved in older literature; strongest known computational bounds recorded.

---

## Ranked candidates (tractability × fame)

### 1. Perfect 1-factorization of K66 (Kotzig's conjecture, smallest open order)
- **Statement.** Does K66 have a 1-factorization in which every two 1-factors together form a Hamiltonian cycle? Kotzig (1963) conjectured this for every K_{2n}.
- **Fame.** Classical. Covered in Wallis' *One-Factorizations*, Ch. 16, and on the Wikipedia "Graph factorization" page. FC has it as `OneFactorization.perfect_one_factorization_conjecture`. Pike's K56 paper (arXiv 1810.08734) was a headline result in 2018.
- **Status chain.** K56 settled (Pike 2018). K92 claimed (Maciosowski, arXiv 2610.20408, Oct 2026). K64 claimed by a cyclic starter over Z63 ∪ {∞} (alphaxiv "2612.cyclic-perfect-one-factorization-k64", 24 Dec 2026, which says a Lean proof exists). That paper lists the remaining open orders ≤ 100 as **66, 70, 76, 78, 88, 96, 100**.
  - FC's docstring still says "smallest open case is K64".
  - **If the K64 claim fails verification, K64 is the target instead.**
- **Audit.**
  1. Open per the K64 preprint and FC. FC has no order-specific theorem.
  2. Not an Erdős problem.
  3. Not in any lab batch I could find. However, both 2026 papers look AI-adjacent.
  4. The two 2026 preprints cover only 64 and 92. arXiv 2607.09459 gives only an asymptotic result.
  5. No claim for K66 found. My search of open-math-agents returned nothing.
  6. Older literature leaves 64/66 open (Pike's CDC2020 talk; arXiv 2510.01949: "smallest open case n = 64").
- **Tractability: medium, best of the list.**
  - Natural search: a starter in Z65 (65 = 5·13, so Z65 is the only group of order 65), with F0 = {starter pairs} ∪ {0,∞} and Fi = F0 + i. Only the 32 unions F0 ∪ Fi need checking for Hamiltonicity.
  - The space can be cut down by requiring invariance under a multiplier subgroup of Z65^*. Note that the K64 paper reports no multiplier-invariant solutions exist for order 63.
  - Pike's K56 search compared about 10.3 billion starter pairs on a cluster, so expect real compute.
  - Fallback orders: 70 (Z69, also cyclic only), 76 (Z75), 78 (Z77).
  - The certificate is trivially checkable, and Lean `decide` or `native_decide` on `Fin 66` is feasible.
- **Lean.** FC's general theorem is `perfect_one_factorization_conjecture (n : ℕ) (hn : 2 ≤ n) : ∃ c : Sym2 (Fin (2 * n)) → Fin (2 * n - 1), IsPerfectOneFactorization c`. Instance n = 33, *DRAFT — needs review*:
  ```lean
  open OneFactorization in
  theorem perfect_one_factorization_K66 :
      ∃ c : Sym2 (Fin 66) → Fin 65, IsPerfectOneFactorization c := by
    sorry  -- witness: explicit starter table, then `decide`/`native_decide`
  ```

### 2. Exoo's conjecture: does G127 arrow (3,3)^e? (the "most wanted Folkman graph")
- **Statement.** G127 is the Cayley graph on Z127 where x ~ y iff x − y is a nonzero cubic residue. It is 42-regular and K4-free. Does every red/blue colouring of its edges contain a monochromatic triangle?
  - "Yes" would give F_e(3,3;4) ≤ 127.
  - Exoo also suggested that a 94-vertex subgraph works.
- **Fame.** Radziszowski–Xu, "On the most wanted Folkman graph" (Geombinatorics 2007). Also Conjecture 4.4 in the Xu–Radziszowski open-questions survey (cs.rit.edu/~spr/PUBL/sur14.pdf), and listed in Heule's "Easier variants of notorious math problems" (NAW 2021).
- **Audit.**
  1. Still open: the 2018 and 2020 Radziszowski slides list it as open, and the RIT CSCI-761 course page (2026) still asks for it to be settled.
  2. Not an Erdős problem.
  3. Not in any lab batch found.
  4. No arXiv resolution. arXiv 2605.16542 ("Small Folkman graphs arrowing K2 or K3", 2026) does not settle it as far as I can see.
  5. Two GitHub repos claim smaller *upper bounds* on F_e(3,3;4) without settling G127: `sukritdhir/edge-folkman-bound` (≤ 483) and `Wangzhonghan311/folkman-b255` (≤ 255). If ≤ 255 holds, the "≤ 127" payoff shrinks but the question still stands.
  6. Bounds: 21 ≤ F_e(3,3;4) (arXiv 1609.03468 proves "> 19"; the RIT pages quote 20 or 21). The published upper bound is 786 (Lange–Radziszowski–Xu 2012, MAX-CUT/SDP, arXiv 1207.3750). "Exoo, us, and many others tried ... all to no avail."
- **Tractability: low to medium, but a cheap Lean check in one direction.**
  - My triage: 2667 edge variables and 9779 triangles, giving 19558 clauses. Plain CaDiCaL with only one unit clause did not finish in more than 5 CPU-minutes, which was expected.
  - What a serious attempt needs: symmetry breaking under Aut ⊇ Z127 ⋊ C42 (order 5334), cube-and-conquer, and an LRAT proof if the answer is UNSAT (the expected outcome).
  - A colouring with no monochromatic triangle would be a disproof verifiable by `decide`, but heuristic searches have failed for 20 years.
  - Proving UNSAT in Lean needs an LRAT checker. Lean core's `bv_decide` infrastructure has one, but proof size is the real risk.
- **Lean (DRAFT — needs review).** Not in FC.
  ```lean
  def G127 : SimpleGraph (ZMod 127) :=
    SimpleGraph.fromRel fun x y => ∃ z : ZMod 127, z ^ 3 = x - y
  -- fromRel adds x ≠ y; symmetric since (-z)^3 = -(z^3).
  theorem exoo_G127_arrows :
      ∀ c : Sym2 (ZMod 127) → Bool, ∃ a b d : ZMod 127,
        G127.Adj a b ∧ G127.Adj b d ∧ G127.Adj a d ∧
        c s(a, b) = c s(b, d) ∧ c s(b, d) = c s(a, d) := by
    sorry
  ```

### 3. Ádám's conjecture for tournaments
- **Statement.** Every tournament with a directed cycle has an arc whose reversal strictly decreases the number of directed cycles.
  - The conjecture is false for multidigraphs (Thomassen 1987).
  - It is also false for oriented graphs (Thomassen, JCTB 161, 2023).
  - The tournament case is open.
- **Fame.** Moderate. Ádám 1963. Listed in OPG, Beineke–Reid's survey and Bang-Jensen–Gutin. FC has `AdamConjecture.adam_conjecture.variants.tournament` in `Other/AdamConjecture.lean`.
- **Audit.**
  1. Open in OPG and FC.
  2. Not an Erdős problem.
  3. Not in any lab batch.
  4. No arXiv resolution found.
  5. Partial agent activity: open-math-agents issue #352222 says "Reid's conjecture, 3-arc-connected (not 4) tournaments" was "proved in Lean and merged (PR #257394)" around 2026-12-12. This is unverified. If true, a counterexample must be a more highly arc-connected tournament.
  6. I found no published exhaustive computation.
- **My triage** (C code in `/private/tmp/claude-501/s/540347955768/scratchpad/researchC/adam*.c`):
  - All labeled tournaments with n ≤ 7: no counterexample.
  - 200k random tournaments at n = 9 and 5k at n = 11: none.
  - All circulant tournaments with n ≤ 13: none. The best reversal removes about 4% of the cycles.
  - Hill-climbing at n = 8–10 to maximise min over arcs of (Δcycles / cycles): the best value reached is about −0.09, never close to 0.
  - **Conclusion: the conjecture looks true for small orders, so a counterexample is unlikely.** Exhaustive n = 8–10 is easy with nauty's `gentourng` (not installed). Beyond about 11 it gets expensive.
- **Lean.** Already in FC (quoted):
  ```lean
  theorem adam_conjecture.variants.tournament :
      ∀ {V : Type} [Fintype V] (G : Digraph V),
        G.IsTournament → 0 < numDirectedCycles G →
          ∃ u v, G.Adj u v ∧ numDirectedCycles (reverseArc G u v) < numDirectedCycles G
  ```
  A counterexample on `Fin n` would disprove it. Lean would have to count cycles via `numDirectedCycles` (an `ncard` of permutations), which needs a computable bridge.

### 4. Costas array of order 32 (and 33)
- **Statement.** Does an n × n Costas array exist for n = 32? Orders 32 and 33 are the smallest with no known example.
- **Fame.** Wikipedia "Costas array"; Drakakis, "Open problems in Costas arrays" (arXiv 1102.5727, Problem 1); OEIS A008404. Already in FC as `Arxiv.«1102.5727».costas_array_32` (file `Arxiv/1102.5727/CostasArray32.lean`), so it may overlap with the researcher covering FC.
- **Audit.**
  1. Open per FC and a 2026 survey.
  2. Not an Erdős problem.
  3. Not in any lab batch.
  4. No arXiv resolution. arXiv 2602.03407 (2026) has no general construction.
  5. No claims found.
  6. Exhaustive enumeration is done only up to order 29. Dumitru–Budala (cs.unibuc.ro/~bdumitru/costas-2026.pdf) project about 8 single-GPU-years for order 30.
- **Tractability: low.** Exhaustive search at 32 is far out of reach. Known constructions (Welch, Lempel–Golomb) miss 32 and 33. Local search for Costas arrays is known to fail beyond about 25–27, and counts may thin out with n. Only a new algebraic or partial-construction idea would work.
- **Lean.** FC's `costas_array_32 : ∃ f : Equiv.Perm (Fin 32), IsCostas f`, with `IsCostas` decidable, so a witness checks by `decide`.

### 5. Conway's $1000 problem: is 16 a winning opening in Sylver coinage?
- **Fame.** High. One of Conway's "Five $1,000 Problems" (OEIS, 2017), and in *Winning Ways* Ch. 18. FC has `SylverCoinage.isWinningOpening_sixteen` (Wikipedia/SylverCoinage.lean) and a related question asking whether any 3-smooth opening wins.
- **Audit.**
  1. Open in FC.
  2. Not an Erdős problem.
  3. Not in any lab batch.
  4. None found.
  5. The Stanford UQ page has AI answers that fail validation. Sicherman's site lists "6-16 Tables (2026), by Thomas Blok", contents unknown. **Check this before starting.**
  6. Hutchings' theorem and Sicherman's endgame work (Integers 2002) leave 16 open. Blok has a paper on positions with g = 2.
- **Tractability: low.** After the opening 16 the game tree is unbounded until gcd = 1, and numerical-semigroup positions explode. Decades of computation (Sicherman) have not settled it. A Lean proof would also need a verified game-tree certificate.
- **Lean.** FC's `isWinningOpening_sixteen : IsWinningOpening 16`. Note that FC frames it as "16 wins"; the answer might be the negation.

### 6. Graham's pebbling bound for the Lemke square: is π(L□L) ≤ 64?
- **Statement.** Is π(L□L) ≤ π(L)² = 64, where L is the 8-vertex Lemke graph? A counterexample is one configuration of 64 pebbles on the 64 vertices that cannot reach some root.
- **Fame.** L□L has long been the standard suspected counterexample to Graham's conjecture (Hurlbert's surveys). **However**, the general conjecture was claimed disproved in Dec 2026 with K2□H constructions:
  - Zenodo 25153601 (Appozai), plus the Lean bridge `TWildberger/graham-pebbling-conjecture`;
  - a second construction by Qiyuan Gu.

  Both are unverified, and neither involves L□L. If they hold, the L□L question loses most of its significance. FC's `PebblingNumberConjecture.pebbling_number_conjecture` is still marked open.
- **Audit.**
  1. Open per FC (the L□L question is not separate there).
  2. Not an Erdős problem.
  3. Not in any lab batch.
  4. Upper bound 108 → 91 → 85 (Kenter–Skipper–Wilson, arXiv 1905.08683; Flocco–Pulaj–Yerger, arXiv 2312.12618). Pulaj–Wood–Yerger (arXiv 2411.19314) proved the bound for configurations supported on at most 4 vertices.
  5. The Dec 2026 general disproof claims above.
  6. Nothing beyond that.
- **Tractability: low to medium.** A local search over configurations needs a solvability oracle, which is NP-hard but small at 64 vertices. Prior bilevel IP work suggests no small-support counterexample exists.
- **Lean (DRAFT — needs review).** Use FC's `PebblingNumber (lemke □ lemke) h ≤ 64` with an explicit `lemke : SimpleGraph (Fin 8)`. A disproof would need the negation, i.e. an unsolvable 64-pebble configuration, and proving unsolvability in Lean is non-trivial (game search).

### 7. Heesch's problem: a shape with Heesch number 7
- **Fame.** On the Wikipedia unsolved list. The record is 6 (Bašić 2021). **Listed as an Epoch FrontierMath open problem** (epoch.ai/frontiermath/open-problems/heesch-number), which means AI labs are actively targeting it. It is not solved.
- **Audit.**
  1. Open.
  2. Not an Erdős problem.
  3. Listed by Epoch but not solved.
  4. None found.
  5. None found.
  6. Kaplan's SAT-based Heesch computations for polyforms (arXiv 2105.09438, cs.uwaterloo.ca/~csk/heesch) found nothing above 5 among small polyforms.
- **Tractability: low.** Kaplan's pipeline already covers the cheap polyform space. Not in FC.

### 8. Kobon triangle problem, k = 14: is N(14) = 55?
- **Fame.** On the Wikipedia unsolved list. FC has `KobonTriangleProblem` (Wikipedia/KobonTriangleProblem.lean); its answer is a `sorry` function.
- **Status.**
  - 54 triangles were found in 2026, independently by Maiorana and by Parpalak–Utkin (via MathWorld).
  - Tamura's bound gives ≤ 56.
  - The Clément–Bader argument for ≤ 55 has a gap.
  - SAT tools exist (Savchuk, arXiv 2507.07951).
- **Audit.** Open, but the area was very active in 2026 (arXiv 2611.03096).
- **Tractability: low.** Finding 55 needs realizable line arrangements, and proving ≤ 54 needs an exhaustive pseudoline search.

**Possible extra target (status not verified):** the next open order of symmetric conference matrix / conference graph after Verma's 86. My arithmetic guess is order 118, i.e. srg(117,58,28,29), but I could not confirm it in Brouwer's table. It has the same pipeline as Verma's 86. Fame is moderate (FC `ConferenceGraph.conference_graph_exists`).

---

## Dropped

- **Kaplansky zero-divisor, idempotent and unit conjectures.** Zero-divisor and idempotent disproved by OpenAI (Sep–Oct 2026; FC marks them solved). Unit conjecture already disproved in every characteristic (Gardam, Murray).
- **Hadamard 668.** Claimed by Alpöge et al. (Aug 2026), along with all gaps below 2000.
- **srg(65,32,15,16).** Exists (Gritsenko 2021; listed on distanceregular.org).
- **srg(69,20,7,5).** Shown not to exist (Kovaľ, Oct 2026).
- **srg(85,14,3,2).** Shown not to exist (arXiv 2504.02449).
- **Conference matrix of order 86.** Constructed (Verma 2026).
- **P1F of K64 and K92.** Claimed in 2026 (see #1).
- **cr(K13).** Equal to 225 (Aichholzer 2021).
- **Graham's pebbling conjecture, general form.** Claimed disproved in Dec 2026.
- **Brouwer's Laplacian conjecture.** Verified for n ≤ 11 and likely true, so a finite search cannot settle it.
- **Erdős–Gyárfás.** Covered by Researcher A, and heavily computed in 2026 (arXiv 2608.02675, 2609.28594).
- **Conway's 99-graph and the Moore graph of degree 57.** Search space far too large.
- **Already massively computed:** Collatz, Goldbach, sums of three cubes, Lander–Parkin–Selfridge with two fifth powers, perfect cuboid, the 3×3 magic square of squares, R(5,5), ES(7)=33, Barker sequences, 3 MOLS(10).
- **Inverse Galois for M23.** A witness could not realistically be verified in Lean.
- **Reconstruction conjecture.** Checked for n ≤ 13 (McKay).
- **OEIS conjectures generally.** Mined by the OEIS-Open benchmark and FC (427 files).
- **Ryser circulant Hadamard, Alon–Tarsi.** Search sizes are infeasible.

## Overall honest assessment
- **#1 (K66)** is the only candidate where a laptop or small-cluster search has a real chance and the result would be a clean "smallest open case" resolution with an easy Lean certificate. Its main risk is being beaten to it, given two P1F preprints in the last three months.
- **#2 (G127)** has the highest prestige-to-size ratio, but the likely answer is UNSAT, and that is hard to prove.
- **#3–#8** are either unlikely to have counterexamples (Ádám) or computationally heavy.
