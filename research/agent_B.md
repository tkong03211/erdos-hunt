# Researcher B: non-Erdős candidates from formal-conjectures

Date: 2026-12-30. Local clone: `.lake/packages/formal_conjectures`, commit `384a0d0e` (2026-12-30 10:37 UTC).
Scratch scripts: `/private/tmp/claude-501/s/540347955768/scratchpad/researchB/` (`wow.py`, `check.py`, `uc.py`, `uc2.py`, `p_n.py`, `hc389.py`).

## Summary

These directories have been mined very heavily by AI and Lean groups in 2026:

- **WrittenOnTheWallII.** 183 statements are solved and 23 open. Almost every open one has an open PR claiming a proof or a refutation, often linked to a Palomar registry entry (palomar-registry.org).
- **Kourovka.** The 21st edition (arXiv 1401.0300v52, Dec 2026) marks problems solved by AI with `*`, and unconfirmed AI solutions with `#`. Examples: 14.74 was answered "no" (Kinyon–Urban preprint), 14.26, 17.34, 19.106 and 11.63 were marked solved, and two papers solved batches of problems (arXiv 2607.17477 and 2608.29219). The formal-conjectures files lag behind the notebook. **14.74 is still marked `research open` in the repo but is solved in the notebook.**
- **OEIS and Green.** Most open entries are asymptotic, "infinitely many", or have already been checked to huge bounds.

I found **no candidate with high fame where one small explicit object plausibly settles the question**. The ranked list below is the best available. The honest top picks are obscure WOWII conjectures that are still clean (no claim found). Their siblings were refuted by graphs with 11 to 37 vertices, so a heuristic search (not exhaustive enumeration) is the realistic method.

I could not do these checks directly:

- Load the live WOWII register page, the Kourovka v52 PDF, or palomar-registry.org. curl/fetch was denied, so I relied on WebSearch snippets and on the repo's own notes.
- Locate the "OpenAI Oct 2026 batch" or the full Epoch solved list.
- Use Tao's wiki or arXiv 2605.22763 / 2601.22401. These are Erdős-focused and none of my candidates is an Erdős problem, so I treat that audit item as "not applicable / not found".

---

## Ranked candidates

### 1. WOWII Conjecture 180 (Ls + b ≥ 1 + α + max dist_even)
- **Statement.** For a connected graph G with n ≥ 2: L_s(G) + b(G) ≥ 1 + α(G) + max_v dist_even(v). Here L_s is the max number of leaves in a spanning tree, b is the order of the largest induced bipartite subgraph, and dist_even(v) is the number of vertices at even distance from v (v itself included).
- **Sources.** `FormalConjectures/WrittenOnTheWallII/GraphConjecture180.lean`. Original: DeLaViña, *Written on the Wall II* (https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).
- **Fame.** Low to moderate. WOWII/Graffiti.pc is a well-known conjecture list with many published resolutions. This item is not individually famous. Its siblings 177, 182 and 183 (same left-hand side L_s + b) all have open "solved" PRs.
- **Audit.**
  1. `research open` in the repo. The file has no register note. I could not load the live register.
  2. Tao wiki: not applicable (not Erdős).
  3. AI batches: none found.
  4. arXiv: nothing found by search.
  5. No PR or issue (searched "GraphConjecture180" and "conjecture 180"). The siblings 177/182/183 have PRs 10717/10718/10719 marking them solved, which suggests a proof method for this family may exist.
  6. Literature: Waller proved L_s + b ≥ 2α + 1 (cited in the 177 file). No result on 180 found.
- **Tractability.**
  - No counterexample among all 995 connected graphs on ≤ 7 vertices (exhaustive, networkx atlas).
  - No counterexample in about 12,000 random graphs on 8–12 vertices (gnp plus trees with a few extra edges).
  - No counterexample in a further ~15 CPU-minutes × 4 processes on 12–15 vertices; the graph count was not logged.
  - For bipartite G, dist_even(v) is the size of v's colour class and b = n, so the claim looks safe there. Any counterexample must be non-bipartite.
  - Because the siblings were proved, this one is plausibly true. Low prior on a counterexample.
- **Lean** (`WrittenOnTheWallII.GraphConjecture180.conjecture180`):
  ```lean
  theorem conjecture180 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
      let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
      1 + (G.indepNum : ℝ) + maxDistEven ≤ Ls G + b G
  ```

### 2. WOWII Conjecture 389a, main statement (4 ∣ n) and `variants.ceil`
- **Statement.** For connected G with n > 2: γ₂(G) ≤ |M|·(q + |A₂|) − 1. Here γ₂ is the 2-domination number, |M| is the largest multiplicity in the degree sequence, q = d_{n/4} is the first-quartile degree, and A₂ is the set of vertices of degree ≤ 2.
- **Sources.** `FormalConjectures/WrittenOnTheWallII/GraphConjecture389a.lean`, theorems `conjecture389a` and `conjecture389a.variants.ceil`. Original: the WOWII register.
- **Fame.** Low (WOWII list).
- **Why it is ranked high.** The **floor variant was refuted by an 11-vertex graph**: PR #10203 (open), issue #10188, Palomar PALOMAR-2026-12-15-000020, graph6 `J??FFfwt{__`, degree sequence [1,1,3,3,4,4,5,5,6,6,8], γ₂ = 6 > 5. That graph has n = 11, so the main statement (which needs 4 ∣ n) does not apply to it. Under the ceil variant the bound is 9, so the ceil variant survives it. Issue #10188 reports a search through 10 vertices. The neighbouring 2-domination conjectures 392e, 395a and 401a were also refuted (395a by a 33-vertex graph, PR #10613). Prior that 389a main or ceil is false: moderate to high.
- **Audit.**
  1. Main and ceil are still `research open`.
  2. Not applicable.
  3. None found.
  4. None found.
  5. Only the floor-variant PR exists; nothing on main or ceil.
  6. No literature.
- **Tractability.**
  - No counterexample at ≤ 7 vertices (exhaustive) or in random 8–12-vertex graphs.
  - My hill-climb on 12–16 vertices was badly designed (its cheap-reject scoring got stuck) and should be treated as **no evidence**.
  - Suggested next step: a proper local search on n = 12, 16, 20 (main) and n ≡ 1, 2, 3 mod 4 (ceil). Optimise γ₂ − RHS with an ILP/SAT solver for γ₂, starting from the 11-vertex witness plus pendant vertices.
  - A Lean refutation is feasible, following the pattern already used for the floor witness in Gausz/wowii-389a-floor.
- **Lean:**
  ```lean
  theorem conjecture389a (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
      (hn : 2 < Fintype.card α) (h4 : 4 ∣ Fintype.card α) :
      let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
      (G.kDominationNumber 2 : ℤ) ≤
        degreeSequenceMultiplicity G * (sortedDegree G (Fintype.card α / 4) + A2.card) - 1
  theorem conjecture389a.variants.ceil ... :
      (G.kDominationNumber 2 : ℤ) ≤ degreeSequenceMultiplicity G *
        (sortedDegree G ((Fintype.card α + 3) / 4) + A2.card) - 1
  ```

### 3. WOWII Conjecture 40 (f(G) ≥ ⌈(p(G) + b(G) + 1)/2⌉)
- **Statement.** For nontrivial connected G, the largest induced forest has order at least ⌈(path-cover number + b(G) + 1)/2⌉.
- **Sources.** `FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean`. Original: WOWII register (PDF p. 23).
- **Fame.** Low to moderate. It is an early WOWII entry (DeLaViña comment dated 2004).
- **Audit.**
  1. Open.
  2. Not applicable.
  3. None found.
  4. None found. Ch26 (Y. Chen, Palomar 2026-12-04-000016) proves only special cases: traceable, Hamiltonian, trees, and ≤ n edges (merged PR 9233).
  5. No claim on the main statement.
  6. No literature resolution found.
- **Tractability.** No counterexample at ≤ 7 vertices (exhaustive) or in random graphs on 8–15 vertices. Any counterexample needs a large path-cover number (very non-traceable) and also large b. Dense graphs with many leaves look like the natural place to search.
- **Lean** (`WrittenOnTheWallII.GraphConjecture40.conjecture40`):
  ```lean
  theorem conjecture40 (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α) :
      ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize
  ```

### 4. WOWII Conjecture 133, C₄-free branch (path(G) ≥ rad(G) + l(G))
- **Statement.** For connected G: path(G) ≥ rad(G) + l(G)^{cC₄(G)}. Here l(G) is the average independence number of the vertex neighbourhoods, and cC₄ = 1 if G is C₄-free (else 0). The C₄-containing branch is already proved (Ch26), so only C₄-free graphs matter.
- **Sources.** `FormalConjectures/WrittenOnTheWallII/GraphConjecture133.lean`.
- **Fame.** Low.
- **Audit.**
  1. The main theorem is open.
  2. Not applicable.
  3. None found.
  4. None found.
  5. PR #9055 (open) and merged PR #9230 prove only the C₄ branch plus Petersen tightness. No claim on the full statement.
  6. None found.
- **Tractability.** No counterexample at ≤ 7 vertices (exhaustive) or in random graphs on 8–15 vertices. The search space is C₄-free graphs: girth ≥ 5 graphs, or graphs with triangles but no 4-cycles. Candidates are those with small induced-path number relative to radius plus local independence, such as Moore-like graphs and generalized polygons. Petersen is tight for a related bound, so check cages (Heawood, Tutte–Coxeter, Hoffman–Singleton): l = degree there, path is moderate, rad is small. Cheap to test; I did not do it.
- **Lean:**
  ```lean
  theorem conjecture133 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
      let rad := G.radius.toNat
      let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
      let cC4 : ℕ := if hasC4 then 0 else 1
      (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ)
  ```

### 5. Mathoverflow 514705 (elementary-symmetric strengthening of Frankl)
- **Statement.** For union-closed F ⊆ 2^[n], 0 ≤ m < n and weights x ≥ 0, some k satisfies Σ_{A∌k} e_m(A) ≤ Σ_{A∋k} e_m(A∖{k}). The question asks for a counterexample. The case m = 0 is Frankl's conjecture.
- **Sources.** `FormalConjectures/Mathoverflow/514705.lean`; https://mathoverflow.net/questions/514705.
- **Fame.** Low as a question, but tied to the famous union-closed conjecture.
- **Audit.**
  1. Open.
  2. Not applicable.
  3. None found.
  4. None found.
  5. Only the formalization PR #12264 exists; no claims.
  6. Not checked beyond MO.
- **Tractability.** The best "single explicit object" shape on this list: a family F, a value m and rational weights x, checkable by `decide`/`norm_num`. But no counterexample turned up in 20,000 random union-closed families on ≤ 6 points × 5 random rational weight vectors each. Note that x concentrated on one point is trivially fine (take k at that point), so a counterexample needs spread-out weights. Worth a smarter LP-based search: for fixed F and m, the condition is polynomial in x, and with m = 1 it is linear.
- **Lean** (`Mathoverflow514705.mathoverflow_514705`): `theorem mathoverflow_514705 : ¬ StrongConjecture`, where `StrongConjecture` is defined in the same file (∀ n m F x, … ∃ k, Σ_{A∌k} Σ_{B∈A.powersetCard m} ∏ x ≤ Σ_{A∋k} Σ_{B∈(A.erase k).powersetCard m} ∏ x).

### 6. Mathoverflow 512317 (exponential averaging for separating union-closed families)
- **Statement.** Does there exist a separating union-closed family F with Σ_{x∈U} 2^{f_x} < |U|·2^{|F|/2}?
- **Sources.** `FormalConjectures/Mathoverflow/512317.lean`; https://mathoverflow.net/questions/512317; Bruhn–Schaudt survey (arXiv 1309.3297), §6.3.
- **Fame.** Low to moderate.
- **Audit.**
  1. Open.
  2. Not applicable.
  3. None found.
  4. None found.
  5. Only the formalization PR #12300 exists.
  6. Not checked further.
- **Tractability.** This is an ∃ statement with a finite witness that `decide` can check. Quick check: the plain averaged version does fail for separating families (I found avg f/|F| = 0.417 on a 6-point, 14-set family). But the exponential ratio never dropped below 1.0 in 100,000 random families on ≤ 8 points, and equality holds for every power set 2^[k]. That suggests the answer is "no", which would need a proof, not a witness. Low prior on a witness.
- **Lean:** `theorem mathoverflow_512317 : ∃ F : Finset (Finset ℕ), UnionClosed.IsUnionClosed F ∧ IsSeparating F ∧ (∑ x ∈ groundSet F, (2:ℝ)^frequency F x) < ((groundSet F).card : ℝ) * (2:ℝ)^((F.card:ℝ)/2)`

### 7. WOWII Conjecture 199 (tree(G) − 2 ≤ κ(G) ⇒ Hamiltonian path)
- **Sources.** `FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean`.
- **Audit.** Open. PR #8949 (open) proves only the case κ ≤ 1; no full claim found. Fame low.
- **Tractability.** No counterexample at ≤ 7 vertices (exhaustive) or in random 8–15-vertex graphs. The hypothesis forces high connectivity relative to the largest induced tree, which is close to Chvátal–Erdős territory and likely true.
- **Lean:** `theorem conjecture199 (G : SimpleGraph α) (h : G.Connected) (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) : ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian`

### 8. Famous Kourovka problems that are finite-flavoured but low tractability
These are high fame, but they are unlikely to fall to one counterexample, and no GAP was available locally.

- **Kourovka 15.29** (Mann: is there a nontrivial p-group G ≅ Aut(G) other than D₈?).
  - File: `Kourovka/15_29.lean`, theorem `kourovka_15_29` (∃ statement).
  - Old and well-known; Cutolo (JGT 2006) settles only special cases.
  - No PR or issue claims. Not checked against the v52 PDF directly.
  - A witness would need a Lean computation of Aut(G), which is hard.
- **Kourovka 16.4** (Arad–Herzog: can a product of two nontrivial classes in a non-abelian simple group be a class?).
  - File: `Kourovka/16_4.lean`.
  - Famous. Widely believed "no". Known for alternating groups, sporadic groups and several Lie families. A 2025 arXiv paper still calls it open.
- **Kourovka 17.125** (Shumyatsky: conjugate a, b with π(⟨a,b⟩) = π(G)).
  - File: `Kourovka/17_125.lean`.
  - Open per search, with partial results by Maslova–Revin. No claims found.
  - A counterexample would have to be non-soluble.

---

## Dropped candidates (one line each)

- **WOWII 111, 137, 177, 182, 183, 384b, 392e, 395a, 399c, 402, 418b, 434d, 434e, 189, 84:** each has an open formal-conjectures PR or a register submission claiming a proof or counterexample (e.g. #10490, #10675, #10717–10720, #10928, #10613, #10437, #10214/#10549, #10340/#10517, #10540, #10581, #11044, #8494).
- **WOWII 392f:** the δ ≥ 2 case was solved (#10255). The δ = 1 case is open but heavily searched; dropped as a near-duplicate of the refuted 392e/395a.
- **Kourovka 14.74 (Pyber):** answered "no" in Kourovka v52 (Kinyon–Urban, AI solution confirmed by Ponomarëv). The repo still says open.
- **Kourovka 21.2, 21.25, 21.26, 21.28:** open issues claim computer-assisted resolutions (#12626, #12646, #12723, #12647).
- **Kourovka 21.89 (p(n) ∣ n! for n > 39):** OEIS A046668 says checked beyond 2,000,000. My own check to 6,000 reproduced the 21 known terms. The heuristic probability of a further term is negligible.
- **Kourovka 14.44:** the minimal soluble counterexample has order ≥ 2000 and Fitting height ≥ 3 (Reid 2008). Not small.
- **Kourovka 20.37 (Hooshmand factorization):** a minimal counterexample is simple with no prime-index subgroup. Refuting it means proving that *no* subsets exist, which is infeasible in Lean.
- **Kourovka 20.49, 20.51, 19.12, 16.14:** no finite refutation path visible (∀ statements over all groups, or an infinite family of witnesses needed).
- **Mathoverflow 480370:** open PR #12896 proves UC ⇒ strong conjecture, so a counterexample would refute Frankl's conjecture (verified for small families). Hopeless as a target.
- **Mathoverflow 518350:** a special case of the Aharoni–Berger rainbow matching conjecture; strongly believed true.
- **Mathoverflow 433862:** checked to 3·10^10.
- **Mathoverflow 519774:** the finishing probabilities are defined by sSup; a Lean verification would be heavy.
- **Green's problems:** almost all asymptotic or density statements. Green 22 has a solution PR (#6632). Others (14, 39, 44, 70) have solution PRs.
- **OEIS:**
  - Classics: A007377 (86), A001599 (Ore), A000041 perfect powers, A003022 (Golomb 29). Already searched to enormous bounds.
  - Sun/Ordowski-style "a(n) > 0" items: low fame and heavily mined; one file already notes a counterexample to a sibling (A069004).
  - A004290 (Radcliffe): a refutation would need minimality of a(n), so it is hard in Lean.
