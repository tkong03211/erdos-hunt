# Researcher A: erdosproblems.com candidates (compiled 2026-12-30/31)

## Method and data sources (all fetched today)

- **Status data:** `teorth/erdosproblems` repo, `data/problems.yaml`, last commit 2026-12-29 (1221 problems). This file also has a status field (`open / falsifiable / verifiable / decidable / ... (Lean)`). "Falsifiable" means a finite counterexample would settle the problem; "verifiable" means a finite example would. I used these tags as the first filter. Anything marked "(Lean)" has a linked formal proof, so I excluded it.
- **Tao's AI-contributions wiki:** I cloned `teorth/erdosproblems.wiki`. The page says "no longer updated, latest data Jun 30, 2026". I extracted every problem number it mentions (405 numbers) and treated any hit as a FAIL, even if it was only an incorrect attempt.
- **Other AI-resolution lists:**
  - **OpenAI batch:** I could not find a "~700 proofs" batch. What I found is the **Oct 6, 2026 OpenAI GitHub release of 372 proof claims**. Bloom identified 23 Erdős problems in it: 3, 90, 120, 138, 148, 172, 181, 184, 293, 304, 371, 416, 431, 508, 551, 604, 802, 821, 952, 968, 970, 1083, 1150 (source: officechai.com, 9 Oct 2026).
  - **DeepMind arXiv 2605.22763** (9/353 Erdős problems solved): numbers extracted by regex from the HTML are 12, 26, 57, 125, 138, 152, 741, 846, 1196.
  - **Gemini arXiv 2601.22401:** 3, 75, 124, 205, 281, 333, 364, 367, 397, 591, 652, 654, 659, 705, 707, 935, 992, 1040, 1051, 1089, 1105.
  - **Epoch FrontierMath Erdős** (epoch.ai/benchmarks/frontiermath-erdos, 68 problems): solved entries include 1, 3, 20, 66, 74, 97, 101, 104, 126, 138, 172, 181, 184, 371, 431, 508, 548, 571, 595, 713, 773, 821, 952, 970, 1057, 1083.
  - None of my kept candidates appear in any of these lists.
- **Per-problem pages:** I read every erdosproblems.com page (statement, notes, "Recent developments" box), the `/forum/thread/N` comments, and `/forum/thread/N/proof-claims`.
- **Literature and code checks:** arXiv API searches (sorted by date), WebSearch, and `gh search issues/prs` on google-deepmind/formal-conjectures.
- **Not done:** I did not search the Lean Zulip directly (no searchable access). My only proxy was WebSearch, which turned up nothing for these candidates.
- **Lean statements:** all quotes are from the local clone `.lake/packages/formal_conjectures` (commit 384a0d0, 2026-12-30).

**Overall caveat.** Every candidate with a finite-search flavour on erdosproblems.com has already been attacked computationally in 2025–2026, often by people using Claude or GPT. The forum is full of "searched to X, nothing found" posts. None of the problems below is a low-hanging witness search. The ranking reflects where a *new* computational idea has the best chance relative to the problem's fame.

---

## Ranked candidates

### 1. Erdős #149: Erdős–Nešetřil strong chromatic index conjecture (falsifiable)

**Statement.** sq(G) is the least k such that E(G) splits into k induced matchings. Is sq(G) ≤ (5/4)Δ² for every graph with maximum degree Δ?
- Link: https://www.erdosproblems.com/149
- **Fame:** one of the best-known conjectures in edge colouring (Erdős–Nešetřil 1985), with a long line of papers: Molloy–Reed, Bruhn–Joos, Bonamy–Perrett–Postle, Hurley–de Joannis de Verclos–Kang 1.772Δ². No prize.
- **Finite target:** Δ=4. Huang–Santana–Yu (EJC 2018, arXiv 1806.07012) proved sq ≤ 21; the conjecture says 20. So **one graph with Δ ≤ 4 and sq = 21 disproves the conjecture.**
  - Lv–Li–Yu (gyu.people.wm.edu/DA-6319-R2.pdf) show sq ≤ 20 whenever two degree-3 vertices are within distance 4. A minimal counterexample is therefore 4-regular or close to it.
  - Bensmail–Bonamy–Hocquard: sq ≤ 20 if mad < 51/13.

**Audit**
1. Status: erdosproblems "falsifiable" (problems.yaml, updated 2026-10-26). formal-conjectures `@[category research open, AMS 5, question]`. PASS.
2. Tao wiki: not listed. PASS.
3. Not in the OpenAI Oct-2026 list, DeepMind 2605.22763, Gemini 2601.22401, or Epoch's solved list. PASS.
4. arXiv: recent strong-edge-colouring papers do not claim it (e.g. Dec 2026 "Δ ≤ 6 and mad < 26/5 ⇒ sq ≤ 45" is a special case). WebSearch found no Δ=4 resolution. PASS.
5. Forum: 4 comments, 0 proof claims. They cover literature pointers (Dębski–Śleszyńska-Nowak, Mahdian, Cames van Batenburg). No computation was reported. formal-conjectures PRs #6664/#6665 only add the statement. PASS.
6. Literature: the Δ=4 case is explicitly open in the 2018 HSY paper and later papers. PASS.

**Tractability**
- Enumerate connected 4-regular graphs (and Δ=4 graphs with min degree ≥ 3, given the Lv–Li–Yu reduction) with `geng -d3 -D4` or `genreg`. Counts of 4-regular graphs: 1544 (n=12), 88,168 (n=14), about 8.1M (n=16), about 1.1B (n=18).
- For each graph, test 20-colourability of L(G)² with SAT. There are 2n edges, so 40 edges at n=20. This is very fast, and adding symmetry breaking with a 10-clique seeded from C₅-blowup-like structure helps.
- Every Δ=4 graph up to about 16–17 vertices is feasible on a laptop or cluster. I found **no published exhaustive search**, so even a negative result is new.
- Honest prior: a counterexample is unlikely (the C₅ blow-up is believed extremal). If it exists, though, it is a single small certificate that is easy to check in Lean: provide G, prove maxDegree ≤ 4 and that no 20-colouring exists. The second part is a finite but large `decide`, so a SAT certificate route is needed.
- Δ=5 needs sq ≥ 32 against the best known construction of 29, which is much less plausible.

**Lean** (`FormalConjectures/ErdosProblems/149.lean`, `Erdos149.erdos_149`):
```lean
@[category research open, AMS 5, question]
theorem erdos_149 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.strongChromaticIndex : ℝ) ≤ 5 / 4 * (G.maxDegree : ℝ) ^ 2 := by
  sorry
```

---

### 2. Erdős #273: a covering system whose moduli are all p−1 with p ≥ 5 prime (verifiable)

**Statement.** Is there a covering system with distinct moduli, all of the form p−1 for primes p ≥ 5? Selfridge found one from divisors of 360 when p = 3 (modulus 2) is allowed.
- Link: https://www.erdosproblems.com/273
- **Fame:** Erdős–Graham 1980 book [ErGr80, p.24]. It belongs to the covering-systems family (#2, #7). Moderate fame, no prize.

**Audit**
1. Status: "open" on the site. formal-conjectures `research open` (the variant `three` is solved). PASS.
2. Tao wiki: not listed. PASS.
3. Not on any of the AI lists. PASS.
4. arXiv: nothing claims it. Related papers (2407.15280 on odd coverings, 2506.11359, 2504.09579) treat other questions. PASS.
5. **Forum:** 4 comments plus 1 proof claim, all *partial*:
   - Zeraoulia (Jul 2026, GPT-5.6; zenodo 10.5281/zenodo.21613011) proves lcm ≥ 393120.
   - veljjanoski (Sep 2026, used Claude; github.com/veljjanoski/erdos273) did an exact search: no covering with lcm < 8·10⁶. Greedy/local search with the full pool leaves 10–14% uncovered at lcm up to 1.66·10⁶.
   - A user's note: any covering must use a modulus with p > 877, and Σ1/(p−1) ≥ 1 + exp(−3.4·10²¹).
   - formal-conjectures PR #2431 "explicit p-1 covering system in 273" was CLOSED. Its siblings concern only `variants.three`.
   - Verdict: PASS (no claimed resolution), but the problem is heavily mined.
6. Literature: open since 1980. PASS.

**Tractability**
- A witness is a finite list (aᵢ, mᵢ). Checking it is Lean-friendly: periodicity mod lcm, then `native_decide`/`decide` over the residues, or a CRT argument.
- Useful structure: every modulus is even, so a solution is the same as **two disjoint coverings using moduli q with 2q+1 prime** (one of them without q = 2).
- Known exact searches stop at lcm 8·10⁶. The next step is SAT/ILP at structured lcms around 10⁷–10⁹, built on many Sophie-Germain-type q, rather than DFS.
- Honest prior: unclear. The poor greedy coverage (≈86–90%) hints that the answer might be "no". A "no" would need a theoretical proof (a BBMST-style distortion sieve), not a search.

**Lean** (`FormalConjectures/ErdosProblems/273.lean`, `Erdos273.erdos_273`):
```lean
@[category research open, question, AMS 5 11]
theorem erdos_273 : ∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 5 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} := by
  sorry
```

---

### 3. Erdős #203: two-dimensional Sierpiński numbers (verifiable)

**Statement.** Is there m with gcd(m,6)=1 such that 2^k·3^l·m + 1 is composite for every k, l ≥ 0?
- Link: https://www.erdosproblems.com/203
- **Fame:** Erdős–Graham [ErGr80, p.27], a natural 2-D analogue of Sierpiński's 78557. Moderate fame.

**Audit**
1. Status: open on the site. formal-conjectures `research open`. PASS.
2. Tao wiki: not listed. PASS.
3. Not on any AI list. PASS.
4. arXiv: nothing. PASS.
5. **Forum:** 15 comments, 0 proof claims.
   - veljjanoski (Sep 2026, used Claude; github.com/veljjanoski/erdos203): with the complete prime pools for |⟨2,3⟩ mod p| ≤ 5000, Σ1/e_p = 2.15, so density is not the obstruction. But local search plateaus at 72–76% coverage on tori up to 55440. Structured "strip" families are ruled out for N = 720720 and d < 720.
   - Another poster proved |H_p| = lcm(ord_p 2, ord_p 3) and excluded coverings with lcm(|H_p|) < 5040 among primes ≤ 5·10⁷.
   - formal-conjectures PR #2850 concerns only `variants.known_result`.
   - Verdict: PASS, but heavily mined.
6. Literature: open. PASS.

**Tractability**
- A witness is m together with a finite prime set P and a lattice-coset covering of Z² (plus possibly algebraic factorisations for some cosets).
- Lean check: periodicity in (k, l) modulo lcm of orders, then finitely many congruences. Feasible.
- Search: 2-D exact-cover/SAT over prime cosets. This needs primes of large e_p, which earlier searches did not reach.
- Prior: unclear. Lower than #273 because 2-D coverings lack the nested-modulus chains that make 1-D Sierpiński coverings work.

**Lean** (`FormalConjectures/ErdosProblems/203.lean`, `Erdos203.erdos_203`):
```lean
@[category research open, question, AMS 5]
theorem erdos_203 : ∃ m, m.Coprime 6 ∧ ∀ k l, ¬ (2^k * 3^l * m + 1).Prime := by
  sorry
```

---

### 4. Erdős #128 ($250): Erdős–Rousseau sparse-halves triangle problem (falsifiable)

**Statement.** G has n vertices, and every induced subgraph on ≥ ⌊n/2⌋ vertices has more than n²/50 edges. Must G contain a triangle?
- Link: https://www.erdosproblems.com/128
- **Fame:** $250 Erdős prize. Studied by EFRS94, Krivelevich, Keevash–Sudakov, Norin–Yepremyan, and Razborov 2022 (27/1024).

**Audit**
1. Status: "falsifiable" on the site. formal-conjectures `research open`. Solved variants (1/39) are linked to Palomar. PASS.
2. Tao wiki: not listed. PASS.
3. Not on any AI list. PASS.
4. arXiv: no resolution found. PASS.
5. **Forum:** 6 comments plus 1 proof claim, which is *partial* (Sarid, GPT-5.6/Claude: constant 0.0262). Cormundus+Claude (Jul 2026) did simulated annealing over triangle-free graphs n ≤ 26, weighted blow-ups of all triangle-free graphs on ≤ 7 vertices, and all triangle-free SRGs. Nothing beat 1/50. formal-conjectures issue #4604 ("disprove literal statement") was closed; it was a formalisation fix, not a mathematical disproof. PASS.
6. Literature: open. PASS.

**Tractability**
- A counterexample would be a triangle-free graph.
- Exhaustive search over triangle-free graphs is feasible to about n = 17–18 (`geng -t`). Each graph needs a min-over-half-subsets edge count, done with ILP/branch-and-bound.
- Weighted blow-ups of all triangle-free graphs up to 10–11 vertices, as a continuous optimisation, would extend the forum work.
- Prior: low. Known evidence says 1/50 is attained only by C₅/Petersen blow-ups.

**Lean** (`128.lean`, `Erdos128.erdos_128`):
```lean
@[category research open, question, AMS 5]
theorem erdos_128 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  sorry
```

---

### 5. Erdős #307: Barbeau's prime reciprocal product (verifiable)

**Statement.** Are there finite sets of primes P, Q with (Σ_{p∈P} 1/p)(Σ_{q∈Q} 1/q) = 1?
- Link: https://www.erdosproblems.com/307
- **Fame:** Barbeau 1976, listed in ErGr80. Moderate fame.

**Audit**
1. Status: "verifiable" on the site. formal-conjectures `research open`. PASS.
2. Tao wiki: not listed. PASS.
3. Not on any AI list. PASS.
4. arXiv: nothing. PASS.
5. **Forum:** 6 comments (one wrong AI proof, refuted), plus a MathOverflow pointer. In formal-conjectures, machine-checked barriers show |P∪Q| ≥ 60 (`erdos_307.barrier_sixty`, PR #4403). Open PR #7676 adds a 61-prime barrier. The coprime variants were solved. PASS.
6. Literature: open. PASS.

**Tractability**
- Equivalent system: Σ_{p∈P} ∏P/p = ∏Q and Σ_{q∈Q} ∏Q/q = ∏P. So P determines Q up to factoring the numerator, and the numerator must be squarefree and coprime to ∏P.
- A search would pick P as many small primes, then factor N_P (huge integers) and test the reverse identity.
- Prior: very low. It needs ≥ 60–61 primes and a double coincidence. Searchable only with a clever structural idea. A witness is trivially checkable in Lean (rational arithmetic, `decide`/`norm_num`).

**Lean** (`307.lean`, `Erdos307.erdos_307`):
```lean
@[category research open, question, AMS 11]
theorem erdos_307 : ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
  sorry
```

---

### 6. Erdős #743: Gyárfás tree packing conjecture (falsifiable)

**Statement.** Do any trees T₂, …, T_n with |T_k| = k always pack edge-disjointly into K_n?
- Link: https://www.erdosproblems.com/743
- **Fame:** very high, a classic of extremal and packing theory (Gyárfás 1976). Partial results include Bollobás, Joos–Kim–Kühn–Osthus, Allen et al., Janzer–Montgomery.

**Audit**
1. Status: "falsifiable" on the site. formal-conjectures `research open`. PASS.
2. Tao wiki: not listed. PASS.
3. Not on any AI list. PASS.
4. **arXiv:** Chalise–Clark–Gnang "A Proof of the Tree Packing Conjecture" (2410.13840) was **withdrawn** (v3, 1 Sep 2026: error in Lemma 3.10). No valid claim exists. PASS, with a note.
5. Forum: 6 comments, 0 proof claims. A user reports an **exhaustive check at n = 12** (single implementation, about 220 core-hours, cross-checked only to n = 9). Published work goes to n = 11 [GuMa90] and n ≤ 9 (Fishburn). PASS.
6. Literature: open. PASS.

**Tractability**
- n = 13 means about 1301 choices of T₁₃ times the product of tree counts, with memoised residual-graph search. That is roughly 10–50× the n = 12 effort and feasible on a cluster.
- Only partial progress unless a counterexample appears. Prior for a counterexample: very low.
- A counterexample at n = 13 would be a finite tree family plus a proof that no packing exists. That needs a large certified search, and is hard to put in Lean.

**Lean** (`743.lean`, `Erdos743.erdos_743`):
```lean
@[category research open, question, AMS 5]
theorem erdos_743 :
    ∀ n : ℕ, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
      (∀ k ∈ Set.Icc 2 n, (T k).IsTree) → IsPacking n (Set.Icc 2 n) T := by
  sorry
```

---

### 7. Erdős #23: making triangle-free graphs bipartite with n² deletions on 5n vertices (falsifiable)

**Statement.** Can every triangle-free graph on 5n vertices be made bipartite by deleting at most n² edges?
- Link: https://www.erdosproblems.com/23
- **Fame:** a well-known Erdős conjecture (Er71 onward). Balogh–Clemen–Lidický proved 1.064n² and the two density tails.

**Audit**
1. Status: "falsifiable" on the site. formal-conjectures `research open`; `variants.n5` (25 vertices) is marked solved via BCL and McKay's catalogue. PASS.
2. Tao wiki: not listed. PASS.
3. Not on any AI list. PASS.
4. **arXiv 2606.28041** ("The Spectrum of Triangle-free Graphs") claimed a computer proof for 1 ≤ n ≤ 40 in v1, but it has been **withdrawn** (invalid flag-algebra certificate). Status for n ≥ 6 is open. PASS, with a note.
5. Forum: 3 comments, no claims. PASS.
6. Literature: open. PASS.

**Tractability**
- n = 6 means 30-vertex triangle-free graphs. Exhaustive enumeration is impossible, so the work is local search over the medium-density band (0.2486–0.3197) plus a max-cut ILP.
- Prior for a counterexample: low.

**Lean** (`23.lean`, `erdos_23`):
```lean
@[category research open, question, AMS 5]
theorem erdos_23 :
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        ∃ (H : SimpleGraph V),
          H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n^2 := by
  sorry
```

---

### 8. Erdős #778 (conditional keep): Erdős's clique-building game, parts (i) and (ii)

**Statement.** Alice and Bob alternately colour edges of K_n; Alice wins if her largest clique is strictly larger. Does Bob win for all n ≥ 3? Part (ii) is the biased (1:2) version for n > 3.
- Link: https://www.erdosproblems.com/778
- **Fame:** Guy 1983 Monthly; Malekshahian–Spiro (JGT 2026); Cambie–Provoost (arXiv 2505.03497).

**Audit**
- Items 1–4 and 6 PASS: `research open` for parts.i/ii/iii; not on the wiki or any AI list; no arXiv resolution.
- **Item 5 is FLAGGED.** The forum lists 1 proof claim (Didin–Pimenov, Aug 2026, ChatGPT; a weighting argument). It appears to be large-n only and has 6 unresolved comments. I could not read those comments. Under a strict rule, drop this candidate.

**Tractability**
- Cambie–Provoost computed Clique(n) for n ≤ 8 (independent check n ≤ 7): Bob wins.
- n = 9 has 36 edges, roughly 10¹¹ states up to isomorphism. That is hard but possibly feasible with their canonical-labelling engine.
- One Alice win at any n disproves part (i), and the Lean `FirstWins` recursion is decidable in principle. But Cambie–Provoost also show "Alice wins at n ≥ 8 ⇒ Bob wins at n+3", and the evidence all favours Bob.
- Lean: `erdos_778.parts.i : ∀ n ≥ 3, ¬ AliceWinsClique n` and `erdos_778.parts.ii : ∀ n > 3, ¬ AliceWinsBiasedClique 2 n` in `778.lean`.

---

## Considered and dropped (one line each)

- #7 odd covering ($25/$2000 Selfridge): famous, verifiable, ideal shape, **but on Tao's wiki** (Aristotle incorrect proof, May 2026). Revive if the team relaxes rule 2 for "incorrect-attempt-only" entries.
- #647 ($44, max(m+τ(m)) ≤ n+2 for n > 24): verifiable, **on Tao's wiki** (incorrect proofs, Jan 2026).
- #137, #364, #366, #936 (powerful numbers): "Recent developments" box cites claimed proofs via the claimed ABC resolution.
- #835 (Johnson graph χ(J(2k,k)) = k+1): on the wiki; claimed proof for k ≠ p−1.
- #848: solved for large N (Sawhney); on the wiki.
- #672: on the wiki (partial).
- #551, #556, #580, #19, #475, #506 ("decidable"): #551/#556 have claimed proofs in the RD box. #19 and #580 leave a huge finite range. #475 is proved for large p with no explicit threshold. #506 is a "determine for all n ≤ 393" problem that the forum is already working through (m(5..8) done).
- #850 (Erdős–Woods triple): expected answer is no; witness search is hopeless (OEIS A343101).
- #1056: witnesses for k ≤ 14 known (OEIS A060427), but the question is for all k, so not finite.
- #1142: no n > 105 up to 2^128 (forum).
- #470 ($10, odd weird numbers): none below 10²¹ (Fang 2022); expected none.
- #583 (Gallai path decomposition): exhaustively checked to n = 11 on the forum; counterexample unlikely.
- #64 ($1000? Erdős–Gyárfás 2^k cycles): 5 proof claims on the forum; small cubic graphs extensively searched.
- #617, #993, #699, #1020, #1160, #114: claimed proofs in the RD box or forum.
- #151: verified n ≤ 46 (RD box).
- #723 (projective plane order 12): computationally out of reach.
- #242, #287, #375, #458, #779, #677: number-theoretic, verified over huge ranges, expected true. #287 has no counterexample with n_k < 10^3451.
- #545: the comments note it fails for small m; intended statement unclear.
- #634 ($25): "find all n" (is 19 possible?); a geometric tiling search, not a single decisive witness.
- #1113, #276: a witness needs a non-covering compositeness proof, not a finite computation.
- #3, #20, #508, #184, etc.: on the OpenAI, Epoch, or DeepMind lists.
- #982, #1082 (convex polygon / no-three-collinear distinct distances): continuous algebraic search; #1082 part ii already solved, part i heavily discussed (22 posts).
- #628 (Erdős–Lovász Tihany): small counterexamples would need large K_k-free k-chromatic graphs; search infeasible.

## Sources consulted (main)

- https://www.erdosproblems.com/{149,273,203,128,307,743,23,778,...} and /forum/thread/N, /forum/thread/N/proof-claims
- github.com/teorth/erdosproblems (data/problems.yaml) and its wiki "AI-contributions-to-Erdős-problems" (frozen Jun 30 2026)
- https://officechai.com/ai/openai-has-also-included-proofs-for-23-erdos-problems-in-its-latest-math-proof-drop/ (OpenAI Oct 6 2026 release)
- https://arxiv.org/abs/2605.22763, https://arxiv.org/abs/2601.22401, https://epoch.ai/benchmarks/frontiermath-erdos
- https://arxiv.org/abs/1806.07012 (HSY Δ=4 ≤ 21), https://gyu.people.wm.edu/DA-6319-R2.pdf, https://arxiv.org/abs/2410.13840 (withdrawn tree packing), https://arxiv.org/abs/2606.28041 (withdrawn #23), https://arxiv.org/abs/2505.03497 (Cambie–Provoost), https://arxiv.org/abs/2410.18304 (Malekshahian–Spiro)
- github.com/veljjanoski/erdos273, github.com/veljjanoski/erdos203, github.com/cormundus/erdos-128-census (prior negative searches)
