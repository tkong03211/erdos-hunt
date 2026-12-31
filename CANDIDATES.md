# CANDIDATES.md: Phase 1 shortlist (2026-12-30)

This shortlist combines three independent researcher reports: `research/agent_A.md` (erdosproblems.com), `research/agent_B.md` (formal-conjectures, non-Erdős directories) and `research/agent_C.md` (named conjectures from Wikipedia, MathOverflow and OEIS). Each report has the full audit evidence and links. This file condenses them.

The ranking is **tractability × fame**. Tractability means how likely a laptop or small-cluster computation is to settle the question and produce a Lean-checkable certificate.

## Main finding: late 2026 is crowded

In 2025–2026, AI labs and agent swarms worked through most of the obvious targets that have finite witnesses:

- the OpenAI release of 6 Oct 2026 (372 proof claims, 23 Erdős problems),
- DeepMind arXiv 2605.22763,
- Gemini arXiv 2601.22401,
- Epoch FrontierMath Erdős,
- Tao's wiki (frozen 30 Jun 2026),
- the `lefttosolve2/open-math-agents` mass-claim repository,
- many open formal-conjectures PRs on WOWII and Kourovka problems.

Every candidate below passed the audit, but none is easy.

**Audit gaps, stated plainly:**
- No researcher could search the Lean Zulip directly. Web search was the only proxy.
- Researchers B and C had curl/fetch denied, so some status checks rest on search snippets.
- No "~700 proof" OpenAI batch could be found. The closest match is the 6 Oct 2026 release of 372 claims, and it was checked.

---

## 1. WOWII Conjecture 389a, main statement (4 | n) and `variants.ceil`

- **Statement.** For a connected graph G with n > 2 vertices: γ₂(G) ≤ |M|·(q + |A₂|) − 1.
  - γ₂ is the 2-domination number.
  - |M| is the largest multiplicity in the degree sequence.
  - q = d_{n/4} is the first-quartile entry of the nondecreasing degree sequence.
  - A₂ is the set of vertices of degree ≤ 2.
  - The main statement needs 4 | n. The ceil variant uses index ⌈n/4⌉.
- **Source.** DeLaViña, *Written on the Wall II* (Graffiti.pc), https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
- **Fame.** Low to moderate. It sits on a well-known, published conjecture list, but this item is not famous on its own.
- **Audit.**
  1. `research open` in formal-conjectures (FC). PASS.
  2. Tao's wiki: not applicable (not an Erdős problem).
  3. AI batches: none found. PASS.
  4. arXiv: nothing found. PASS.
  5. Only the **floor** variant is claimed: refuted by an 11-vertex graph (`J??FFfwt{__`), FC PR #10203 and issue #10188. That graph does not trigger the main or ceil statements. PASS for main and ceil.
  6. Literature: none. PASS.
- **Tractability: high.**
  - Sibling 2-domination conjectures 392e, 395a and 401a were refuted, by graphs with 11 to 33 vertices. That suggests the bound is loose in the wrong direction, so the prior that it is false is moderate to high.
  - Method: local search or SAT over n = 12, 16, 20, … (main) and all n (ceil), computing γ₂ by ILP or SAT.
  - The Lean refutation follows an existing pattern (Gausz/wowii-389a-floor).
- **Lean** (`FormalConjectures/WrittenOnTheWallII/GraphConjecture389a.lean`, namespace `WrittenOnTheWallII.GraphConjecture389a`):
  ```lean
  theorem conjecture389a (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
      (hn : 2 < Fintype.card α) (h4 : 4 ∣ Fintype.card α) :
      let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
      (G.kDominationNumber 2 : ℤ) ≤
        degreeSequenceMultiplicity G * (sortedDegree G (Fintype.card α / 4) + A2.card) - 1
  theorem conjecture389a.variants.ceil (G : SimpleGraph α) [DecidableRel G.Adj]
      (h : G.Connected) (hn : 2 < Fintype.card α) :
      let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
      (G.kDominationNumber 2 : ℤ) ≤ degreeSequenceMultiplicity G *
        (sortedDegree G ((Fintype.card α + 3) / 4) + A2.card) - 1
  ```

## 2. Perfect 1-factorization of K₆₆ (Kotzig's conjecture, smallest open order)

- **Statement.** Does K₆₆ have a 1-factorization in which the union of any two 1-factors is a Hamiltonian cycle?
- **Source.** Kotzig 1963; Wallis, *One-Factorizations*, Ch. 16; Wikipedia "Graph factorization".
- **Fame.** Moderate to high. It is a classical conjecture, and Pike's K₅₆ result (arXiv 1810.08734) was a headline result in 2018.
- **Audit.**
  1. Open in FC. There it is the general statement `perfect_one_factorization_conjecture`. FC's docstring still names K₆₄ as the smallest open case.
  2. Not applicable.
  3. Not in any batch. PASS.
  4. arXiv 2610.20408 claims K₉₂. An alphaxiv preprint of 24 Dec 2026 claims K₆₄, but **this claim is unverified**. The K₆₄ preprint lists 66, 70, 76, 78, 88, 96 and 100 as still open. No claim on K₆₆ was found. PASS.
  5. Nothing found for K₆₆ (searched open-math-agents and GitHub). PASS.
  6. Older literature leaves 64 and 66 open. PASS.
- **Tractability: medium.**
  - Search a starter-induced P1F over Z₆₅ ∪ {∞}: check that the 32 unions F₀ ∪ Fᵢ are Hamiltonian, with multiplier-subgroup symmetry reduction.
  - Pike's K₅₆ search needed a cluster, so a laptop success is uncertain.
  - The certificate is an explicit table, and it is easy to check in Lean.
  - **If the K₆₄ claim fails, K₆₄ becomes the target.**
  - Caveat: one order does not settle the conjecture. It would resolve the smallest open case, which is a recognised open question.
- **Lean.** The FC general statement (`FormalConjectures/Wikipedia/OneFactorization.lean`, `perfect_one_factorization_conjecture (n : ℕ) (hn : 2 ≤ n) : ∃ c : Sym2 (Fin (2 * n)) → Fin (2 * n - 1), IsPerfectOneFactorization c`), instantiated at n = 33. *DRAFT, needs review:*
  ```lean
  theorem perfect_one_factorization_K66 :
      ∃ c : Sym2 (Fin 66) → Fin 65, OneFactorization.IsPerfectOneFactorization c
  ```

## 3. Erdős #149: Erdős–Nešetřil strong chromatic index, Δ = 4 case

- **Statement.** Is sq(G) ≤ (5/4)Δ² for every graph? For Δ = 4 the proven bound is 21 (Huang–Santana–Yu 2018), and the conjecture says 20. So **one graph with Δ ≤ 4 and sq = 21 disproves the conjecture.**
- **Source.** https://www.erdosproblems.com/149
- **Fame.** High. It is one of the best-known conjectures in edge colouring (1985), with a long literature.
- **Audit.**
  1. Open, and tagged "falsifiable" (open) in FC. PASS.
  2. Not on Tao's wiki. PASS.
  3. Not in the OpenAI, DeepMind, Gemini or Epoch lists. PASS.
  4. arXiv: no Δ = 4 resolution. PASS.
  5. Forum: 4 comments and 0 proof claims; no computation reported. PASS.
  6. The Δ = 4 case is explicitly open in HSY 2018 and later papers. PASS.
- **Tractability: medium for the search, low for a counterexample.**
  - Lv–Li–Yu show that a minimal counterexample is essentially 4-regular.
  - Plan: enumerate graphs with δ ≥ 3 and Δ ≤ 4 up to about 16–18 vertices, and run a SAT test of whether L(G)² has a 20-colouring.
  - No published exhaustive search exists, so even a negative result is new partial progress.
  - A Lean disproof would need a certified proof that no 20-colouring exists (an LRAT/UNSAT certificate). That is heavy but possible.
- **Lean** (`FormalConjectures/ErdosProblems/149.lean`, `Erdos149.erdos_149`):
  ```lean
  theorem erdos_149 :
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (G.strongChromaticIndex : ℝ) ≤ 5 / 4 * (G.maxDegree : ℝ) ^ 2
  ```

## 4. Erdős #273: a covering system with moduli all p − 1 (p ≥ 5 prime)

- **Statement.** Is there a covering system with distinct moduli, all of the form p − 1 for primes p ≥ 5?
- **Source.** https://www.erdosproblems.com/273 (Erdős–Graham 1980).
- **Fame.** Moderate. It belongs to the covering-systems family.
- **Audit.** All six items PASS (details in A §2).
  - Partial forum work: lcm ≥ 393120; an exact search found no covering with lcm < 8·10⁶ (veljjanoski, used Claude).
  - FC PR #2431 was closed.
- **Tractability: medium-low.**
  - A witness is a finite list and very easy to check in Lean.
  - Search would need new SAT/ILP methods at structured lcms of 10⁷–10⁹.
  - Low greedy coverage hints that the answer is "no", and "no" needs a proof.
- **Lean** (`FormalConjectures/ErdosProblems/273.lean`, `Erdos273.erdos_273`):
  ```lean
  theorem erdos_273 : ∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 5 ≤ p ∧
      c.moduli i = Ideal.span {↑(p - 1)}
  ```

## 5. MathOverflow 514705: weighted (elementary-symmetric) strengthening of Frankl

- **Statement.** For union-closed F ⊆ 2^[n], 0 ≤ m < n and weights x ≥ 0, is there always some k with Σ_{A∌k} e_m(A) ≤ Σ_{A∋k} e_m(A∖{k})? The case m = 0 is Frankl's conjecture. The question explicitly asks for a counterexample.
- **Source.** https://mathoverflow.net/questions/514705
- **Fame.** Low as a question, but tied to the union-closed conjecture.
- **Audit.** Open in FC. The only PR is the formalization, #12264. No claims, no arXiv. PASS.
- **Tractability: medium.**
  - A witness is (F, m, rational x), checkable by `decide`/`norm_num`.
  - With m = 1 the condition is linear in x, so LP search applies.
  - 20k random trials found nothing.
- **Lean** (`FormalConjectures/Mathoverflow/514705.lean`): `theorem mathoverflow_514705 : ¬ StrongConjecture`.

---

### Runners-up (in the reports)

- WOWII 133, C₄-free branch: cage graphs are cheap to test.
- WOWII 180.
- WOWII 40.
- Erdős #203.
- Erdős #128 ($250).
- Exoo's G127 Folkman question: the expected answer is UNSAT.
- Ádám's conjecture for tournaments: looks true for small orders.

### Phase 2 selection

The swarm targets are **#1 (WOWII 389a), #2 (P1F K₆₆) and #3 (Erdős #149)**. Each gets a search agent and a prove agent.
