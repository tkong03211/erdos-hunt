# P1F of K₆₆: PROVE/CONSTRUCT agent report

Branch `p1f66-prove`. Deliverables:
- `ErdosHunt/P1FCheck.lean`: a checker plus soundness proof.
- `ErdosHunt/P1FTests.lean`: end-to-end tests.
- `swarm/p1f66-prove/p1f_emit.py`: certificate validator and Lean emitter.
- `scripts/axioms.lean`: axiom audit.

## 1. Literature and status

**Known constructions.** These are the only infinite families:
- Kotzig's GK₂ₙ for 2n − 1 = p prime, from the patterned starter {x, −x} in ℤ_p.
- A second, non-isomorphic family for 2n − 1 prime, due to Bryant, Maenhaut and Wanless.
- Anderson's GA₂ₙ (also Nakamura) for n = p prime.

Together these cover 2n ∈ {p + 1, 2p}. Everything else is sporadic:
- 16, 28, 36, 40, 50, 126, 170, 244, 344, 730, 1332, 1370, 1850, 2198, 3126, 6860, 12168, 16808 and 29792. Some come from Dinitz–Stinson starters in finite fields, which give q + 1 for certain prime powers q.
- 52 (Wolfe, 2009) and 56 (Pike, arXiv 1810.08734).

There is **no product or recursive construction** that builds a P1F of K₂ₘₙ from smaller P1Fs. The lack of one is why the conjecture is still open.

**Does anything cover K₆₆?** No.
- 66 is not p + 1, because 65 = 5·13 is not prime and not a prime power.
- 66 is not 2p, because 33 = 3·11.
- 66 is in no sporadic list.

Every source I found lists 66 as open:
- Gill–Wanless, K₁₆ paper, 2019: open set {64, 66, 70, 76, 78, 88, 92, 96, 100}.
- Pike, CDC 2020 talk.
- arXiv 2510.01949 and arXiv 2607.09459 (asymptotic result): both say "smallest open case 64".
- The K₆₄ preprint itself: open set {66, 70, 76, 78, 88, 96, 100}.

The FC file's docstring also says "smallest open case is K₆₄".

**Conclusion: K₆₆ is genuinely open.** If the K₆₄ claim is wrong, K₆₄ is the smallest open case. If it is right, K₆₆ is.

**FC facts.** In `OneFactorization.lean`:
- `prime_add_one` (GK) is fully proven.
- `two_mul_prime` (GA) is `sorry`.
- The general `perfect_one_factorization_conjecture` is `sorry`.

The target statement is `∃ c : Sym2 (Fin 66) → Fin 65, IsPerfectOneFactorization c`. This is n = 33 of the general theorem; note that `2*33 - 1` reduces to 65 by `rfl`.

**2026 claims.**
- **K₉₂: "Two Perfect One-Factorizations of K₉₂", arXiv 2610.20408.** According to the K₆₄ listing, its starters are fixed by order-3 multiplier subgroups, which leaves 15 representative shifts to check. I could only see the reference list.
- **K₆₄: alphaxiv `2612.cyclic-perfect-one-factorization-k64`, author "Yuu", 24 Dec 2026, with a Zenodo record.** It claims a single starter over ℤ₆₃ ∪ {∞}, found by a "3-bridge meet-in-the-middle" search of 635.4·10⁹ checks. It also claims a Lean 4 proof and a Python verifier. A GitHub issue (jaredec/todayinai #288) credits it to "Yuu, GPT-6.3 Astra", so it is AI-assisted.

**Credibility of the K₆₄ claim.** It is plausible:
- A cyclic starter search over ℤ₆₃ is the standard method.
- The numbers are consistent with the scale of Pike's K₅₆ search.

But I could **not verify** it. Fetching the page was blocked in this sandbox, and the search snippets do not reproduce Table 1, which holds the starter. **Once anyone has the 31 pairs, verification takes seconds:** `p1f_emit.py starter 63 "<pairs>" K64` checks it in Python, then emits a Lean file whose kernel check is about 4 s. One detail in the abstract also argues against using multipliers for ℤ₆₅: for order 63 it says "no nontrivial multiplier/automorphism fixes the starter". It is unknown whether the same holds for 65. The search agent should not assume that multiplier-invariant starters exist for ℤ₆₅.

## 2. Lean infrastructure (`ErdosHunt/P1FCheck.lean`, namespace `P1FCheck`)

A certificate is two functions `p col : ℕ → ℕ → ℕ`:
- `p i v` is the partner of v in factor i.
- `col u v` is the colour of edge uv.

Vertices are 0..m−1 and colours are 0..m−2.

**Generic checker.** `checkP1F m p col : Bool` is the conjunction of:
- `2 ≤ m`;
- `localOK`: p i v < m, p i v ≠ v, col v (p i v) = i;
- `symmOK`: col u v = col v u;
- `edgeOK`: for u ≠ v, col u v < m−1 and p (col u v) u = v;
- `hamOK`: for every pair i < j, the alternating walk from 0 visits all m vertices within m steps. The visited set is a `Nat` bitmask, compared to 2^m − 1.

Everything is built from `List.range`/`List.all` and GMP-accelerated `Nat` operations, using structural recursion only. The cost is O(m³).

- **Soundness:** `checkP1F_sound : checkP1F (k+2) p col = true → IsPerfectOneFactorization (decode k col)`.
- **Existence form:** `exists_of_checkP1F : checkP1F (k+2) p col = true → ∃ c : Sym2 (Fin (k+2)) → Fin (k+2-1), IsPerfectOneFactorization c`.

**Cyclic checker (starter-induced; recommended).** `checkCyclicP1F N p col` uses m = N + 1 and ∞ = N.
- It adds `cyclicOK`: p ((i+1)%N) (σv) = σ(p i v), where σ: v ↦ v+1 mod N and fixes ∞. This is one O(N²) table check.
- It replaces `hamOK` with N − 1 walks on F₀ ∪ F_d.
- The soundness proof goes through σ^s: F_i ∪ F_j = σ^i(F₀ ∪ F_{j−i}).
- **Soundness:** `checkCyclicP1F_sound`.
- **Existence form:** `exists_of_checkCyclicP1F : checkCyclicP1F (k+1) p col = true → ∃ c : Sym2 (Fin (k+2)) → Fin (k+2-1), …`.

**Certificate encodings.** Nothing about them needs proof; any wrong table simply makes the check return `false`.
- `starterP N S`, `starterCol N S` take a list of pairs `S : List (ℕ×ℕ)`. Simple, but each lookup is O(t).
- `packedP N Q`, `packedCol N B` are the fast path. Two numerals, 8 bits per entry (N < 256):
  - Q stores the partner of x in the starter.
  - B stores, for each difference d, the element a with {a, a+d} ∈ S.
  - `starterQ N S` and `starterB N S` compute them inside Lean. The kernel caches the computed numerals, which I measured: it is as fast as a literal.
- `tableFn m T` is a general row-major packed table, for non-starter certificates. Use `p = tableFn m TP` and `col = tableFn m TC` with `checkP1F`.

**Measured kernel times** (`decide +kernel`, one core, on top of about 30–60 s of Mathlib import):

| instance | checker / encoding | kernel time |
|---|---|---|
| K₈ | cyclic, list | 0.14 s |
| K₃₀ | cyclic, list | 7 s |
| K₄₈ | cyclic, list | 28–37 s (O(N³); ~100 s extrapolated for K₆₆) |
| K₄₈ | cyclic, packed | 2.6 s |
| **K₆₈** | **cyclic, packed** | **4.6–5.7 s**, so **K₆₆ ≈ 5 s** |
| K₄₈ | generic (all 1081 walks), packed | 8.4 s |
| K₃₀ (randomly relabelled GK₃₀) | generic, `tableFn` | 1.4 s |
| K₆₂ (randomly relabelled GK₆₂) | generic, `tableFn` (hex literals) | 11.8 s |
| K₆₈ | generic (all 2211 walks), packed | 19 s, so K₆₆ generic ≈ 15–20 s |

`decide +kernel` adds no axioms. The test theorems depend only on `[propext, Classical.choice, Quot.sound]`, which come from Mathlib's graph library in the soundness proof. **`native_decide` is not needed.**

A strictness helper, `force`, evaluates each walk vertex to a numeral before continuing. It had no measurable effect, because the kernel's whnf cache already shares the subterms. Its only cost is a one-line lemma, so I kept it.

## 3. How a search result is plugged in

```
# Cyclic starter in Z_65 (32 pairs covering Z_65\{0}, differences ±1..±32):
python3 swarm/p1f66-prove/p1f_emit.py starter 65 "a1 b1, a2 b2, ..." K66 > ErdosHunt/P1F66.lean
# Any explicit 1-factorization: JSON 66x66 colour matrix col[u][v] in 0..64:
python3 swarm/p1f66-prove/p1f_emit.py table 66 col.json K66 > ErdosHunt/P1F66.lean
```

The script recomputes all the checks in Python first, and it refuses to emit a certificate that is not perfect. Its output is:

```lean
theorem P1FCheck.K66.check : checkCyclicP1F 65 (packedP 65 Q) (packedCol 65 B) = true := by decide +kernel
theorem P1FCheck.K66.perfect :
    ∃ c : Sym2 (Fin 66) → Fin 65, OneFactorization.IsPerfectOneFactorization c :=
  exists_of_checkCyclicP1F (k := 64) check
```

Then add `import ErdosHunt.P1F66` to `ErdosHunt.lean`, add `#print axioms P1FCheck.K66.perfect` to `scripts/axioms.lean`, and run `lake build` and `scripts/check_clean.sh`. For the FC-shaped statement `∃ c : Sym2 (Fin (2 * 33)) → Fin (2 * 33 - 1), …`, `P1FCheck.K66.perfect` closes it directly by defeq. I tested the same thing at K₆₂ with `2 * 31`.

## 4. Repo changes

- `lakefile.toml`: the globs now include the root `ErdosHunt` module (`["ErdosHunt", "ErdosHunt.+"]`). Without this, `scripts/axioms.lean` (`import ErdosHunt`) had no olean to load.
- Caveat: `scripts/check_axioms.py` reports OK even when the log contains a Lean *error*. It only scans `depends on axioms` lines, so you should also check the log for errors.
- `lake build` passes and `check_clean.sh` reports OK. `check_axioms.py` passes on all 9 audited theorems.
