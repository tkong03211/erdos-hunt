# p1f66-search: REPORT

**Status: PARTIAL.** No perfect 1-factorization of K₆₆ was found. The Lean verification pipeline
is finished and tested at this size: a perfect starter in Z₆₅, if one turns up, becomes a
kernel-checked proof of the formal-conjectures statement at n = 33 with one command (about 2 min of
build time). I also proved that the cheap symmetry reductions (multiplier invariance) cannot work
for Z₆₅, nor for the other open cyclic orders 69, 75 and 77.

## Deliverables (all under the worktree)

| file | purpose |
|---|---|
| `swarm/p1f66-search/starter_search.c` | Backtracking search for perfect starters in Z_n (optionally M-invariant for a multiplier group M). It keeps the path structure of all G_i = F₀ ∪ F_i incrementally and prunes as soon as a premature cycle closes. MRV branching over elements and difference classes; `LOOK=1` turns on exact feasibility lookahead. |
| `swarm/p1f66-search/ls_search.c` | Ejection-chain local search (did not work: it cannot even complete Z₂₇). |
| `swarm/p1f66-search/check_p1f.py` | Independent checker that mirrors `IsOneFactorization` / `IsPerfectOneFactorization` exactly, run on an explicit edge-colour table of Fin m. |
| `swarm/p1f66-search/starter_to_table.py` | Converts a starter to an explicit colour table (vertex x ∈ Z_n ↦ x, ∞ ↦ n, colour of F_i = i). |
| `swarm/p1f66-search/gen_lean.py` | Converts a starter to a Lean instance file. |
| `ErdosHunt/P1FStarter.lean` | Generic theorem `P1FStarter.isPerfect`: six Boolean checks on starter tables imply `IsPerfectOneFactorization (starterColoring n hn ps)`. Uses translation invariance (only k = 1..n−1 against colour 0 are walked) and an alternating-walk coverage check. |
| `ErdosHunt/P1FK36.lean` | Test instance: K₃₆ from a Z₃₅ starter my search found. Builds in 54 s. |
| `ErdosHunt/P1FK68.lean` | Scale test: K₆₈ (patterned starter in Z₆₇). Builds in 101 s, which is larger than K₆₆. |
| `bounds.log` | Every search that was tried, with its effort and result. |

All checks use `decide +kernel` and none use `native_decide`. `#print axioms` gives only
`[propext, Classical.choice, Quot.sound]`. `lake build`, `scripts/check_clean.sh` and
`scripts/check_axioms.py` all pass. I changed `lakefile.toml` globs to
`["ErdosHunt", "ErdosHunt.+"]`, the same fix the erdos149 branch made, so that the root module
gets built and `scripts/axioms.lean` can import it.

**If a Z₆₅ perfect starter `SOL x,y ...` is found:**
`python gen_lean.py 65 "SOL ..." K66 perfect_one_factorization_K66 > ErdosHunt/P1FK66.lean`.
This produces `perfect_one_factorization_K66 : ∃ c : Sym2 (Fin (2*33)) → Fin (2*33-1), …`
together with a literal-size alias `perfect_one_factorization_K66'`. Also run `starter_to_table.py`
and `check_p1f.py` to cross-check independently.

## Theorem: no multiplier-invariant perfect starters for composite n

**Claim.** Let n be odd. Let S be a starter in Z_n whose 1-factorization is perfect. Let m ≠ 1 be a
unit with mS = S. Then gcd(m−1, n) = 1.

**Proof.** Suppose some i ≠ 0 satisfies mi = i. The map x ↦ mx, with ∞ fixed, sends F₀ to F₀ and
F_i to F_{mi} = F_i. So it is an automorphism of the Hamiltonian cycle G_i = F₀ ∪ F_i. It fixes ∞
and 0, and these are adjacent in G_i because {0, ∞} ∈ F₀. The only automorphism of a cycle that
fixes two adjacent vertices is the identity. But x ↦ mx moves 1, a contradiction. ∎

**Consequence for n = 65.** Write Z₆₅* ≅ Z₅* × Z₁₃*. Every non-identity element of M must be ≢ 1
modulo both 5 and 13, so M embeds in both Z₄ and Z₁₂ and |M| divides 4. A cyclic M of order 4 then
has m² ≡ −1 modulo both primes, so −1 ∈ M. If −1 ∈ M, every starter pair must be {x, −x}, which is
the patterned starter, and that is not perfect for composite n. So Z₆₅ has no non-trivially
multiplier-invariant perfect starter. This also explains the K₆₄ preprint's observation for Z₆₃.
The same argument leaves only {±1} for Z₆₉, Z₇₅ and Z₇₇. It also rules out multiplier-invariant
even starters in Z₆₄, because every odd m fixes 32. I confirmed the theorem by exhaustive search
over all multiplier subgroups of Z₃₅, Z₃₉, Z₄₅ and the order-4/6/12 subgroups of Z₆₅: 0 solutions
everywhere. For primes (Z₂₉, Z₃₁, Z₃₇) the same code finds invariant perfect starters instantly.

## Why this is hard (feasibility)

- Plain backtracking needs about 3× more nodes for each +2 in n. Nodes to the first solution were
  2.7e5 for Z₂₇, 7e6 for Z₃₃ and 2.1e7 for Z₃₅ (36 s). Extrapolated, Z₆₅ needs ≳1e14 nodes, which
  is roughly 5e8 s on one core.
- For comparison: Pike's K₅₆ used Wolfe's method of merging two Z₂₇ starters into an even starter
  of Z₅₄, and took about 1.06 million CPU-hours. Wolfe's method needs 2n ≡ 0 (mod 4), and 66 ≡ 2, so
  it is not available here.
- Two unrestricted "lottery" runs on Z₆₅ went for the rest of the timebox (about 80–90 min, 1 core
  each). One was plain backtracking with seed 7 and restarts every 1e9 nodes. The other used exact
  lookahead with seed 11 and restarts every 2e7 nodes. Result: see the last section.

## Suggestions for whoever continues

1. Even starters in groups of order 64 (K₆₆ = G ∪ {∞₁, ∞₂}): there are 267 groups, and
   non-cyclic ones such as Z₂ × Z₃₂ or Z₈ × Z₈ give different search spaces. Automorphisms of G
   other than multipliers might survive the fixed-point obstruction above, but only if they have no
   fixed non-identity element where the corresponding G_i must be Hamiltonian. That is a strong
   restriction, since every automorphism of a 2-group fixes some involution.
2. Kobayashi-style constructions with 2 or 3 point orbits under a group of order 32 or 33.
3. A cluster-scale run (≥1e4 core-hours) of `starter_search.c` on Z₆₅. The C code finds Z₃₅
   solutions in seconds and can be run with any seed in parallel.

## Lottery results (filled at the end)
Both Z₆₅ lottery runs were stopped by hand with no solution. The machine was shared, so they got
only about 24 and 18 CPU-minutes, at roughly 6e5 and 5e4 nodes/s.
- Seed 7, plain backtracking, restart every 1e9 nodes: about 8e8 nodes, 0 perfect starters.
- Seed 11, exact lookahead, restart every 2e7 nodes: about 5e7 nodes, 0 perfect starters.
These counts are a negligible fraction of the ≳1e14 nodes the extrapolation calls for.
