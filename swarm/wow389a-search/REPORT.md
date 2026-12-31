# WOWII 389a (main `4 ∣ n`, and `variants.ceil`): SEARCH agent report

**Status: PARTIAL (no counterexample found).** Exact exclusion: ceil holds for every connected graph
with n ≤ 14, and main holds for n ∈ {4, 8, 12}. Heuristic search on n = 12..~30 never got closer
than 2 below the bound (best γ₂ − (RHS+1) = −2, at n = 15 and n = 16). Nothing was formalised in
Lean, since there is no counterexample.

## Lean definitions, read from the formal-conjectures sources
- `degreeSequence G` = `(univ.val.map degree).sort (· ≤ ·)`, i.e. **nondecreasing**.
- `sortedDegree G k` = `degreeSequence.getD (k-1) 0`. The list index is 0-based, and k is
  1-based (Nat subtraction). Main uses k = n/4; ceil uses k = (n+3)/4. When 4 ∣ n the two
  coincide, so main is ceil restricted to 4 ∣ n.
- `degreeSequenceMultiplicity` = the maximum, over entries d of the list, of `count d`.
- `IsKDominating G 2 D` means every v ∉ D has at least 2 neighbours in D. `kDominationNumber`
  is the sInf of the sizes of such sets. Consequences: leaves are forced into D, and
  supersets of 2-dominating sets are 2-dominating.
- A2 = #{v : deg v ≤ 2}. Write RHS = M·(q + |A2|) − 1. A counterexample needs γ₂ ≥ T := M(q+a).

## Evaluator validation
- `eval389.c` (C, bitmask DFS) and `check_nx.py` (networkx plus brute force over subsets,
  written independently) agree on `J??FFfwt{__`:
  - n = 11, degrees 1,1,3,3,4,4,5,5,6,6,8, M = 2, a = 2.
  - q_floor = 1, q_ceil = 3, γ₂ = 6.
  - RHS_floor = 5 (violated), RHS_ceil = 9 (holds). This matches PR #10203.
- A second γ₂ solver (`sa389.c`, branch and bound) gives the same value as `eval389` on all
  261,080 connected 9-vertex graphs.

## Exact results
1. **Exhaustive, geng -c plus eval389** (every connected graph):
   - n = 3..10: 0 violations of ceil or main. (n = 10 has 11,716,571 graphs.)
   - n = 11: 1,006,700,565 graphs. 0 ceil violations. 613 floor violations, which is a sanity
     check against the known floor counterexample.
2. **Degree-profile bound** (`profile_bound.py`; the PROVE agent's `filter.py` is the same
   idea):
   - Statement: γ₂ ≤ Σ_v f(d_v, p) for any p, where f(d,p) = p + (1−p)[(1−p)^d + dp(1−p)^{d−1}].
     This comes from a random set plus an alteration step.
   - f is non-increasing in d, and the sorted degrees dominate a "packed" vector. That makes
     the bound valid for every (M, q, a) profile at once.
   - Result: no profile survives for n ∈ {9, 10, 11, 12, 13, 17}. So ceil and main hold there.
3. **Exact CEGAR SAT** for the profiles that do survive (`cegar2.py`):
   - Edge variables, with a totaliser for each vertex degree.
   - Constraints: sorted degrees, multiplicity ≤ M, d_k ≤ q, #deg≤2 ≤ a.
   - Lazy cuts: connectivity, and "D is not 2-dominating" for 2-dominating sets D of size T−1
     found in each candidate graph.
   - Validated: it rediscovers a floor violator at n = 11, and returns UNSAT for T = 7 on its
     degree sequence.
   - n = 14, profile (M=2, q=4, a=0, T=8): **UNSAT**, 354 iterations, 12 s. So **ceil holds
     for n = 14.**
   - n = 15, same profile: the whole-profile run did not finish in 25 min. A single fixed
     sequence (3,3,4,4,…,9,9,10) needed 225 s to prove UNSAT, and about 1,680 sequences
     survive at n = 15. This is out of reach in the timebox.

**Exactly settled:** ceil for n ≤ 14 and n = 17. Main for n = 4, 8, 12. **The first open main
case is n = 16.** Only two profiles survive there: (M=2, q=4, a=0) needing γ₂ ≥ 8, and
(M=2, q=3, a=2) needing γ₂ ≥ 10.

## Heuristic search (no hits)
- **Free annealing on graphs** (`sa389.c`; edge toggle, endpoint move, double swap; exact γ₂;
  objective γ₂ − RHS_ceil − 1):
  - n = 12..20, 20 seeds × 10⁶ iterations each.
  - Best gap −3 at n = 12, 13, 14, 17, 18, 19, 20; −2 at n = 15 and 16.
- **Degree-preserving annealing on surviving sequences** (`seq_sa_batch.py` driving
  `sa389 -s`):
  - For every (M,q,a) profile that survives the bound: the packed sequence plus up to 4
    perturbations that still survive, 4 seeds × 3·10⁵ swaps each.
  - Completed up to n = 24, with 108+ sequences. Best gap per n: −3 (n = 14, 15), −2 (16),
    −3 (18, 19, 20, 21, 22, 23, 24). Mostly −3 or −4.
- This matches the PROVE agent's hill-climb, which stayed 3–6 short.
- Structured families (circulants, products, regular graphs) are pointless here: they have
  M = n and so a huge RHS.

## Why counterexamples look unlikely
- A counterexample needs M ≥ 2, degrees spread nearly uniformly over 3..~4q with every
  multiplicity ≈ M, and a small a. It must still reach γ₂ ≥ M(q+a) ≈ n·q/(4(q−2)), which is
  about 0.5n at q = 4.
- Every search consistently tops out 2–4 below that. The random-set bound fails to close the
  gap only narrowly, by 0.02–3. Both agents lean towards the statements being TRUE. Closing
  the residual band needs a structural argument; for example, γ₂ ≤ n/2 for δ ≥ 3 graphs would
  settle the q = 4 profiles.

## Files (in this directory)
- `eval389.c`: Lean-faithful evaluator for geng streams; flags `-f` (floor too), `-a` (all).
- `check_nx.py`: independent networkx checker.
- `sa389.c`: free annealing / `-s` degree-preserving annealing / `-g` batch γ₂.
- `run_sa.sh`, `seq_sa_batch.py`: drivers.
- `profile_bound.py`, `seqs.py`: random-set profile and sequence filters.
- `cegar.py` (fixed sequence), `cegar2.py` (whole profile), `drive_exact.py`: exact SAT.
- `bounds.log`: everything that was run.
