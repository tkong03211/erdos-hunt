# Erdős #149 (strong chromatic index, Δ = 4): SEARCH agent report

**Status: partial (no counterexample).** No graph with Δ ≤ 4 and sq ≥ 21 was found. Every
exhaustive range below satisfies sq ≤ 20. Apart from n = 9 and 10, no graph with exact sq above 17 was found (n = 17 was only certified ≤ 20).

## Target and definition

`Erdos149.erdos_149`: `(G.strongChromaticIndex : ℝ) ≤ 5/4 * (G.maxDegree : ℝ)^2`.
In `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean`, distinct
edges e, f may share a colour iff `StronglyIndependent e f`: `∀ u ∈ e, ∀ v ∈ f, u ≠ v ∧ ¬ G.Adj u v`.
So two edges conflict when they share a vertex **or are joined by an edge**. Then
sq(G) = χ(L(G)²), the chromatic number of the conflict graph on E(G). The checker uses exactly
this relation (`build_conflict` in `sqcheck.c`, `conflict_graph` in `sat_verify.py`).

For Δ = 4 the bound is 20, and Huang–Santana–Yu prove sq ≤ 21. A counterexample is therefore a
graph with Δ ≤ 4 and sq = 21 exactly. (Δ ≤ 3 is a theorem, sq ≤ 10, so it was skipped.)

## Reduction used to scope the results (stated precisely)

L(G − v)² is an *induced* subgraph of L(G)². Deleting a vertex keeps every adjacency among
the remaining vertices, so conflicts among the remaining edges do not change. Suppose some
graph with Δ ≤ 4 has sq ≥ 21. Take a vertex-minimal induced subgraph G′ with sq ≥ 21. Then:

- G′ is connected, because sq is the maximum over components.
- For every vertex v, a 20-colouring of G′ − v cannot be extended to the deg(v) edges at v.
  Those edges pairwise conflict. If each edge e at v had at most 20 − deg(v) conflicts outside
  the star at v, every list would have ≥ deg(v) free colours and Hall's condition would give an
  extension. So **every vertex lies on an edge with ≥ 20 conflicts**.
- An edge uv has at most 4(deg u + deg v − 2) conflicts. Hence **δ(G′) ≥ 3**: a degree-1 vertex
  allows at most 12 conflicts and a degree-2 vertex at most 16. Every degree-3 vertex has a
  degree-4 neighbour.

So "all connected graphs with δ ≥ 3, Δ ≤ 4 on n vertices have sq ≤ 20" implies
"**all graphs with Δ ≤ 4 on ≤ n vertices have sq ≤ 20**". That is how the d3D4 row is read.

*Caveat:* the stronger "every edge has ≥ 20 conflicts" (edge-criticality) is **not** valid
as stated. Deleting an edge e of G can remove conflicts between other edges that were joined
by e. The `crit_candidates` count in `bounds.log` is informational only and was never used to
prune. The PROVE agent's Lean-proven 20-core criterion (sq ≥ 21 iff the 20-core of L(G)² is
nonempty and not 20-colourable) is a valid filter. It was not needed here because geng is the
bottleneck, not the colouring check. Every graph was checked in full: DSATUR, then clique
plus exact B&B.

The Lv–Li–Yu and Bensmail–Bonamy–Hocquard reductions (minimal counterexample close to
4-regular) were **not** used to prune. The 4-regular rows are an extra class, not a claim
that they cover all minimal counterexamples.

## Verified ranges (all exhaustive, geng + `sqcheck`)

| class | n | graphs | result |
|---|---|---|---|
| connected δ≥3, Δ≤4 (`geng -c -d3 -D4`) | 5–12 | 367,690 total | exact sq for every graph; max 20 (n=10, C₅[2]), 18 (n=9) |
| connected δ≥3, Δ≤4 | 13 | 3,325,439 | max sq 17 (matches the PROVE agent's independent count of 3.3M) |
| connected δ≥3, Δ≤4 | 14 | 36,801,545 | max sq 17 (4 B&B-unresolved graphs have ub ≤ 14) |
| connected 4-regular (`geng -c -d4 -D4`) | 5–14 | 1…88,168 | exact; max per n: 10,12,14,16,18,20,17,15,16,17 |
| connected 4-regular | 15 | 805,491 | max sq 17 (all 57 B&B-unresolved graphs have ub ≤ 17) |
| connected 4-regular | 16 | 8,037,418 | max sq **17**: sq ≤ 17 for all (5 graphs with B&B ub 18 were 17-coloured by CaDiCaL); local search found sq = 17 at n=16 |
| connected 4-regular | 17 | 86,221,634 (8 res/mod parts; total matches OEIS A006820) | sq ≤ 20 for all: a greedy DSATUR colouring with ≤ 20 colours was found for **every** graph (decision mode `-k 20`), so no exact search was needed |

**Theorem-level computational statement:** every graph with Δ ≤ 4 on at most **14** vertices
has sq ≤ 20 (via the reduction above), and every connected 4-regular graph on at most **17**
vertices has sq ≤ 20 (in fact ≤ 17 for 11 ≤ n ≤ 16; for n = 17 only ≤ 20 was certified).

**Graphs with sq ≥ 18 (n ≤ 16):** only two:
- C₅[2] (`IreRB?NBo`, n=10, sq = 20 = |E|, complete conflict graph). This is the extremal example.
- the circulant C₉(1,3) (`HCrfbo{`, n=9, sq = 18 = |E|, complete conflict graph).

For 11 ≤ n ≤ 16 the maximum is ≤ 17. That is a gap of 3 below the bound.

## Non-exhaustive probes

- **Cayley graphs** of order 5–64 on cyclic groups (all circulants), Z_p×Z_q, and metacyclic
  Z_k⋊Z_m (incl. dihedral), with |S| ∈ {3,4} and connected: 1,907 non-isomorphic graphs. Exact sq ≥ 17 occurs
  only for C₅[2] (20), C₉(1,3) (18) and one 11-vertex graph (17). Everything else is ≤ 17: either DSATUR < 17, or the B&B-unresolved ub-18 cases, which CaDiCaL 17-coloured.
- **Simulated annealing** over connected 4-regular graphs, n = 11…40 (2 seeds each). It uses
  double-edge switches and maximises a DSATUR + Culberson iterated-greedy upper bound plus clique
  size. The top candidates were checked exactly by SAT. The best exact sq found is **17 for every
  n from 11 to 40**. It reproduces the exhaustive maxima for n ≤ 16 and finds C₅[2] at n=10.

## Validation

- Known values: sq(C₅)=5, Petersen 5, C₅[2]=20, K₄,₄=16, K₅=10, K₃,₃=9, Q₃=6, C₆=3. All correct.
- `sqcheck.c` (bitset DSATUR + clique + exact DSATUR B&B) was cross-checked against
  `sat_verify.py`, an independent networkx conflict graph with a pysat encoding (Glucose4 /
  CaDiCaL). Inputs: all 4-regular graphs n ≤ 12, all δ≥3,Δ≤4 graphs n = 9, and the validation set.
  2,533 graphs, 0 mismatches.
- Rigour for "≤ 20": every graph's sq bound comes from an explicit colouring (DSATUR / B&B / SAT
  model). B&B "HARD" cases (node limit 2·10⁶) are listed in `out/*.hits` with their lb/ub. Every
  ub was ≤ 18.

## Files

- `sqcheck.c`: checker. Modes: exact; `-x X` (exact only if DSATUR ≥ X); `-k 20` (decide ≤ 20).
  `-DWIDE` allows ≤ 128 edges.
- `sat_verify.py`: independent SAT recomputation and cross-check.
- `run_range.sh`, `chain*.sh`: geng res/mod drivers (≤ 2 cores). `bounds.log` holds every range,
  with counts, histograms and wall time.
- `gen_cayley.py`: Cayley graph generator. `lsearch.c` + `ls_batch.sh`: local search.
- `out/`: per-range logs and hit files (graph6 of all graphs with sq ≥ 18 and all HARD cases).

## Assessment

There is no sign of a counterexample. sq drops sharply away from C₅[2]: 20 at n=10, ≤ 17 at
n ≥ 11 in every class searched. A Δ=4 counterexample would need χ(L(G)²) = 21 > ω(L(G)²), since
ω ≤ 20 for Δ = 4 by Chung–Gyárfás–Tuza–Trotter. None of the probes came close (best 17).
Exhaustive search past n = 17 is limited by geng: n = 17 4-regular took ~5 CPU-hours, and
n = 18 has ~10⁹ graphs (~50 CPU-hours). Pushing further would need genreg or a dedicated generator.
