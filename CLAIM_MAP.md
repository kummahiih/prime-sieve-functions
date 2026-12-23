# Proof and evidence map

**Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements**

Version 4 of certXiv 2612.00128

[Manuscript](paper/sieve-family.pdf) · [Lean sources](lean/LatticeFiltration/Sieve/) · [Numerical verifier](verify_sieve_family.py) · [Expected output](expected-output.txt) · [Tests](tests/)

Lean checks the formal statements in the middle column under their stated hypotheses. The right column identifies the arguments that connect them to the manuscript. A successful kernel replay covers only the formal statements. Python checks particular examples and numerical enclosures separately.

## Verification index

| Evidence | What it covers | How to inspect it |
| --- | --- | --- |
| certXiv v3 TCB-2 | Sandboxed Python replay, job `job-cdaaae1bc91a`. It covers the numerical verifier at the [v3 commit](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d). | [File identities](evidence/provenance.json) and [expected numerical output](expected-output.txt) |
| v4 Python, local | Identical output from the unchanged verifier. The 24 local tests include an independent graph construction, the squared-norm decomposition and exact Taylor bounds. | [Run](evidence/verifier-output.txt), [tests](evidence/python-tests.txt) and [new checks](tests/test_finite_inputs.py) |
| [v4 Lean 4.34.0](https://github.com/kummahiih/prime-sieve-functions/actions/runs/51405309727/job/158835059644) | 26 kernel-replayed project modules. The 25 direct claims name individual declarations and state their hypotheses. | [Replay](evidence/lean-replay.txt), [queries](evidence/Declarations.lean) and [63 signatures with 13 supporting definitions](evidence/declarations.json) |
| Written arguments | The graph-to-prefix step, limits and probability estimates, statistical guarantees, Hall application and optimization arguments. | [Paper](paper/sieve-family.pdf), particularly pp. 8–12 and 28–30 |
| Bibliographic evidence | Exact locators, statements used and scope boundaries for the four reviewed entries. | [Source notes](evidence/SOURCES.md) and [metadata](evidence/references.json) |

The [claim mappings](claim-mappings.json) quote the accompanying TeX source. The [local index](evidence/index.json) links the 55 records to source lines, pages, dependencies and where applicable exact signatures. A finite analogue is listed separately when the analytic proof does not logically depend on it. The generic `GraphAlgebra` module supplies infrastructure and has no direct paper claim.

## Direct declaration links

| Claim key | Qualified theorem | Source location |
| --- | --- | --- |
| `hub-law` | `Sieve.Prune.Walk.hub_law` | [Walk.lean, line 103](lean/LatticeFiltration/Sieve/Walk.lean#L103) |
| `prefix-decoder` | `Sieve.Prune.Decode.correct` | [Decode.lean, line 70](lean/LatticeFiltration/Sieve/Decode.lean#L70) |
| `sharp-exact` | `SieveRank.sharp` | [Correction.lean, line 95](lean/LatticeFiltration/Sieve/Correction.lean#L95) |
| `shared-report` | `SieveRank.Prefix.splice` | [Prefix.lean, line 39](lean/LatticeFiltration/Sieve/Prefix.lean#L39) |
| `separate-bands` | `SieveRank.Prefix.sharp_bands` | [Prefix.lean, line 91](lean/LatticeFiltration/Sieve/Prefix.lean#L91) |
| `family-threshold` | `SieveRank.Family.threshold` | [Family.lean, line 35](lean/LatticeFiltration/Sieve/Family.lean#L35) |
| `no-endpoint` | `SieveRank.Family.no_finite_endpoint` | [Family.lean, line 56](lean/LatticeFiltration/Sieve/Family.lean#L56) |
| `scaled-drop` | `SieveRank.Family.contraction` | [Family.lean, line 68](lean/LatticeFiltration/Sieve/Family.lean#L68) |
| `strict-bands` | `SieveRank.Prefix.relative_sharp` | [Prefix.lean, line 114](lean/LatticeFiltration/Sieve/Prefix.lean#L114) |
| `band-contact` | `SieveRank.Prefix.relative_boundary` | [Prefix.lean, line 131](lean/LatticeFiltration/Sieve/Prefix.lean#L131) |
| `finite-transfer` | `Sieve.Prune.Occupancy.strict_transfer` | [Occupancy.lean, line 96](lean/LatticeFiltration/Sieve/Occupancy.lean#L96) |
| `two-misses` | `Sieve.Prune.Batch.miss_pair` | [Batch.lean, line 19](lean/LatticeFiltration/Sieve/Batch.lean#L19) |
| `nearest-mean` | `Sieve.Prune.Batch.nearest` | [Batch.lean, line 37](lean/LatticeFiltration/Sieve/Batch.lean#L37) |
| `one-deviation` | `Sieve.Prune.Batch.deviation` | [Batch.lean, line 82](lean/LatticeFiltration/Sieve/Batch.lean#L82) |
| `weighted-risk` | `Sieve.Prune.Batch.risk` | [Batch.lean, line 108](lean/LatticeFiltration/Sieve/Batch.lean#L108) |
| `fourth-inputs` | `Sieve.FiniteInputs.rank_inputs` | [FiniteInputs.lean, line 38](lean/LatticeFiltration/Sieve/FiniteInputs.lean#L38) |
| `squared-norm` | `Sieve.FiniteInputs.squared_norm` | [FiniteInputs.lean, line 46](lean/LatticeFiltration/Sieve/FiniteInputs.lean#L46) |
| `taylor` | `Sieve.FiniteInputs.taylor_certificate` | [FiniteInputs.lean, line 64](lean/LatticeFiltration/Sieve/FiniteInputs.lean#L64) |
| `frame-cost` | `Sieve.Prune.optimize_frame` | [Equation.lean, line 244](lean/LatticeFiltration/Sieve/Equation.lean#L244) |
| `load-comparison` | `Sieve.Prune.majorization` | [Loads.lean, line 164](lean/LatticeFiltration/Sieve/Loads.lean#L164) |
| `hall-rows` | `Sieve.Prune.hall_rows` | [Capacity.lean, line 27](lean/LatticeFiltration/Sieve/Capacity.lean#L27) |
| `block-slack` | `Sieve.Prune.block_slack` | [Capacity.lean, line 46](lean/LatticeFiltration/Sieve/Capacity.lean#L46) |
| `low-event` | `Sieve.Prune.low_certificate` | [Collision.lean, line 222](lean/LatticeFiltration/Sieve/Collision.lean#L222) |
| `high-event` | `Sieve.Prune.high_certificate` | [Collision.lean, line 233](lean/LatticeFiltration/Sieve/Collision.lean#L233) |
| `quota-floor` | `Sieve.Schedule.million_floor` | [Schedule.lean, line 61](lean/LatticeFiltration/Sieve/Schedule.lean#L61) |

## Theorem guide

| Claim | Lean evidence | Other evidence and scope |
| --- | --- | --- |
| **1. Recovering the pruning stage** | [Decode](lean/LatticeFiltration/Sieve/Decode.lean) proves `first_failure`, `test`, `Sieve.Prune.Decode.correct`, `identifiable_scaled`, `realizable` and `first_two`. The finite decoder assumes `Prefix` as detailed below. [Family](lean/LatticeFiltration/Sieve/Family.lean) proves the threshold for every rival and the endpoint obstruction assuming shared witnesses and separation where required. | The paper derives the exact limiting weights, orders them, handles full pruning, proves the sharp ratio prefix length and applies unique factorization. [Decoder tests](tests/test_decode.py) reconstruct the integers through 257 at stages 0 through 53. |
| **1A. Errors and erasures** | [Stages](lean/LatticeFiltration/Sieve/Stages.lean) proves `marker`. [Margin](lean/LatticeFiltration/Sieve/Margin.lean) proves `exact_margin`, `integral_test` and `relative_bands`. [RankOrder](lean/LatticeFiltration/Sieve/RankOrder.lean) proves `compareStages` and `ratio_eq_iff` under transition hypotheses. [Correction](lean/LatticeFiltration/Sieve/Correction.lean) proves `SieveRank.sharp` for exact symbols. [Prefix](lean/LatticeFiltration/Sieve/Prefix.lean) proves sharp separation for sets of reports and the scaled tolerance boundary. [Family](lean/LatticeFiltration/Sieve/Family.lean) proves the contraction with equality for equal denominators. | The paper supplies the ordered survivor lists and the real weights, extends the comparison through full pruning, combines relative error with erasures and substitutions, and proves sharpness at the tolerance boundary. |
| **1B. Independent samples in the limit** | [Occupancy](lean/LatticeFiltration/Sieve/Occupancy.lean) proves `buffer`, `sandwich`, `normalized` and `strict_transfer` for finite data under explicit hypotheses. [Batch](lean/LatticeFiltration/Sieve/Batch.lean) proves the joint miss inequality, tie rule, deviation test and weighted risk bound. | The proof of the rate in Appendix E is analytic. It includes concavity, the variance estimate, prime counts, decoding, confidence amplification and the lower bound with labels. The verifier checks finite examples of the count statistic. |
| **Appendix F. Finite graph** | [FiniteInputs](lean/LatticeFiltration/Sieve/FiniteInputs.lean) checks `rank_inputs`, `squared_norm` and `taylor_certificate` for fixed integer inputs. The connection to the fourth rank and the probability bound are written proofs. | The paper proves concentration for sorted counts and the decision guarantee. The verifier checks the 1,000-vertex constants by exact arithmetic. [Additional tests](tests/test_recovery.py) cover the numerical example and a tied rank. |
| **2. Degree power sums across stages** | [Stages](lean/LatticeFiltration/Sieve/Stages.lean) proves `cofactor`, `outgoing`, `sieve_at_every_stage`, `uncut`, `moment_chain` and `final_edges`. [Walk](lean/LatticeFiltration/Sieve/Walk.lean) proves `stage_law`. | The finite moments are nonincreasing at integer exponents. The paper derives the real-power formula, strict decrease of limiting values, Euler product and convergence when the number of processed primes grows with the graph. |
| **3. Endpoint and scaling near one** | The finite row identities used to obtain the series are checked as in Theorem 2. | Analytic proof in the paper. Mertens’ estimates, the tail integral, the entropy conclusion and the simultaneous limit lie outside the Lean development. The verifier checks selected values at exponent two. |
| **4. Minimum number of products** | [Packing](lean/LatticeFiltration/Sieve/Packing.lean) proves `lower_frame`. [Equation](lean/LatticeFiltration/Sieve/Equation.lean) proves `framed_realized`, `frame_ports`, `costs` and `optimize_frame`. | The lower bound uses the positive expression language and a supplied prime ℓ with √N < ℓ ≤ N. The paper supplies this prime by Bertrand’s postulate or direct inspection for small N. The cost counts binary products with free groups and sums. |
| **5. Majorization and attainable moments** | [Loads](lean/LatticeFiltration/Sieve/Loads.lean) proves `majorization` given an admissible assignment and an ordered pairing of prime lists whose first list is an initial prime segment. [Collision](lean/LatticeFiltration/Sieve/Collision.lean) proves `power_sum` for descending lists under prefix domination and integer exponents. | The paper constructs the comparisons of sorted prime degrees, uses convexity at real exponents and proves the density-zero fallback and continuum construction. |
| **6. Attainable prime degree limits** | [Loads](lean/LatticeFiltration/Sieve/Loads.lean) proves `assigned_le_covered`. [Capacity](lean/LatticeFiltration/Sieve/Capacity.lean) proves `Sieve.Prune.hall_rows` and `Sieve.Prune.block_slack`. | The paper supplies the residue counts, invokes Hall’s theorem and constructs one deterministic assignment for all cutoffs, with parent p satisfying p² ≤ n at each composite n. The passage to densities and the diagonal subsequence argument are in prose. |
| **7. Minimum distance at one million labels** | [Collision](lean/LatticeFiltration/Sieve/Collision.lean) proves `cap_moment`, `Sieve.Prune.low_certificate` and `Sieve.Prune.high_certificate` under the hypotheses below. | The paper selects the two events, verifies the application to competing assignments and proves optimality. The verifier checks both candidates, active-prime signs and outward-rounded distances. |
| **8. Limiting minimum distance** | The finite moment comparison in Theorem 7 is available in Lean. | The paper proves the limiting lower bound, uniqueness of the crossing, attainment and convergence of the optimizing degree fraction. The verifier bounds the omitted prime tail and brackets the crossing by bisection. |

## Hypotheses behind the finite proofs

### Theorem 1 — input to the decoder

The observer knows the ordered pruning family and the number of independent stationary walkers. The observations are exact limiting probabilities conditional on agreement at a fixed time. The paper obtains each positive non-hub weight by taking the appropriate root of its probability ratio to the hub. Clearing a common denominator in a finite prefix produces integer weights.

In `Sieve.Prune.Decode.Prefix p q R ws ps`, the list `ps` names the proposed processed primes, `R` is the scaled remaining mass, and `ws` is the input list. The hypothesis has two cases.

- Each processed prime r consumes a weight a satisfying R = a r. The rest of the prefix satisfies the hypothesis at mass R − a.
- At the boundary, R > 0 and the next two weights a and b satisfy R = a p = b q for primes p < q. Later entries are unrestricted.

Only the mass and the weights are inputs to `decode`. The theorem `Sieve.Prune.Decode.correct` returns the proposed list and the two boundary primes. The theorem `identifiable_scaled` permits different denominators after cross multiplication. The theorem `realizable` constructs a scaled prefix with the required algebraic relations. Separately, `first_two` assumes that p and q are the first two primes above the cutoff and that q < 2p.

The paper shows why the graph supplies these hypotheses. Its lower bound of r + 2 counts **only an initial segment of the ordered non-hub ratios**. The first r + 1 ratios coincide with those of every later stage. Absolute hub probabilities already distinguish the stages by Theorem 2. The ordered-family promise is essential for interpreting the output as the arithmetic stage.

The paper compares moving only 12 and moving only 18 from parent 2 to parent 3. The labelled assignments differ, yet the degree of every label agrees for all N ≥ 18. Moving all multiples of 12 or all integers congruent to 6 modulo 12 starting at 18 instead yields distinct positive-density transfers with the same limiting degrees after normalization. These are statements about labelled assignments. The proofs are in prose, with finite examples checked in [Python](tests/).

### Theorems 1A and 1B — where the written proofs enter

`SieveRank.sharp` assumes finite r<t, k≠0 and `SieveRank.Transition` for every adjacent stage from r up to t. At width L the previous slots agree. On the old tail, weights are W/n(j) with W>0 and nondecreasing n starting at p>1. The new tail starts W/p and continues W(p−1)/(p n(σ(j))) for a strictly increasing σ with σ(0)>0. These equations hold after common integer scaling. Section 4 derives these hypotheses by deleting multiples of the next prime. Correction characterizes ambiguous reports for exact surviving symbols in a fixed prefix, with the positions of erasures visible. Margin checks integer inequalities after denominators have been cleared. These results address a list with fixed rank slots.

For a finite stage r and a rival t, the report sets share witnesses on the first min(r,t)+1 slots and are disjoint thereafter at the specified strict tolerance. These are hypotheses of `SieveRank.Family.threshold`. The paper identifies the surviving denominators and verifies these hypotheses, including when t is full pruning. The equality case of `contraction` uses identical old and new denominators at the first changed slot. A strictly increasing subsequence alone does not ensure this equality.

For independent samples the observer only needs to recognize repeats within each batch. `Sieve.Prune.Occupancy.strict_transfer` compares finite lists with equal positive total transferred mass. The gain and loss comparisons require separated slope bounds. This is a finite analogue. Appendix E derives the slope inequalities from the concavity of the presence probability, deals with a countable alphabet and proves the matching sample bounds. The formal risk bound uses the integer-scaled `LocalGap` condition and arbitrary finite lists with nonnegative integer masses. At the final target it permits a true mean below the last candidate. Passing to the statistical law and proving the required order of observations remain analytic steps.

### Appendix F and its integer checks

F.2 gives the top four degrees at each relevant stage. For unlisted vertices below 100 the row bounds are 216, 87 and 63, respectively. For larger vertices they are 70, 65 and 63. The fourth vertex changes from 4 to 5. Once 3 has acted, 5 keeps degree 67. The independent graph test constructs the full graph and processes the eleven primes through 31.

In F.3 the full degree sum of squares is 1,639,093 + 30,574 + 50,807 = 1,720,474. The test computes each part. Lean evaluates the full sum by grouping divisor pairs through 31. The polynomial check uses U=285318000 and V=27527584. Multiplication by 67²·17!·V¹⁷ clears the inequality between the Taylor sum and 80D/67². The Lean proof uses only integer arithmetic. F.1 supplies the statistical implication.

### Theorem 6 — from requests to assignments

A repeated prime in the list of slots represents another request. In `Sieve.Prune.hall_rows`, the inequalities for every sublist of slots are equivalent to checking the full request multiplicities of each collection of rows against the number of covered entries in the block. The application uses distinct integer targets.

In `Sieve.Prune.block_slack`, write P for the positive period, E for the expected covered count multiplied by P, D for the requested count and O for the observed count. The lemma assumes (k + 1)DP ≤ kE, E ≤ OP + P² and (k + 1)P² ≤ E. It concludes D ≤ O. The period estimate and the block length in the paper supply these bounds.

The verifier’s `check_capacity` independently enumerates the attainable partial assignments on [25, 36) for rows 2, 3 and 5. Their 84 quota vectors agree with those passing the seven nonempty row tests among all 1,728 candidates. This finite example illustrates the row criterion. The proof for all blocks uses Hall’s theorem.

### Theorem 7 — from event bounds to numerical certificates

Let u and v be the descending prime degree lists for a competitor and the least-prime rule. Lean assumes that each prefix sum of u is bounded by the corresponding prefix sum of v. Write v(m) for v with its first two entries replaced by m and v₁ + v₂ − m. Both certificates require v₁ + v₂ ≤ 2m. They use a common fixed contribution F, integer exponent k and the size identity F + ∑ v(m)ᵢᵏ = A + B for the candidate event numerator A and complement B. Write A′ for the competitor’s event numerator.

- `Sieve.Prune.low_certificate` assumes u₁ ≤ m ≤ v₁ and A ≤ A′.
- `Sieve.Prune.high_certificate` assumes at least two rows, m ≤ u₁ and A + u₁ᵏ ≤ A′ + mᵏ.

Both prove A(F + ∑ uᵢᵏ) ≤ A′(A + B). For positive denominators the competitor therefore gives the chosen event at least the candidate’s probability. At k = 2 the candidate’s event must also realize its total variation distance. That step uses the signs of the probability excesses.

| Degree m at 2 | Transfers to 3 | Sum of squared degrees | Active primes with positive excess |
| ---: | ---: | ---: | --- |
| 435,914 | 64,086 | 1,250,291,846,552 | None |
| 435,915 | 64,085 | 1,250,292,256,876 | 2 only |

The [verifier](verify_sieve_family.py) checks transfer feasibility, candidate ordering and the signs at all 168 active primes. It encloses the target constant 6/π² and rounds the positive excesses outwards. The [computed output](expected-output.txt) gives the sign margins and the two disjoint distance intervals. The paper uses the first event below the split and the second above it. At this fixed cutoff eligibility requires p² ≤ N. The stronger restriction p² ≤ n belongs to the all-cutoff construction of Theorem 6.

### Corollary to Theorem 8 — one assignment for the finite and limiting optima

Set β = 6(1/2 − x∗), where x∗ is the crossing in Theorem 8. Transfer 6j from 2 to 3 exactly when ⌊βj⌋ exceeds ⌊β(j − 1)⌋. The paper proves that the number of transfers through N is ⌊β⌊N/6⌋⌋ and that their limiting density gives the optimizer. At N = 1,000,000 the Python enclosure of x∗ pins down this integer as 64,085. The finite optimality then follows from Theorem 7. [Schedule](lean/LatticeFiltration/Sieve/Schedule.lean) checks the finite telescoping count, the exclusion of 6, the square restriction at every chosen target and the interval implication at one million. The general theorems assume an integer quota starting at zero, zero at one and increasing in steps of at most one. The module constructs the quota for rational slopes. The paper verifies the quota hypotheses for the real slope β and supplies the limit argument. Lean does not compute the real root.

## Supporting results

| Topic | What the sources establish |
| --- | --- |
| Stationary sampling | In [Walk](lean/LatticeFiltration/Sieve/Walk.lean), `common_rows`, `at_label`, `agreement` and `hub_law` count common neighbors and agreeing oriented edge samples. The rational hub identity assumes symmetry, N ≥ 2 and hub degree N − 1. The probability interpretation and the two normalizations are derived in the paper. |
| Full divisibility | [DivisibilityFinite](lean/LatticeFiltration/DivisibilityFinite.lean) proves `degree_formula` and `pairs_square`. [Zeta](lean/LatticeFiltration/Sieve/Zeta.lean) proves `unpruned_degree`, `divisor_pair_bound` and `zeta_gap` for the finite comparison. The last lemma uses exponent k + 2 with N ≤ R² and N ≤ 2ᵐ. The paper passes to limits. |
| Least-prime rule | [Collision](lean/LatticeFiltration/Sieve/Collision.lean) proves `root_count`, `counted`, `pruned_sum` and `pruned_moment`. [Walk](lean/LatticeFiltration/Sieve/Walk.lean) proves `common_divisors`, `shared_least`, `pruned_agreement` and `pruned_law`. Tuples containing 1 contribute zero to the shared-prime count, so division by (N − 1)ᵏ gives the probability for uniform labels from 2 through N. |
| Alternative parent rule | In [Walk](lean/LatticeFiltration/Sieve/Walk.lean), `Walk.Twelve` checks the reassignment of multiples of 12, including the affected counts, the squared difference at cutoffs divisible by 12 and the rational limiting difference. The limiting argument is in prose. |
| Filtration and waiting | [Filters](lean/LatticeFiltration/Sieve/Filters.lean) proves `by_rank` and `by_flag`, the latter for N ≥ 56. [Holding](lean/LatticeFiltration/Sieve/Holding.lean) proves `balanced`, `snapshots` and `same_rank_step`. The lemma `reciprocal_flow` in [Collision](lean/LatticeFiltration/Sieve/Collision.lean) uses a common multiple K ≥ N of the labels. The geometric interpretation and normalization are in the paper. |
| Scalar moments and other graphs | The paper proves reconstruction for convergent power sums of weights in the unit interval and constructs an infinite graph with prescribed limiting weights. [Python tests](tests/test_sieve_family.py) check interpolation on a star and counts in a nested graph. |

## Reproduction and version history

Run these commands from the repository root with the pinned Lean toolchain and Python 3.

```sh
bash check-lean.sh
python3 -I -S -B -m unittest discover -s tests -v
python3 -I -S -B verify_sieve_family.py
```

Compare the last command’s output with [expected-output.txt](expected-output.txt). The stage index r in the paper counts processed primes. In Lean, `RowAt` uses their last prime value t, with t = 0 at the initial stage.

The version 1 manuscript cited [03133af](https://github.com/kummahiih/prime-sieve-functions/tree/03133af32d8eda1e4053cd66fda8486a35d226ea). The journal reported a replay of [4bc6754](https://github.com/kummahiih/prime-sieve-functions/tree/4bc675451c183bc357579c506cbfe80c48798ca8). The [comparison](https://github.com/kummahiih/prime-sieve-functions/compare/03133af32d8eda1e4053cd66fda8486a35d226ea...4bc675451c183bc357579c506cbfe80c48798ca8) changes only `README.md`, `CLAIM_MAP.md`, `paper/sieve-family.tex` and `paper/sieve-family.pdf`. The Lean sources, Python verifier, tests and expected output were identical at those two revisions. Version 2 adds the candidate sign and distance certificates, an all-cutoff schedule, finite Lean proofs for that schedule and additional tests. [EVIDENCE.sha256](EVIDENCE.sha256) identifies the files used for verification alongside the typeset article.

The [published v3 inputs](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d) supply the baseline. This revision adds the family, prefix and batch proofs, the integer checks for Appendix F, three independent Python tests, a manuscript claim graph and source notes. To recheck the catalogue after the kernel replay, run `python3 -I -S -B evidence/declaration_index.py` and then `python3 -I -S -B evidence/check_index.py`.
