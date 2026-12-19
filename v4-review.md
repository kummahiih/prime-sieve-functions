# Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements

**Pauli Rikula · certXiv:2612.00128 · Version 4 · 19 December 2026**

## What changes in this revision

The paper starts with one missing edge. If 5 has acted, 7 has lost its link to 35. With all integer labels hidden, the weight at 5 stays fixed, but the next ranked weight drops. One step of lookahead detects this change in the exact law.

In a sample the order itself can change, so the statistical procedure counts distinct locations within batches. No identities have to survive between batches. The order of the number of accepted agreements matches the lower bound even for an observer who reads every integer. The constants, runtime and number of walk steps are separate questions.

## Guide to the changes

| Referee point | Location in this PDF | Revision |
| --- | --- | --- |
| Main story | pp. 1–7 | The exact prefix, damaged ratios and sampling experiments now form one sequence. Section 4.5 compares what each observer retains. |
| Statistical experiment | p. 6, immediately before Theorem 1B | The target is min(r,J) for every finite stage and full pruning. Each independent observation is an accepted agreement from the limiting law. Within a batch only equality matters. Across batches retain the counts. |
| Uniformity | p. 9, E.3 | One batch size works because A≥P≥p keeps the moving prime band in the tail. The head and prime tail contribute O(A/log A), and the composite tail contributes O(A²/p²). Division by the squared gap gives O(p² log A/A + log² A), uniformly O(P log P). |
| No multiple-testing penalty | p. 10, E.4–E.5 | A wrong decision crosses a neighboring midpoint. One deviation bound suffices at the true stage. A two-stage comparison gives the lower bound with labels. |
| Finite certificate | pp. 11–12, F.1–F.3 | The fourth degree changes from 251 at label 4 to 100 and then 67 at label 5. All competitors are bounded. The squared norm is split into three sums and a rational recurrence checks the exponential estimate. |
| Supporting material | pp. 13–27 | The endpoint laws, alternative assignments and optimization are supplementary. The lattice and expression proofs are on pp. 24–25. The two-candidate numerical certificate remains on p. 23. |
| Formal scope | pp. 28–29, §16 | The verification index distinguishes the journal’s v3 Python replay, local Lean proofs, local tests and written arguments. Each linked finite result has a qualified name and explicit hypotheses. |
| Source traceability | pp. 30–31 and the source dossier | The intended editions and precise locators for Lichtman–Pomerance, Alaei et al. and McEliece are recorded. The DLMF entry now names NIST, DOI 10.18434/M3167, the release and the equations. The external registry remains under the journal’s control. |

## Checks and boundaries

The journal’s TCB-2 replay concerns the v3 Python verifier. The manifest, verifier and expected output in this package match v3 byte for byte. The local v4 verifier produced the same output. All 24 tests passed. Lean 4.34.0 replayed 23 local modules, including the new integer calculations for Appendix F.

The structured claim list has 44 exact manuscript passages, retaining the 14 v3 keys. Fourteen finite records each link to a named Lean theorem. The accompanying catalogue contains 52 selected theorem signatures and seven supporting definitions. Generic graph algebra is recorded as build infrastructure.

The statistical rate, the proof that the fourth rank is separated, the concentration argument and the analytic limits are written proofs. The finite integer checks alone do not establish these results. The journal records the status of each edition separately.

## Revision note

This revision brings the exact decoder, error bounds and anonymous sampling procedure together. It states the experiment before Theorem 1B, expands the uniform occupancy estimate and derives the finite certificate from the graph degrees. It separates the supplementary results, adds Lean checks for the finite arithmetic, links claims to their hypotheses and corrects the reference metadata. The main theorem statements and numerical optima are unchanged.
