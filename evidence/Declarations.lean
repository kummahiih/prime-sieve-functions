import LatticeFiltration

/-!
Signatures and axiom dependencies of selected finite results.
Run from the root of a built project with
  lake env lean path/to/Declarations.lean
The checks read the imported declarations. Kernel replay of the project is
a separate operation performed by check-lean.sh.
-/

-- Agreement counts in Section 2
#check Sieve.Prune.Walk.at_label
#check Sieve.Prune.Walk.agreement
#check Sieve.Prune.Walk.hub_law
#check Sieve.Prune.Walk.stage_law

-- Theorem 1
#print Sieve.Prune.Decode.Prefix
#check Sieve.Prune.Decode.test
#check Sieve.Prune.Decode.first_failure
#check Sieve.Prune.Decode.correct
#check Sieve.Prune.Decode.identifiable_scaled
#check Sieve.Prune.Decode.realizable
#check Sieve.Prune.Decode.first_two

-- Theorem 1A
#check Sieve.Prune.marker
#check Sieve.Prune.Margin.exact_margin
#check Sieve.Prune.Margin.integral_test
#check Sieve.Prune.Margin.relative_bands
#print SieveRank.Transition
#print SieveRank.Fits
#check SieveRank.compareStages
#check SieveRank.ratio_eq_iff
#check SieveRank.sharp

-- Theorem 1B, finite mass and slope comparisons
#check Sieve.Prune.Occupancy.buffer
#check Sieve.Prune.Occupancy.sandwich
#check Sieve.Prune.Occupancy.normalized
#check Sieve.Prune.Occupancy.strict_transfer

-- Degree identities and finite sieve
#check Sieve.Prune.unpruned_degree
#check Sieve.Prune.zeta_gap
#check Sieve.Prune.cofactor
#check Sieve.Prune.outgoing
#check Sieve.Prune.sieve_at_every_stage
#check Sieve.Prune.uncut
#check Sieve.Prune.moment_chain
#check Sieve.Prune.final_edges
#check Sieve.Prune.Walk.shared_least
#check Sieve.Prune.Walk.pruned_law

-- Expression cost and assignment comparisons
#check Sieve.Prune.lower_frame
#check Sieve.Prune.framed_realized
#check Sieve.Prune.frame_ports
#check Sieve.Prune.costs
#check Sieve.Prune.optimize_frame
#check Sieve.Prune.majorization
#check Sieve.Prune.power_sum

-- Theorem 6
#check Sieve.Prune.assigned_le_covered
#check Sieve.Prune.hall_rows
#check Sieve.Prune.block_slack

-- Theorems 7 and 8, finite certificates
#print Sieve.Prune.Desc
#print Sieve.Prune.PrefixLE
#print Sieve.Prune.moved
#check Sieve.Prune.cap_moment
#check Sieve.Prune.low_certificate
#check Sieve.Prune.high_certificate
#print Sieve.Schedule.Quota
#check Sieve.Schedule.count_moves
#check Sieve.Schedule.valid_target
#check Sieve.Schedule.million_floor
#check Sieve.Schedule.million

-- Axioms used by the named theorems
#check Sieve.FiniteInputs.pairCount_eq
#check Sieve.FiniteInputs.rank_inputs
#check Sieve.FiniteInputs.squared_norm
#check Sieve.FiniteInputs.taylor_certificate


#print SieveRank.Prefix.Common
#print SieveRank.Prefix.Band
#print Sieve.Prune.Batch.LocalGap
#check SieveRank.Prefix.splice
#check SieveRank.Prefix.sharp_bands
#check SieveRank.Prefix.relative_sharp
#check SieveRank.Prefix.relative_boundary
#check Sieve.Prune.Batch.miss_pair
#check Sieve.Prune.Batch.nearest
#check Sieve.Prune.Batch.deviation
#check Sieve.Prune.Batch.risk

#print SieveRank.Family.Split
#print SieveRank.Family.Identifies
#print SieveRank.Family.cutoff
#check SieveRank.Family.threshold
#check SieveRank.Family.no_finite_endpoint
#check SieveRank.Family.contraction

#print axioms Sieve.Prune.Walk.at_label
#print axioms Sieve.Prune.Walk.agreement
#print axioms Sieve.Prune.Walk.hub_law
#print axioms Sieve.Prune.Walk.stage_law
#print axioms Sieve.Prune.Decode.test
#print axioms Sieve.Prune.Decode.first_failure
#print axioms Sieve.Prune.Decode.correct
#print axioms Sieve.Prune.Decode.identifiable_scaled
#print axioms Sieve.Prune.Decode.realizable
#print axioms Sieve.Prune.Decode.first_two
#print axioms Sieve.Prune.marker
#print axioms Sieve.Prune.Margin.exact_margin
#print axioms Sieve.Prune.Margin.integral_test
#print axioms Sieve.Prune.Margin.relative_bands
#print axioms SieveRank.compareStages
#print axioms SieveRank.ratio_eq_iff
#print axioms SieveRank.sharp
#print axioms Sieve.Prune.Occupancy.buffer
#print axioms Sieve.Prune.Occupancy.sandwich
#print axioms Sieve.Prune.Occupancy.normalized
#print axioms Sieve.Prune.Occupancy.strict_transfer
#print axioms Sieve.Prune.unpruned_degree
#print axioms Sieve.Prune.zeta_gap
#print axioms Sieve.Prune.cofactor
#print axioms Sieve.Prune.outgoing
#print axioms Sieve.Prune.sieve_at_every_stage
#print axioms Sieve.Prune.uncut
#print axioms Sieve.Prune.moment_chain
#print axioms Sieve.Prune.final_edges
#print axioms Sieve.Prune.Walk.shared_least
#print axioms Sieve.Prune.Walk.pruned_law
#print axioms Sieve.Prune.lower_frame
#print axioms Sieve.Prune.framed_realized
#print axioms Sieve.Prune.frame_ports
#print axioms Sieve.Prune.costs
#print axioms Sieve.Prune.optimize_frame
#print axioms Sieve.Prune.majorization
#print axioms Sieve.Prune.power_sum
#print axioms Sieve.Prune.assigned_le_covered
#print axioms Sieve.Prune.hall_rows
#print axioms Sieve.Prune.block_slack
#print axioms Sieve.Prune.cap_moment
#print axioms Sieve.Prune.low_certificate
#print axioms Sieve.Prune.high_certificate
#print axioms Sieve.Schedule.count_moves
#print axioms Sieve.Schedule.valid_target
#print axioms Sieve.Schedule.million_floor
#print axioms Sieve.Schedule.million
#print axioms Sieve.FiniteInputs.pairCount_eq
#print axioms Sieve.FiniteInputs.rank_inputs
#print axioms Sieve.FiniteInputs.squared_norm
#print axioms Sieve.FiniteInputs.taylor_certificate
#print axioms SieveRank.Prefix.splice
#print axioms SieveRank.Prefix.sharp_bands
#print axioms SieveRank.Prefix.relative_sharp
#print axioms SieveRank.Prefix.relative_boundary
#print axioms Sieve.Prune.Batch.miss_pair
#print axioms Sieve.Prune.Batch.nearest
#print axioms Sieve.Prune.Batch.deviation
#print axioms Sieve.Prune.Batch.risk
#print axioms SieveRank.Family.threshold
#print axioms SieveRank.Family.no_finite_endpoint
#print axioms SieveRank.Family.contraction
