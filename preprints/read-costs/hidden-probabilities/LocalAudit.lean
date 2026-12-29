import OrbitCost
import TwoRows
import ObservedSplit
import Overlap
import SplitMark
import TailEntry

#check OrbitCost.dichotomy
#print axioms OrbitCost.dichotomy
#check OrbitCost.factor
#print axioms OrbitCost.factor
#check OrbitCost.pair_maximum
#print axioms OrbitCost.pair_maximum
#check OrbitCost.universal
#print axioms OrbitCost.universal
#check OrbitCost.positive_universal
#print axioms OrbitCost.positive_universal
#check OrbitCost.subblock_universal
#print axioms OrbitCost.subblock_universal
#check OrbitCost.global_maximum
#print axioms OrbitCost.global_maximum
#check OrbitCost.nonnegative_exact
#print axioms OrbitCost.nonnegative_exact
#check OrbitCost.positive_exact
#print axioms OrbitCost.positive_exact
#check OrbitCost.coordinate_minimum
#print axioms OrbitCost.coordinate_minimum
#check OrbitCost.maximal_range
#print axioms OrbitCost.maximal_range
#check TwoRows.exact_range
#print axioms TwoRows.exact_range
#check TwoRows.positive_range
#print axioms TwoRows.positive_range
#check CF6753.PrivateCoin.erasure
#print axioms CF6753.PrivateCoin.erasure
#check CF6753.PrivateCoin.cells
#print axioms CF6753.PrivateCoin.cells
#check CF6753.PrivateCoin.spread_exact
#print axioms CF6753.PrivateCoin.spread_exact
#check CF6753.PrivateCoin.strict_exact
#print axioms CF6753.PrivateCoin.strict_exact
#check CF6753.PrivateCoin.fibre_exact
#print axioms CF6753.PrivateCoin.fibre_exact
#check CF6753.PrivateCoin.endpoint_iff
#print axioms CF6753.PrivateCoin.endpoint_iff
#check CF6753.PrivateCoin.zero_iff
#print axioms CF6753.PrivateCoin.zero_iff
#check CF6753.PrivateCoin.refine_preserves
#print axioms CF6753.PrivateCoin.refine_preserves
#check CF6753.PrivateCoin.facts
#print axioms CF6753.PrivateCoin.facts
#check CF6753.PrivateCoin.fibre_shift
#print axioms CF6753.PrivateCoin.fibre_shift
#check CF6753.PrivateCoin.promote_ok
#print axioms CF6753.PrivateCoin.promote_ok
#check CF6753.PrivateCoin.reach_varied
#print axioms CF6753.PrivateCoin.reach_varied
#check CF6753.PrivateCoin.answers_varied
#print axioms CF6753.PrivateCoin.answers_varied
#check CF6753.PrivateCoin.crossing
#print axioms CF6753.PrivateCoin.crossing
#check CF6753.PrivateCoin.construct
#print axioms CF6753.PrivateCoin.construct
#check CF6753.PrivateCoin.region
#print axioms CF6753.PrivateCoin.region
#check CF6753.PrivateCoin.projection
#print axioms CF6753.PrivateCoin.projection
#check CF6753.PrivateCoin.exact_limit
#print axioms CF6753.PrivateCoin.exact_limit
#check CF6753.PrivateCoin.limit15
#print axioms CF6753.PrivateCoin.limit15
#check CF6753.PrivateCoin.localized
#print axioms CF6753.PrivateCoin.localized
#check CF6753.ObservedSplit.card
#print axioms CF6753.ObservedSplit.card
#check CF6753.ObservedSplit.insert
#print axioms CF6753.ObservedSplit.insert
#check CF6753.ObservedSplit.upper
#print axioms CF6753.ObservedSplit.upper
#check CF6753.ObservedSplit.exact_range
#print axioms CF6753.ObservedSplit.exact_range
#check CF6753.ObservedSplit.sibling
#print axioms CF6753.ObservedSplit.sibling
#check CF6753.ObservedSplit.fibre_sibling
#print axioms CF6753.ObservedSplit.fibre_sibling
#check CF6753.ObservedSplit.Hidden.ok
#print axioms CF6753.ObservedSplit.Hidden.ok
#check CF6753.ObservedSplit.Hidden.answers
#print axioms CF6753.ObservedSplit.Hidden.answers
#check CF6753.ObservedSplit.Hidden.zero
#print axioms CF6753.ObservedSplit.Hidden.zero
#check CF6753.ObservedSplit.Hidden.unobserved
#print axioms CF6753.ObservedSplit.Hidden.unobserved
#check CF6753.ObservedSplit.Hidden.local_interval
#print axioms CF6753.ObservedSplit.Hidden.local_interval
#check CF6753.ObservedSplit.Hidden.global_singleton
#print axioms CF6753.ObservedSplit.Hidden.global_singleton
#check CF6753.ObservedSplit.redirect_legal
#print axioms CF6753.ObservedSplit.redirect_legal
#check CF6753.ObservedSplit.redirect_reach
#print axioms CF6753.ObservedSplit.redirect_reach
#check CF6753.ObservedSplit.redirect_observes
#print axioms CF6753.ObservedSplit.redirect_observes
#check CF6753.ObservedSplit.redirect_gap
#print axioms CF6753.ObservedSplit.redirect_gap
#check CF6753.ObservableLaw.common_law
#print axioms CF6753.ObservableLaw.common_law
#check CF6753.ObservableLaw.read_formula
#print axioms CF6753.ObservableLaw.read_formula
#check CF6753.ObservableLaw.repeated
#print axioms CF6753.ObservableLaw.repeated
#check CF6753.ObservableLaw.smaller
#print axioms CF6753.ObservableLaw.smaller
#check CF6753.ObservableLaw.square
#print axioms CF6753.ObservableLaw.square
#check CF6753.ObservableLaw.rank_dichotomy
#print axioms CF6753.ObservableLaw.rank_dichotomy
#check CF6753.Peak.common_mass
#print axioms CF6753.Peak.common_mass
#check CF6753.Peak.tangent
#print axioms CF6753.Peak.tangent
#check CF6753.Peak.equality
#print axioms CF6753.Peak.equality
#check CF6753.Peak.step_equality
#print axioms CF6753.Peak.step_equality
#check CF6753.Peak.cycle_optimal
#print axioms CF6753.Peak.cycle_optimal
#check CF6753.Peak.total_equality
#print axioms CF6753.Peak.total_equality
#check CF6753.ObservedSplit.oscillation_strict
#print axioms CF6753.ObservedSplit.oscillation_strict
#check CF6753.ObservedSplit.overlap_mean
#print axioms CF6753.ObservedSplit.overlap_mean
#check CF6753.Splice.legal
#print axioms CF6753.Splice.legal
#check CF6753.Splice.reach_new
#print axioms CF6753.Splice.reach_new
#check CF6753.Splice.new_gap
#print axioms CF6753.Splice.new_gap
#check CF6753.Splice.new_positive
#print axioms CF6753.Splice.new_positive
#check CF6753.Shadow.root_cost
#print axioms CF6753.Shadow.root_cost
#check CF6753.Shadow.next_cost
#print axioms CF6753.Shadow.next_cost
#check CF6753.Shadow.coordinates
#print axioms CF6753.Shadow.coordinates
#check CF6753.Shadow.local_interval
#print axioms CF6753.Shadow.local_interval
#check CF6753.Shadow.obstruction
#print axioms CF6753.Shadow.obstruction
#check CF6753.Shadow.reserve
#print axioms CF6753.Shadow.reserve
#check CF6753.Shadow.reach_two
#print axioms CF6753.Shadow.reach_two
#check CF6753.Shadow.install
#print axioms CF6753.Shadow.install
#check CF6753.Shadow.residual_ok
#print axioms CF6753.Shadow.residual_ok
#check CF6753.Shadow.choose
#print axioms CF6753.Shadow.choose
#check CF6753.Shadow.machine_ok
#print axioms CF6753.Shadow.machine_ok
#check CF6753.Shadow.resume
#print axioms CF6753.Shadow.resume
#check CF6753.Shadow.machine_same
#print axioms CF6753.Shadow.machine_same
#check CF6753.Shadow.machine_probe
#print axioms CF6753.Shadow.machine_probe
#check CF6753.Shadow.machine_positive
#print axioms CF6753.Shadow.machine_positive
#check CF6753.Shadow.rebuild
#print axioms CF6753.Shadow.rebuild
#check CF6753.Shadow.combine
#print axioms CF6753.Shadow.combine
#check CF6753.Shadow.combine_same
#print axioms CF6753.Shadow.combine_same
#check CF6753.Shadow.fixed_space
#print axioms CF6753.Shadow.fixed_space
#check CF6753.Shadow.exact_probe
#print axioms CF6753.Shadow.exact_probe
#check CF6753.Shadow.single_fibre
#print axioms CF6753.Shadow.single_fibre
#check CF6753.Shadow.preserved
#print axioms CF6753.Shadow.preserved
#check CF6753.Shadow.independent
#print axioms CF6753.Shadow.independent
#check CF6753.Shadow.rectangle
#print axioms CF6753.Shadow.rectangle
#check CF6753.Shadow.exact_rectangle
#print axioms CF6753.Shadow.exact_rectangle
#check CF6753.Shadow.compressed_bound
#print axioms CF6753.Shadow.compressed_bound
#check CF6753.Shadow.machine_twice
#print axioms CF6753.Shadow.machine_twice
#check CF6753.Shadow.twice_push
#print axioms CF6753.Shadow.twice_push
#check CF6753.Shadow.fixed_traces
#print axioms CF6753.Shadow.fixed_traces
#check CF6753.Shadow.joint_traces
#print axioms CF6753.Shadow.joint_traces
#check CF6753.Shadow.exact_traces
#print axioms CF6753.Shadow.exact_traces
#check CF6753.Shadow.native_space
#print axioms CF6753.Shadow.native_space
#check CF6753.Shadow.at_fixed_trace
#print axioms CF6753.Shadow.at_fixed_trace
#check CF6753.Shadow.class_constraints
#print axioms CF6753.Shadow.class_constraints
#check CF6753.Shadow.every_class
#print axioms CF6753.Shadow.every_class
#check CF6753.Shadow.rational_interval
#print axioms CF6753.Shadow.rational_interval
#check CF6753.Shadow.mask_separation
#print axioms CF6753.Shadow.mask_separation
#check CF6753.Shadow.finite_gap
#print axioms CF6753.Shadow.finite_gap
#check CF6753.Shadow.observed_gap
#print axioms CF6753.Shadow.observed_gap
#check CF6753.Shadow.reflect_pair
#print axioms CF6753.Shadow.reflect_pair
#check CF6753.Shadow.grid
#print axioms CF6753.Shadow.grid
#check CF6753.Shadow.grid_gap
#print axioms CF6753.Shadow.grid_gap
#check CF6753.Shadow.class_grid_gap
#print axioms CF6753.Shadow.class_grid_gap
#check CF6753.Shadow.residual_floor
#print axioms CF6753.Shadow.residual_floor
#check CF6753.Shadow.lower_grid_gap
#print axioms CF6753.Shadow.lower_grid_gap
#check CF6753.Shadow.Phase.card
#print axioms CF6753.Shadow.Phase.card
#check CF6753.Shadow.Phase.derivative
#print axioms CF6753.Shadow.Phase.derivative
#check CF6753.Shadow.Phase.generate
#print axioms CF6753.Shadow.Phase.generate
#check CF6753.Shadow.Output.legal
#print axioms CF6753.Shadow.Output.legal
#check CF6753.Shadow.Output.preserves_twice
#print axioms CF6753.Shadow.Output.preserves_twice
#check CF6753.Shadow.Output.enter_marks
#print axioms CF6753.Shadow.Output.enter_marks
#check CF6753.Shadow.Output.response
#print axioms CF6753.Shadow.Output.response
#check CF6753.Shadow.Window.feasible_depth
#print axioms CF6753.Shadow.Window.feasible_depth
#check CF6753.Shadow.Window.exact_signal
#print axioms CF6753.Shadow.Window.exact_signal
#check CF6753.Shadow.Window.quantitative
#print axioms CF6753.Shadow.Window.quantitative
#check CF6753.Shadow.Window.build_matches
#print axioms CF6753.Shadow.Window.build_matches
#check CF6753.Shadow.Window.build_same
#print axioms CF6753.Shadow.Window.build_same
#check CF6753.Shadow.Window.realize
#print axioms CF6753.Shadow.Window.realize
#check CF6753.Shadow.Window.size_lower
#print axioms CF6753.Shadow.Window.size_lower
#check CF6753.Shadow.Phase.limited_derivative
#print axioms CF6753.Shadow.Phase.limited_derivative
#check CF6753.Shadow.Phase.generate_finite
#print axioms CF6753.Shadow.Phase.generate_finite
#check CF6753.Shadow.Window.bounded_size
#print axioms CF6753.Shadow.Window.bounded_size
#check CF6753.Shadow.Window.all_depths
#print axioms CF6753.Shadow.Window.all_depths
#check CF6753.Shadow.Window.simultaneous_closure
#print axioms CF6753.Shadow.Window.simultaneous_closure
#check CF6753.Shadow.Window.every_triple
#print axioms CF6753.Shadow.Window.every_triple
#check CF6753.Shadow.Window.missing_top
#print axioms CF6753.Shadow.Window.missing_top
#check CF6753.Shadow.Window.missing_bottom
#print axioms CF6753.Shadow.Window.missing_bottom
#check CF6753.Shadow.Window.finite_size
#print axioms CF6753.Shadow.Window.finite_size
#check CF6753.Shadow.Window.cheaper
#print axioms CF6753.Shadow.Window.cheaper
#check CF6753.Shadow.Window.finite_or_separated
#print axioms CF6753.Shadow.Window.finite_or_separated
#check CF6753.Shadow.Window.binary_depths
#print axioms CF6753.Shadow.Window.binary_depths
#check CF6753.Shadow.Anchor.representation
#print axioms CF6753.Shadow.Anchor.representation
#check CF6753.Shadow.Anchor.witness_plus
#print axioms CF6753.Shadow.Anchor.witness_plus
#check CF6753.Shadow.Window.depth_cost
#print axioms CF6753.Shadow.Window.depth_cost
#check CF6753.Shadow.Window.finite_forces
#print axioms CF6753.Shadow.Window.finite_forces
#check CF6753.Shadow.Window.first_two
#print axioms CF6753.Shadow.Window.first_two
#check CF6753.Shadow.Window.extra_depth
#print axioms CF6753.Shadow.Window.extra_depth
#check CF6753.Shadow.Window.contact
#print axioms CF6753.Shadow.Window.contact
#check CF6753.Shadow.Window.switch
#print axioms CF6753.Shadow.Window.switch
#check CF6753.Shadow.Window.mark_early
#print axioms CF6753.Shadow.Window.mark_early
#check CF6753.Shadow.Window.mark_separates
#print axioms CF6753.Shadow.Window.mark_separates
#check CF6753.Shadow.Window.reserved
#print axioms CF6753.Shadow.Window.reserved
#check CF6753.Shadow.Window.in_quiet
#print axioms CF6753.Shadow.Window.in_quiet
#check CF6753.Shadow.Window.enough
#print axioms CF6753.Shadow.Window.enough
