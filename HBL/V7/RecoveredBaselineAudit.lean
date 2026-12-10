/- Recheck the retained v7 roots and the two completed additions in one kernel import session.
   This audit does not assert the nonlinear blow-up main theorem. -/
import HBL.V7.Original19WeakCartesianFamily
import HBL.V7.Original21DistributionBackground
import HBL.V7.CutoffCombined
import HBL.V7.DotItem19.Item19ExactWeightedGreen
import HBL.V7.ExplicitAngularKernel
import HBL.V7.SphericalSeparated
import HBL.V7.DiagonalAudit
import HBL.V7.MultipoleFullActual
import HBL.V7.MultipoleUniformClosure
import HBL.V7.ComplexKernelPointwise
import HBL.V7.KernelAudit
import HBL.V7.GroundStateL2
import HBL.V7.Original10PhysicalRoot
import HBL.V7.Original12PhysicalThresholdRoot
import HBL.V7.PhaseThreshold
import HBL.V7.PhaseCorrectionPhysical
import HBL.V7.PhaseCorrectionUniqueness
import HBL.V7.PhaseCorrectionFar
import HBL.V7.DotItem16.Item16Original
import HBL.V7.Original25MovingThresholdCharge
import HBL.V7.Original39SlowZeroBlock
import HBL.V7.WeightCollision
import HBL.V7.GroundStateOperator
import HBL.V7.DotItem19.Original19GeneralCutoffWeak
import HBL.V7.ComplexKernel
import HBL.V7.Original20QuantitativeAffine
import HBL.V7.Original06Corrected

#print axioms HBL.V7.Item19.weak_cartesian_of_physical
#print axioms HBL.V7.Item19.original19_weak_cartesian_real_family
#print axioms HBL.V7.Item21.affine_test_iff
#print axioms HBL.V7.Item21.original21_crossed_distributions
#print axioms HBL.V7.Item21.pairNorm_integral
#print axioms HBL.V7.CutoffCombined.actual_rank_one_apply
#print axioms HBL.V7.CutoffCombined.normalized_cutoff_combined
#print axioms HBL.V7.CutoffCombined.zero_outer_rank
#print axioms HBL.Modulation.Monopole.exactWeightedGreenOperator_compact
#print axioms HBL.Modulation.Monopole.exactWeightedGreenOperator_kernel_certificate
#print axioms HBL.V7.Spherical.axis_norm
#print axioms HBL.V7.Spherical.angular_distance_sq
#print axioms HBL.V7.Spherical.explicit_angular_kernel
#print axioms HBL.V7.Spherical.surface_mass
#print axioms HBL.V7.Spherical.separated_distance_lower
#print axioms HBL.V7.Spherical.angular_separated
#print axioms HBL.V7.Spherical.separated_radii_environment
#print axioms HBL.V7.Diagonal.gap_log_le_radial
#print axioms HBL.V7.Diagonal.majorant_square_bound
#print axioms HBL.V7.Diagonal.majorant_square_integrableOn
#print axioms HBL.V7.Diagonal.majorant_integrableOn
#print axioms HBL.V7.Diagonal.near_diagonal_environment
#print axioms HBL.V7.TwoRadius.fullProfile_hasSum
#print axioms HBL.V7.TwoRadius.signed_full_iterEuler
#print axioms HBL.V7.TwoRadius.full_mode_hasSum_actual
#print axioms HBL.V7.TwoRadius.full_mode_uniform_actual
#print axioms HBL.V7.KernelEuler.kernel_iterEuler_zero
#print axioms HBL.V7.KernelEuler.kernel_uniform_orders
#print axioms HBL.V7.KernelEuler.angular_uniform_orders
#print axioms HBL.V7.KernelEuler.reflectedRemainder_eq
#print axioms HBL.V7.KernelEuler.reflected_kernel_remainder_bound
#print axioms HBL.V7.ComplexKernel.hartreeComplexK_memLp
#print axioms HBL.V7.ComplexKernel.hartree_test_integrable
#print axioms HBL.V7.ComplexKernel.hartree_complex_pointwise
#print axioms HBL.V7.tensor_basis_orthonormal
#print axioms HBL.V7.real_kernel_HS
#print axioms HBL.V7.hartree_real_HS
#print axioms HBL.V7.angularRow_symm
#print axioms HBL.V7.angularRow_separated
#print axioms HBL.V7.separated_logarithmic_rows
#print axioms HBL.V7.GroundState.test_memL2
#print axioms HBL.V7.GroundState.second_direction_memL2
#print axioms HBL.V7.GroundState.Lminus_memL2
#print axioms HBL.V7.GroundState.Lminus_L2_inner
#print axioms HBL.V7.GroundState.Lminus_L2_nonnegative
#print axioms HBL.V7.Original10Physical.physical_double_integral
#print axioms HBL.V7.Original10Physical.physical_form_eq
#print axioms HBL.V7.Original10Physical.item10_physical_energy_root
#print axioms HBL.V7.Original12.item12_physical_threshold_root
#print axioms HBL.V7.Phase.phi_over_r_limit
#print axioms HBL.V7.Phase.theta_over_r_limit
#print axioms HBL.V7.Phase.tail_slope
#print axioms HBL.V7.Phase.no_linear_tail_iff
#print axioms HBL.V7.Phase.phase_basis_zero
#print axioms HBL.V7.Phase.phase_basis_wronskian
#print axioms HBL.V7.Phase.variation_of_parameters
#print axioms HBL.V7.Phase.phase_tail_formula
#print axioms HBL.V7.Phase.Bregular_physical_gradient_not_memLp
#print axioms HBL.V7.Phase.scalingSource_physical
#print axioms HBL.V7.Phase.radial_operator_conjugation
#print axioms HBL.V7.Phase.Bregular_radial_equation
#print axioms HBL.V7.Phase.regular_forced_difference
#print axioms HBL.V7.Phase.physical_regular_difference
#print axioms HBL.V7.Phase.inverse_root_fourth_error
#print axioms HBL.V7.Phase.atan_linear_error
#print axioms HBL.V7.Phase.Qregular_far_error
#print axioms HBL.V7.Phase.Bregular_far_expansion
#print axioms HBL.V7.Item16Reuse.original16_full_environment
#print axioms HBL.V7.Original25.original25_moving_threshold_charge
#print axioms HBL.V7.Original39.original39_slow_zero_block
#print axioms HBL.V7.mem_admissible_iff
#print axioms HBL.V7.mem_weights_iff
#print axioms HBL.V7.mem_representations_iff
#print axioms HBL.V7.representations_card_le
#print axioms HBL.V7.weight_injective_of_irrational
#print axioms HBL.V7.irrational_representations_card
#print axioms HBL.V7.rational_diophantine
#print axioms HBL.V7.group_sum
#print axioms HBL.V7.group_weighted_sum
#print axioms HBL.V7.group_operator
#print axioms HBL.V7.GroundState.second_direction
#print axioms HBL.V7.GroundState.laplacian_coordinates
#print axioms HBL.V7.GroundState.direction_pair
#print axioms HBL.V7.GroundState.laplacian_pair
#print axioms HBL.V7.GroundState.Lminus_ground_state
#print axioms HBL.V7.GroundState.Lminus_nonnegative
#print axioms HBL.V7.Item19.original19_general_cutoff_weak_normalized
#print axioms HBL.V7.ComplexKernel.tensor_inner
#print axioms HBL.V7.ComplexKernel.tensor_norm
#print axioms HBL.V7.ComplexKernel.inner_operator
#print axioms HBL.V7.ComplexKernel.tensor_basis_orthonormal
#print axioms HBL.V7.ComplexKernel.complex_kernel_HS
#print axioms HBL.V7.ComplexKernel.hartreeComplexK_ae
#print axioms HBL.V7.ComplexKernel.hartree_complex_HS
#print axioms HBL.V7.ComplexKernel.hartree_complex_weak_apply

-- Original item 20 and the explicitly corrected item 6.
#print axioms HBL.V7.Item20.original20_quantitative_affine
#print axioms HBL.V7.Item20.normalizationFunctional_eval
#print axioms HBL.V7.Item20.channel_solution_charge_zero
#print axioms HBL.V7.Item20.original20_model_tail_invariance
#print axioms HBL.V7.Item20.original20_model_tail_distribution_invariance
#print axioms HBL.V7.Item20.original20_cutoff_invariance
#print axioms HBL.V7.Item20.original20_quantitative_and_cutoff_invariant
#print axioms HBL.V7.Original06Corrected.cutoff_kernel_eq_composition
#print axioms HBL.V7.Original06Corrected.original06_corrected
