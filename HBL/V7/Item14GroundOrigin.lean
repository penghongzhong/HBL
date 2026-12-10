import HBL.V7.Item14GroundThreshold
import HBL.AffineTailSecondRationalIntegral

/-! The zero-radius Hartree row and the pointwise stationary equation on
all of physical three-space. The singular row at zero is integrated by
polar coordinates before using continuity of the Cartesian Laplacian. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace HBL.V7.Item14

open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private def originRow (r : ℝ) : ℝ := (r ^ 2)⁻¹ * bubble r ^ 4

private theorem originRow_eq : densityRow ground 0 = fun y : X => originRow ‖y‖ := by
  funext y
  rw [densityRow, ground_norm, sub_zero, physicalHartreeKernel, originRow]

private theorem originRow_radial_ae :
    (fun r : ℝ => r ^ 2 * originRow r) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun r => ((1 + r ^ 2) ^ 2)⁻¹) := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  rw [originRow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr'.ne'), one_mul,
    show bubble r ^ 4 = (bubble r ^ 2) ^ 2 by ring, bubble_sq, inv_pow]

/-- The full three-dimensional inverse-square convolution is absolutely
integrable also at x = 0, where angular division by the radius is unavailable. -/
theorem ground_origin_row :
    Integrable (densityRow ground 0) ∧
    hartreeKappa * (∫ y : X, densityRow ground 0 y) = 3 := by
  rw [originRow_eq]
  constructor
  · have hdim : Module.finrank ℝ X = 3 := by simp [X]
    apply (integrable_fun_norm_addHaar (volume : Measure X)).2
    simp only [hdim, Nat.reduceSub, smul_eq_mul]
    exact second_rational_integrableOn.congr originRow_radial_ae.symm
  · rw [physicalRadial3_integral originRow, integral_congr_ae originRow_radial_ae,
      second_rational_integral, hartreeKappa]
    field_simp [Real.pi_ne_zero]

theorem ground_row_integrable_all (x : X) : Integrable (densityRow ground x) := by
  by_cases hx : x = 0
  · subst x
    exact ground_origin_row.1
  · exact ground_row_integrable x hx

theorem ground_hartree_all (x : X) : hartree ground x = 3 * ground x ^ 5 := by
  by_cases hx : x = 0
  · subst x
    rw [hartree, ground_origin_row.2]
    norm_num [ground, bubble]
  · rw [ground_hartree x hx, radialHartreeNonlinearity,
      radialHartreePotential_bubble_four (norm_pos_iff.mpr hx), ground]
    push_cast
    ring

theorem ground_laplacian_continuous : Continuous (Laplacian.laplacian ground) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis ground (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply continuous_finsetSum
  intro i _
  have hc : Continuous (fun x : X => iteratedFDeriv ℝ 2 ground x) :=
    ground_smooth.continuous_iteratedFDeriv (by norm_num)
  exact (continuous_eval_const _).comp hc

/-- No exceptional point remains in the actual Cartesian stationary equation. -/
theorem ground_stationary_all (x : X) :
    Laplacian.laplacian ground x + hartree ground x = 0 := by
  have hN : Continuous (hartree ground) := by
    rw [show hartree ground = fun y => 3 * ground y ^ 5 from funext ground_hartree_all]
    exact continuous_const.mul (ground_smooth.continuous.pow 5)
  have he : EqOn (fun y => Laplacian.laplacian ground y + hartree ground y)
      (fun _ => 0) ({0}ᶜ : Set X) := fun y hy => ground_stationary y hy
  exact he.closure (ground_laplacian_continuous.add hN) continuous_const
    (dense_compl_singleton (0 : X) x)

#print axioms ground_origin_row
#print axioms ground_row_integrable_all
#print axioms ground_stationary_all

end HBL.V7.Item14
