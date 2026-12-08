import HBL.V7.DotItem19.Item19ActualFredholmLift

noncomputable section
open Filter MeasureTheory
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.Modulation (bubble)

def physicalHartree (h : ℝ → ℝ) (r : ℝ) :=
  (8 * Real.pi * hartreeKappa * bubble r ^ 3) *
    ∫ t, bubble t ^ 3 * h t * hartreeRadialLog r t ∂halfLineMeasure

theorem bubble_cube_eq_weight (r : ℝ) :
    bubble r ^ 3 = bubble r * (1+r^2)⁻¹ := by
  rw [show bubble r ^ 3 = bubble r * bubble r ^ 2 by ring]
  rw [← birmanSquareWeight, birmanSquareWeight_closed]

theorem actual_hartree_undress (x : RealL2 halfLineMeasure) (h : ℝ → ℝ)
    (hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] fun t => (1+t^2)⁻¹ * h t) :
    undress (weightedHartreeOperator x) =ᵐ[halfLineMeasure] physicalHartree h := by
  have hk : (weightedHartreeOperator x : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun r => ∫ t, weightedHartreeKernel r t * x t ∂halfLineMeasure := by
    unfold weightedHartreeOperator weightedHartreeKernelL2
    exact operator_toLp_ae_eq_integral _ _ x
  filter_upwards [hk] with r hr
  unfold undress physicalHartree
  rw [hr, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [ht,weightedHartreeKernel,bubble_cube_eq_weight,bubble_cube_eq_weight]
  ring

theorem actual_plus_undress (x : RealL2 halfLineMeasure) (h : ℝ → ℝ)
    (hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] fun t => (1+t^2)⁻¹ * h t) :
    undress (weightedPotentialOperator x) =ᵐ[halfLineMeasure]
      fun r => (9 / (1+r^2)^2) * h r + physicalHartree h r := by
  have hp : weightedPotentialOperator x = (9 : ℝ) • x + weightedHartreeOperator x := rfl
  rw [hp]
  filter_upwards [Lp.coeFn_add ((9 : ℝ) • x) (weightedHartreeOperator x),
    Lp.coeFn_smul (9 : ℝ) x, hx, actual_hartree_undress x h hx] with r ha hs hr hh
  change _ = _ at ha
  change ((9 : ℝ) • x) r = 9 * x r at hs
  unfold undress at hh ⊢
  rw [ha,Pi.add_apply,hs,hr,← hh]
  rw [div_eq_mul_inv,← inv_pow]
  ring

theorem physicalHartree_eq_nonlocalApply (h : ℝ → ℝ) (r : ℝ) :
    physicalHartree h r = nonlocalApply h r := by
  unfold physicalHartree nonlocalApply
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by unfold hartreeKernel hartreeRadialLog; ring

#print axioms physicalHartree_eq_nonlocalApply
#print axioms actual_hartree_undress
#print axioms actual_plus_undress
end HBL.V7.Item19
