import HBL.TypeIIDynamicSelection.QuadraticCriticalDilation
import HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The canonical positive-ray energy coordinate of the scaled ground state. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticBubbleCoordinate
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticCriticalDilation HBL.TypeIIDynamicSelection.QuadraticWeakTube
open HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private def baseJet (x : ℝ) : ℂ := (((Real.sqrt (1+x^2))⁻¹^3:ℝ):ℂ)
private def jet (x : ℝ) : ℂ := (Ioi (0:ℝ)).indicator baseJet x

private theorem jet_majorant (x : ℝ) : ‖jet x‖^2 ≤ (1+x^2)⁻¹ := by
  by_cases h : 0<x
  · rw [jet, indicator_of_mem (s:=Ioi (0:ℝ)) h,baseJet,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤(Real.sqrt (1+x^2))⁻¹^3)]
    let u := Real.sqrt (1+x^2)
    have u2 : u^2=1+x^2 := Real.sq_sqrt (by positivity)
    have u1 : 1≤u := by nlinarith [Real.sqrt_nonneg (1+x^2),sq_nonneg x]
    rw [← u2,Real.sqrt_sq (by linarith : 0≤u),← inv_pow]
    have hi : u⁻¹≤1 := inv_le_one_of_one_le₀ u1
    have hi0 : 0≤u⁻¹ := by positivity
    change (u⁻¹^3)^2 ≤ u⁻¹^2
    apply pow_le_pow_left₀ (by positivity) _ 2
    simpa using pow_le_pow_of_le_one hi0 hi (show 1≤3 by decide)
  · rw [jet,indicator_of_notMem (s:=Ioi (0:ℝ)) h]; simp; positivity

private theorem jet_meas : Measurable jet := by
  apply Measurable.indicator _ measurableSet_Ioi
  unfold baseJet
  fun_prop

private theorem jet_L2 : MemLp jet 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm jet_meas.aestronglyMeasurable).mpr
  apply integrable_inv_one_add_sq.mono' (jet_meas.norm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact jet_majorant x

private def unitBubble : RayL2 := jet_L2.toLp jet

/-- The critical-energy coordinate of r ↦ √l W(lr). -/
def ground {l : ℝ} (hl : 0<l) : RayL2 := dilate l hl unitBubble

theorem ground_positive {l : ℝ} (hl : 0<l) :
    ∀ᵐ r : ℝ, r≤0 → ground hl r=0 := by
  apply dilate_positive
  filter_upwards [jet_L2.coeFn_toLp] with r hr hn
  simp only [unitBubble,hr,jet,indicator_of_notMem (s:=Ioi (0:ℝ)) (not_lt.mpr hn : r ∉ Ioi (0:ℝ))]

theorem ground_bound {l : ℝ} (hl : 0<l) : ‖ground hl‖ ≤ Real.sqrt Real.pi := by
  rw [ground,dilate_isometry]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt Real.pi_pos.le,←real_inner_self_eq_norm_sq (x:=unitBubble),L2.inner_def,
    ←integral_univ_inv_one_add_sq]
  simp only [real_inner_self_eq_norm_sq]
  apply integral_mono_ae ((Lp.memLp unitBubble).integrable_norm_pow (by norm_num : (2:ℕ)≠0)) integrable_inv_one_add_sq
  filter_upwards [jet_L2.coeFn_toLp] with r hr
  simpa only [unitBubble,hr] using jet_majorant r

private theorem wjet (x : ℝ) : HasDerivAt (fun y : ℝ => (y * HBL.Modulation.bubble y:ℝ)) ((Real.sqrt (1+x^2))⁻¹^3) x := by
  let u := Real.sqrt (1+x^2)
  have u2 : u^2=1+x^2 := Real.sq_sqrt (by positivity)
  have hu : u≠0 := by dsimp [u]; positivity
  have hs := (((hasDerivAt_id x).pow 2).const_add 1).sqrt (by change 1+x^2 ≠ 0; positivity)
  change HasDerivAt (fun y : ℝ => y*(Real.sqrt (1+y^2))⁻¹) (u⁻¹^3) x
  apply ((hasDerivAt_id x).mul (hs.inv hu)).congr_deriv
  simp only [id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one]
  change 1*u⁻¹+x*(-(2*x/(2*u))/u^2)=_
  field_simp
  nlinarith only [u2]

theorem ground_primitive {l r : ℝ} (hl : 0<l) (hr : 0<r) :
    energyPrimitive (ground hl) r = (bubbleMassField l r:ℂ) := by
  have unit (y : ℝ) (hy : 0<y) : energyPrimitive unitBubble y = ((y*HBL.Modulation.bubble y:ℝ):ℂ) := by
    have aeJet : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) y)), unitBubble x = baseJet x := by
      filter_upwards [ae_restrict_of_ae jet_L2.coeFn_toLp,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=y))] with x hx hm
      rw [unitBubble,hx,jet,indicator_of_mem (s:=Ioi (0:ℝ)) (hm.1 : x∈Ioi (0:ℝ))]
    rw [energyPrimitive,integral_congr_ae aeJet,←intervalIntegral.integral_of_le hy.le]
    have hcont : Continuous baseJet := by unfold baseJet; fun_prop (disch := first | positivity | intro x; positivity)
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x (_ : x ∈ uIcc (0:ℝ) y) => (wjet x).ofReal_comp) ((hcont.intervalIntegrable _ _).congr (by
        intro x _; rfl) )
    simpa only [zero_mul,Complex.ofReal_zero,sub_zero,Complex.ofReal_pow,Complex.ofReal_inv,baseJet] using H
  rw [ground,primitive_dilate hl hr.le,unit _ (mul_pos hl hr)]
  unfold bubbleMassField
  rw [Complex.real_smul]
  push_cast
  have hroot : ((Real.sqrt l:ℝ):ℂ)^2 = (l:ℂ) := by exact_mod_cast Real.sq_sqrt hl.le
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hl).ne']
  linear_combination -((r:ℂ)*(HBL.Modulation.bubble (l*r):ℂ)) * hroot

#print axioms ground_bound
#print axioms ground_primitive
end HBL.TypeIIDynamicSelection.QuadraticBubbleCoordinate
