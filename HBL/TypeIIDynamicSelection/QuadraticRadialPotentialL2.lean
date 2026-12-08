import HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-! The true radial Hartree potential maps L²(y²dy) to L²(dr), by the
positive Mellin kernel and one-dimensional dilation of Lebesgue measure. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace HBL.TypeIIDynamicSelection.QuadraticRadialPotentialL2
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private def weight (z : ℝ) := hartreeRadialLog 1 z / Real.sqrt z
private theorem weight_meas : Measurable weight := by unfold weight hartreeRadialLog; fun_prop
private theorem weight_pos {z : ℝ} (hz : 0 < z) : 0 ≤ weight z :=
  div_nonneg (hartreeRadialLog_nonneg _ _ zero_lt_one hz) (Real.sqrt_nonneg z)

def mellinMass : ℝ≥0∞ := ∫⁻ z, ‖weight z‖ₑ ∂μ

theorem mellinMass_lt_top : mellinMass < ⊤ := by
  apply Integrable.hasFiniteIntegral
  have hnear : IntegrableOn weight (Ioc 0 2) := by
    have h := (unit_row_integrable.mono_set (show Ioc (0:ℝ) 2 ⊆ Ioi 0 from fun _ h => h.1)).const_mul 2
    apply h.mono' weight_meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=2))] with z hz
    rw [Real.norm_of_nonneg (weight_pos hz.1)]
    have hd : weight z = row 1 z * Real.sqrt z := by
      unfold weight row
      apply (div_eq_iff (Real.sqrt_pos.mpr hz.1).ne').2
      rw [mul_assoc,← sq,Real.sq_sqrt hz.1.le,div_mul_cancel₀ _ hz.1.ne']
    rw [hd,mul_comm (row 1 z)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hz.2]⟩)
      (div_nonneg (hartreeRadialLog_nonneg _ _ zero_lt_one hz.1) hz.1.le)
  have hfar : IntegrableOn weight (Ioi 2) := by
    have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ) < -1) (by norm_num : (0:ℝ) < 2)).const_mul 4
    apply h.mono' weight_meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(2:ℝ)))] with z hz
    have hp : 0 < z := lt_trans (by norm_num : (0:ℝ)<2) hz
    rw [Real.norm_of_nonneg (weight_pos hp)]
    have hL : hartreeRadialLog 1 z ≤ 4/z := by
      simpa [hartreeRadialLog] using (radialLog_far_inv_bound 1 z zero_lt_one (by linarith [show 2 < z from hz])).2
    calc
      _ ≤ (4/z) / Real.sqrt z := div_le_div_of_nonneg_right hL (Real.sqrt_nonneg _)
      _ = 4*z^(-(3/2):ℝ) := by
        rw [Real.sqrt_eq_rpow,div_div,show z * z^(1/2:ℝ) = z^(3/2:ℝ) by
          nth_rw 1 [← Real.rpow_one z]
          rw [← Real.rpow_add hp]
          norm_num,Real.rpow_neg hp.le,div_eq_mul_inv]
  change IntegrableOn weight (Ioi 0)
  exact Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 2 by norm_num) ▸ hnear.union hfar

private theorem dilation (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialHartreePotential g r =
      (2*Real.pi*hartreeKappa) * ∫ z in Ioi (0:ℝ), hartreeRadialLog 1 z * ((z*r)*g (z*r)) := by
  let f := fun y : ℝ => y*hartreeRadialLog r y*g y
  have he := integral_comp_mul_left_Ioi' f 0 hr
  simp only [smul_eq_mul,mul_zero] at he
  unfold radialHartreePotential
  change _ * (∫ y in Ioi (0:ℝ), f y) = _
  rw [← he,← mul_assoc,div_mul_cancel₀ _ hr.ne']
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  have hL : hartreeRadialLog r (r*z) = hartreeRadialLog 1 z := by
    unfold hartreeRadialLog
    rw [show r+r*z=r*(1+z) by ring,show r-r*z=r*(1-z) by ring,abs_mul,
      abs_of_pos hr,mul_div_mul_left _ _ hr.ne']
  dsimp [f]
  rw [hL,mul_comm r z]
  ring

theorem lintegral_sq_le_mass_mul (ν : Measure ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂ν)^2 ≤ ν univ * ∫⁻ z, f z ^2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f:=fun _ : ℝ => (1:ℝ≥0∞)) (g:=f) measurable_const.aemeasurable hf.aemeasurable
  simp only [Pi.mul_apply,one_mul,lintegral_const,ENNReal.rpow_two] at h
  calc
    _ ≤ _ := pow_le_pow_left' h 2
    _ = _ := by
      rw [mul_pow]
      simp only [← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul]
      norm_num

private def ν : Measure ℝ := μ.withDensity (fun z => ‖weight z‖ₑ)
private theorem ν_univ : ν univ = mellinMass := by simp [ν,mellinMass,withDensity_apply]

private theorem conditional_bound (w : ℝ → ℝ) (hw : Measurable w) (r : ℝ) :
    ‖∫ z in Ioi (0:ℝ), hartreeRadialLog 1 z * w (z*r)‖ₑ ^2 ≤
      mellinMass * ∫⁻ z, (‖Real.sqrt z‖ₑ * ‖w (z*r)‖ₑ)^2 ∂ν := by
  let h := fun z : ℝ => ‖Real.sqrt z‖ₑ * ‖w (z*r)‖ₑ
  have hh : Measurable h := Real.continuous_sqrt.measurable.enorm.mul ((hw.comp (measurable_id.mul_const r)).enorm)
  have hz : ‖∫ z in Ioi (0:ℝ), hartreeRadialLog 1 z * w (z*r)‖ₑ ≤ ∫⁻ z, h z ∂ν := by
    apply (enorm_integral_le_lintegral_enorm _).trans
    rw [ν,lintegral_withDensity_eq_lintegral_mul μ weight_meas.enorm hh]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    have hid : hartreeRadialLog 1 z = weight z * Real.sqrt z := (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hz).ne').symm
    dsimp [h]
    rw [hid,enorm_mul,enorm_mul,mul_assoc]
  exact (pow_le_pow_left' hz 2).trans ((ν_univ ▸ lintegral_sq_le_mass_mul ν h hh))

theorem weighted_dilation_sq (w : ℝ → ℝ) (hwi : IntegrableOn (fun y => (w y)^2) (Ioi 0))
    {z : ℝ} (hz : 0 < z) :
    (∫⁻ r, (‖Real.sqrt z‖ₑ * ‖w (z*r)‖ₑ)^2 ∂μ) = ∫⁻ y, ‖w y‖ₑ^2 ∂μ := by
  have hwi' : IntegrableOn (fun r => (w (z*r))^2) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun y => (w y)^2) 0 hz).mpr (by simpa only [mul_zero] using hwi)
  have hn (v : ℝ) : ENNReal.ofReal (v^2) = ‖v‖ₑ^2 := by
    rw [← sq_abs v,ENNReal.ofReal_pow (abs_nonneg _) 2,← Real.norm_eq_abs,ofReal_norm]
  simp only [mul_pow,← hn,Real.sq_sqrt hz.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← ofReal_integral_eq_lintegral_ofReal hwi'
    (Eventually.of_forall fun _ => sq_nonneg _),← ofReal_integral_eq_lintegral_ofReal hwi
      (Eventually.of_forall fun _ => sq_nonneg _),← ENNReal.ofReal_mul hz.le]
  apply congrArg ENNReal.ofReal
  simpa only [smul_eq_mul,mul_zero] using integral_comp_mul_left_Ioi' (fun y => (w y)^2) 0 hz

/-- The true radial Coulomb operator maps polar L² to unweighted positive-ray L².
The finite constant is independent of the density and of spatial cutoffs. -/
theorem radial_potential_L2 (g : ℝ → ℝ) (hg : Measurable g)
    (hgi : IntegrableOn (fun y => (y*g y)^2) (Ioi 0)) :
    (∫⁻ r in Ioi (0:ℝ), ‖radialHartreePotential g r‖ₑ^2) ≤
       ‖2*Real.pi*hartreeKappa‖ₑ^2 * mellinMass^2 * ∫⁻ y in Ioi (0:ℝ), ‖y*g y‖ₑ^2 := by
  let w := fun y : ℝ => y*g y
  have hw : Measurable w := measurable_id.mul hg
  let A := ‖2*Real.pi*hartreeKappa‖ₑ^2
  let H := fun (r z : ℝ) => (‖Real.sqrt z‖ₑ * ‖w (z*r)‖ₑ)^2
  have hH : Measurable (Function.uncurry H) := by
    have hw' : Measurable (fun p : ℝ × ℝ => w (p.2*p.1)) := hw.comp (measurable_snd.mul measurable_fst)
    dsimp only [H,Function.uncurry]
    fun_prop
  have hν : ∀ᵐ z ∂ν, 0 < z := withDensity_absolutelyContinuous μ _ (ae_restrict_mem measurableSet_Ioi)
  have hfin : IsFiniteMeasure ν := ⟨ν_univ ▸ mellinMass_lt_top⟩
  have hs : (∫⁻ r, ∫⁻ z, H r z ∂ν ∂μ) = ν univ * ∫⁻ y, ‖w y‖ₑ^2 ∂μ := by
    rw [lintegral_lintegral_swap hH.aemeasurable]
    calc
      _ = ∫⁻ _ : ℝ, (∫⁻ y, ‖w y‖ₑ^2 ∂μ) ∂ν :=
        lintegral_congr_ae (hν.mono fun z hz => weighted_dilation_sq w hgi hz)
      _ = _ := by rw [lintegral_const,mul_comm]
  calc
    _ ≤ ∫⁻ r, (A*mellinMass) * ∫⁻ z, H r z ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
      rw [dilation g hr,enorm_mul,mul_pow]
      change A * _ ≤ (A*mellinMass) * _
      rw [mul_assoc]
      exact mul_le_mul_right (conditional_bound w hw r) _
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by finiteness)) mellinMass_lt_top.ne),hs,ν_univ]
      dsimp [A,w,μ]
      ring

#print axioms mellinMass_lt_top
#print axioms radial_potential_L2
end HBL.TypeIIDynamicSelection.QuadraticRadialPotentialL2
