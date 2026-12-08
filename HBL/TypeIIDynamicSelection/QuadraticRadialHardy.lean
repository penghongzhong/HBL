import HBL.TypeIIDynamicSelection.QuadraticTypeIIGoal
import HBL.TypeIIDynamicSelection.QuadraticRadialPotentialL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! The half-line Hardy inequality for the canonical radial representative,
with the sharp constant 2, and the resulting physical gradient energy bound. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace HBL.TypeIIDynamicSelection.QuadraticRadialHardy
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticRadialPotentialL2

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private abbrev η : Measure ℝ := volume.restrict (Ioc 0 1)
private def density (z : ℝ) := ENNReal.ofReal (z^(-(1/2):ℝ))
private theorem density_meas : Measurable density := by unfold density; fun_prop
private def ν := η.withDensity density

private theorem mass : ν univ = 2 := by
  rw [ν,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hi : IntervalIntegrable (fun z : ℝ => z^(-(1/2):ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with z hz
    exact Real.rpow_nonneg hz.1.le _),← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_rpow (Or.inl (by norm_num))]
  norm_num

private theorem avg (q : RayL2) {r : ℝ} (hr : 0 < r) :
    rayField q r = ∫ z in Ioc (0:ℝ) 1, q (z*r) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_right (fun y => q y) hr.ne',zero_mul,one_mul,
    intervalIntegral.integral_of_le hr.le,Complex.real_smul,Complex.ofReal_inv,rayField,energyPrimitive,
    div_eq_mul_inv,mul_comm]

private theorem weighted (q : RayL2) {r : ℝ} (hr : 0 < r) :
    ‖rayField q r‖ₑ^2 ≤ 2 * ∫⁻ z, (‖Real.sqrt z‖ₑ*‖q (z*r)‖ₑ)^2 ∂ν := by
  let h := fun z : ℝ => ‖Real.sqrt z‖ₑ*‖q (z*r)‖ₑ
  have hh : Measurable h := Real.continuous_sqrt.measurable.enorm.mul
    (((Lp.stronglyMeasurable q).measurable.comp (measurable_id.mul_const r)).enorm)
  have hb : ‖rayField q r‖ₑ ≤ ∫⁻ z, h z ∂ν := by
    rw [avg q hr]
    apply (enorm_integral_le_lintegral_enorm _).trans
    rw [ν,lintegral_withDensity_eq_lintegral_mul η density_meas hh]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with z hz
    dsimp [h,density]
    rw [← ofReal_norm (Real.sqrt z),Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hz.1.le _),Real.sqrt_eq_rpow,
      ← Real.rpow_add hz.1,neg_add_cancel,Real.rpow_zero,ENNReal.ofReal_one,one_mul]
  apply (pow_le_pow_left' hb 2).trans
  simpa only [mass] using lintegral_sq_le_mass_mul ν h hh

/-- The sharp Hardy bound for the exact field obtained from the primitive. -/
theorem rayField_hardy (q : RayL2) :
    (∫⁻ r in Ioi (0:ℝ), ‖rayField q r‖ₑ^2) ≤ 4 * ∫⁻ y in Ioi (0:ℝ), ‖q y‖ₑ^2 := by
  let H := fun (r z : ℝ) => (‖Real.sqrt z‖ₑ*‖q (z*r)‖ₑ)^2
  have hH : Measurable (Function.uncurry H) := by
    have hq : Measurable (fun p : ℝ × ℝ => q (p.2*p.1)) :=
      (Lp.stronglyMeasurable q).measurable.comp (measurable_snd.mul measurable_fst)
    dsimp only [H,Function.uncurry]
    fun_prop
  have hq : IntegrableOn (fun y : ℝ => ‖q y‖^2) (Ioi 0) :=
    ((Lp.memLp q).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).integrableOn
  have hz : ∀ᵐ z ∂ν, 0 < z := withDensity_absolutelyContinuous η _
    ((ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))).mono fun _ hz => hz.1)
  have hfin : IsFiniteMeasure ν := ⟨by rw [mass]; norm_num⟩
  have hd : (∫⁻ r, ∫⁻ z, H r z ∂ν ∂μ) = 2 * ∫⁻ y, ‖q y‖ₑ^2 ∂μ := by
    rw [lintegral_lintegral_swap hH.aemeasurable]
    calc
      _ = ∫⁻ _ : ℝ, (∫⁻ y, ‖q y‖ₑ^2 ∂μ) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hz] with z hz
        simpa only [enorm_norm] using (weighted_dilation_sq (fun y => ‖q y‖) hq hz)
      _ = _ := by rw [lintegral_const,mass,mul_comm]
  calc
    _ ≤ ∫⁻ r, 2 * ∫⁻ z, H r z ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
      exact weighted q hr
    _ = _ := by rw [lintegral_const_mul' _ _ (by norm_num),hd,← mul_assoc]; norm_num

private theorem total_energy (q : RayL2) : (∫⁻ y, ‖q y‖ₑ^2) = ‖q‖ₑ^2 := by
  rw [Lp.enorm_def,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (Lp.stronglyMeasurable q).aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat,ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast ((∫⁻ y, ‖q y‖ₑ^2)^(1/2:ℝ)) 2]
  rw [← ENNReal.rpow_mul]
  norm_num

/-- The field gradient in polar coordinates has uniformly bounded physical L² energy. -/
theorem physical_gradient_energy (q : RayL2) :
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2)*‖(q r - rayField q r)/(r:ℂ)‖ₑ^2) ≤
      10 * ‖q‖ₑ^2 := by
  have hq : (∫⁻ y in Ioi (0:ℝ), ‖q y‖ₑ^2) ≤ ‖q‖ₑ^2 := (setLIntegral_le_lintegral _ _).trans_eq (total_energy q)
  calc
    _ ≤ ∫⁻ r in Ioi (0:ℝ), 2 * (‖q r‖ₑ^2 + ‖rayField q r‖ₑ^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
      change 0 < r at hr
      have h : ENNReal.ofReal (r^2) * ‖(q r-rayField q r)/(r:ℂ)‖ₑ^2 = ‖q r-rayField q r‖ₑ^2 := by
        rw [← ofReal_norm,← ofReal_norm,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,
          ← ENNReal.ofReal_pow (div_nonneg (norm_nonneg _) hr.le),← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _),div_pow]
        congr 1
        field_simp [hr.ne']
      have bound (a b : ℂ) : ‖a-b‖ₑ^2 ≤ 2*(‖a‖ₑ^2+‖b‖ₑ^2) := by
        rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (‖a‖+‖b‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2
          _ ≤ _ := by nlinarith [sq_nonneg (‖a‖-‖b‖)]
      exact h.le.trans (bound ..)
    _ = 2*((∫⁻ r, ‖q r‖ₑ^2 ∂μ) + ∫⁻ r, ‖rayField q r‖ₑ^2 ∂μ) := by
      rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left ((Lp.stronglyMeasurable q).measurable.enorm.pow_const _)]
    _ ≤ 2*(‖q‖ₑ^2 + 4*‖q‖ₑ^2) := by
      gcongr
      exact (rayField_hardy q).trans (mul_le_mul_right hq _)
    _ = _ := by ring

#print axioms rayField_hardy
#print axioms physical_gradient_energy
end HBL.TypeIIDynamicSelection.QuadraticRadialHardy
