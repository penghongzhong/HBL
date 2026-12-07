import HBL.V7.DotItem16.Item16PositiveMajorant
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace HBL.V7.Item16Reuse
open HBL.Modulation.AffineTail

def scaledPositiveDensity (r u : ℝ) : ℝ :=
  (r^2*u/(1+(r*u)^2)) * hartreeRadialLog 1 u

def limitingLogDensity (u : ℝ) : ℝ :=
  hartreeRadialLog 1 u / u

theorem scaledPositiveDensity_identity (r u : ℝ) (hr : 0 < r) :
    scaledPositiveDensity r u = r * positiveMajorantDensity r (r*u) := by
  unfold scaledPositiveDensity positiveMajorantDensity
  rw [radialLog_on_dilate r r u hr, div_self hr.ne']
  ring_nf

theorem scaledPositiveDensity_integrable_exact (r : ℝ) (hr : 0 < r) :
    IntegrableOn (scaledPositiveDensity r) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), scaledPositiveDensity r u) = Real.pi * Real.arctan r := by
  obtain ⟨hInt,hEq⟩ := positiveMajorant_exact_integrable r hr
  have h := (integrableOn_Ioi_comp_mul_left_iff (positiveMajorantDensity r) 0 hr).2 (by simpa using hInt)
  constructor
  · apply (h.const_mul r).congr
    filter_upwards with u
    exact (scaledPositiveDensity_identity r u hr).symm
  · simp_rw [scaledPositiveDensity_identity r _ hr]
    rw [integral_const_mul, ← smul_eq_mul, integral_comp_mul_left_Ioi' _ _ hr, mul_zero, hEq]

private theorem rationalWeight_formula (r u : ℝ) (hu : 0 < u) :
    r^2*u/(1+(r*u)^2) = (1-(1+(r*u)^2)⁻¹)/u := by
  have hh : 1+(r*u)^2 ≠ 0 := by positivity
  field_simp
  ring

theorem scaledPositiveDensity_mono (u : ℝ) (hu : 0 < u) :
    Monotone (fun n : ℕ => ENNReal.ofReal (scaledPositiveDensity ((n:ℝ)+1) u)) := by
  intro n m h
  have hnm : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
  have hl := hartreeRadialLog_nonneg 1 u zero_lt_one hu
  change ENNReal.ofReal (scaledPositiveDensity ((n:ℝ)+1) u) ≤
    ENNReal.ofReal (scaledPositiveDensity ((m:ℝ)+1) u)
  unfold scaledPositiveDensity
  rw [rationalWeight_formula ((n:ℝ)+1) u hu,rationalWeight_formula ((m:ℝ)+1) u hu]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hl
  apply div_le_div_of_nonneg_right _ hu.le
  apply sub_le_sub_left
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  apply add_le_add_right
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)+1 ≤ (m:ℝ)+1) hu.le

theorem scaledPositiveDensity_tendsto (u : ℝ) (hu : 0 < u) :
    Tendsto (fun r : ℝ => scaledPositiveDensity r u) atTop (𝓝 (limitingLogDensity u)) := by
  have hTop : Tendsto (fun r : ℝ => 1+(r*u)^2) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (max 1 c / u)] with r hr
    have hr' : max 1 c ≤ r*u := (div_le_iff₀ hu).1 hr
    have h1 := (le_max_left (1:ℝ) c).trans hr'
    have h2 := (le_max_right (1:ℝ) c).trans hr'
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ r*u by linarith)]
  have hi : Tendsto (fun r : ℝ => (1+(r*u)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hTop
  have hh := (((tendsto_const_nhds (x := (1:ℝ))).sub hi).div_const u).mul_const (hartreeRadialLog 1 u)
  have H : (fun r : ℝ => scaledPositiveDensity r u) =
      (fun r : ℝ => ((1-(1+(r*u)^2)⁻¹)/u)*hartreeRadialLog 1 u) := by
    funext r
    exact congrArg (fun a => a*hartreeRadialLog 1 u) (rationalWeight_formula r u hu)
  rw [H]
  simpa only [Pi.mul_apply, Function.comp_apply, sub_zero, limitingLogDensity,
    one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hh

/-- Monotone dilation of the exact majorant evaluates the universal log
density without a separate Basel-sum or external Riesz identity. -/
theorem limitingLogDensity_exact :
    IntegrableOn limitingLogDensity (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), limitingLogDensity u) = Real.pi^2/2 := by
  let f (n : ℕ) (u : ℝ) := ENNReal.ofReal (scaledPositiveDensity ((n:ℝ)+1) u)
  let μ := volume.restrict (Ioi (0:ℝ))
  have hmeas (n : ℕ) : Measurable (f n) := by
    unfold f scaledPositiveDensity hartreeRadialLog
    fun_prop
  have hnon (n : ℕ) : 0 ≤ᵐ[μ] scaledPositiveDensity ((n:ℝ)+1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    have hl := hartreeRadialLog_nonneg 1 u zero_lt_one hu
    unfold scaledPositiveDensity
    positivity
  have hF (n : ℕ) : (∫⁻ u, f n u ∂μ) = ENNReal.ofReal (Real.pi * Real.arctan ((n:ℝ)+1)) := by
    obtain ⟨hI,hE⟩ := scaledPositiveDensity_integrable_exact ((n:ℝ)+1) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (hnon n), hE]
  have hR : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by simp)
    exact tendsto_natCast_atTop_atTop
  have hP : (fun u => ⨆ n, f n u) =ᵐ[μ] (fun u => ENNReal.ofReal (limitingLogDensity u)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hL := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((scaledPositiveDensity_tendsto u hu).comp hR)
    exact tendsto_nhds_unique (tendsto_atTop_iSup (scaledPositiveDensity_mono u hu)) hL
  have hE : (∫⁻ u, ENNReal.ofReal (limitingLogDensity u) ∂μ) =
      ENNReal.ofReal (Real.pi^2/2) := by
    rw [← lintegral_congr_ae hP, lintegral_iSup_ae hmeas]
    · simp_rw [hF]
      have ht := (tendsto_nhds_of_tendsto_nhdsWithin (Real.tendsto_arctan_atTop.comp hR)).const_mul Real.pi
      have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
      have hmono : Monotone (fun n : ℕ => ENNReal.ofReal (Real.pi * Real.arctan ((n:ℝ)+1))) := by
        intro a b hab
        change ENNReal.ofReal (Real.pi * Real.arctan ((a:ℝ)+1)) ≤
          ENNReal.ofReal (Real.pi * Real.arctan ((b:ℝ)+1))
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_left (Real.arctan_mono ?_) Real.pi_pos.le
        have hc : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
        linarith
      convert tendsto_nhds_unique (tendsto_atTop_iSup hmono) ht' using 2; ring
    · intro n
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact scaledPositiveDensity_mono u hu (Nat.le_succ n)
  have hp : 0 ≤ᵐ[μ] limitingLogDensity := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact div_nonneg (hartreeRadialLog_nonneg 1 u zero_lt_one hu) hu.le
  have hm : Measurable limitingLogDensity := by
    unfold limitingLogDensity hartreeRadialLog
    fun_prop
  have hi : IntegrableOn limitingLogDensity (Ioi 0) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ u, ‖limitingLogDensity u‖ₑ ∂μ) < ∞
    have hEq : (fun u => ‖limitingLogDensity u‖ₑ) =ᵐ[μ] fun u => ENNReal.ofReal (limitingLogDensity u) := by
      filter_upwards [hp] with u hu
      rw [← ofReal_norm, Real.norm_of_nonneg hu]
    rw [lintegral_congr_ae hEq, hE]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hi hp
  rw [hE] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hp) (by positivity)).1 h

#print axioms limitingLogDensity_exact
end HBL.V7.Item16Reuse
