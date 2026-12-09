import HBL.TypeIIDynamicSelection.GaugedBubbleEnergySource
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Time-integrability of the radial energy forcing over the entire inner
region 0 < r < sqrt(s) for the phased quadratic-rate reference. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
namespace HBL.TypeIIDynamicSelection.GaugedBubbleCoreEnergy
open HBL.Modulation HBL.Modulation.Monopole GaugedBubbleCore GaugePhysical GaugedBubbleFarField
open GaugedBubbleEnergySource
open QuadraticPhaseProfile (k B)
open ConformalRadialPairing (W)

private theorem smooth_k : ContDiff ℝ (⊤:ℕ∞) k := by
  have hw : ContDiff ℝ (⊤:ℕ∞) W := by unfold W; fun_prop (disch := intro r; positivity)
  have hn (r : ℝ) : W r≠0 := by unfold W; positivity
  have eq : k = fun r => B r/W r := by
    funext r
    exact (eq_div_iff (hn r)).2 (mul_comm (k r) (W r))
  rw [eq]
  exact QuadraticPhaseProfile.phase_profile_smooth.div hw hn

private theorem equal_phase {r : ℝ} (hr : 0<r) : corePhase r=k r := by
  change (if r=0 then 0 else
    r^2/4-r*Real.arctan r+Real.log (1+r^2)+Real.arctan r/r-1) = _
  simp [k,hr.ne',dslope_of_ne _ hr.ne',slope_def_module,div_eq_mul_inv,mul_comm]

private theorem equal_velocity {r : ℝ} (hr : 0<r) : coreVelocity r=deriv k r := by
  have h : corePhase =ᶠ[𝓝 r] k := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using equal_phase hx
  rw [← h.deriv_eq,(core_phase_hasDerivAt hr).deriv]

private def A (r : ℝ) := bubble r*((2/3)*k r-(2/3)^2*((deriv k r)^2+r*deriv k r))

private theorem smooth_A : ContDiff ℝ (⊤:ℕ∞) A := by
  have hh := smooth_k
  have hd := (contDiff_infty_iff_deriv.mp hh).2
  have hw : ContDiff ℝ (⊤:ℕ∞) bubble := by unfold bubble; fun_prop (disch := intro r; positivity)
  unfold A
  fun_prop

private theorem equal_A {r : ℝ} (hr : 0<r) : coefficient (2/3) r=A r := by
  rw [coefficient,A,equal_phase hr,equal_velocity hr]

private theorem core_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {r s : ℝ}, 1≤s → 0<r → r^2≤s →
      s^2*‖deriv (phasedResidual (matchedPhase (2/3)) (2/3) s) r‖≤C := by
  obtain ⟨R,hR,bound⟩ := matching_gradient_bound
  have v := smooth_k.continuous_deriv (by simp)
  have c := smooth_A.continuous
  have d := smooth_A.continuous_deriv (by simp)
  let f := fun r : ℝ => |deriv k r| * |A r| + |deriv A r|
  have cf : Continuous f := (v.abs.mul c.abs).add d.abs
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max 2 L,lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _),?_⟩
  intro r s hs hr hrs
  by_cases h : R≤r
  · exact (bound h hrs).trans (le_max_left ..)
  have sp : 0<s := zero_lt_one.trans_le hs
  have near : coefficient (2/3) =ᶠ[𝓝 r] A := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using equal_A hx
  have ht : |(2/3)/s| ≤ 1 := by rw [abs_of_pos (by positivity),div_le_one sp]; linarith
  have hf : 0≤f r := by dsimp [f]; positivity
  have hp := hL r ⟨hr.le,(lt_of_not_ge h).le⟩
  rw [Real.norm_eq_abs,abs_of_nonneg hf] at hp
  apply (force_deriv_le (2/3) sp hr).trans
  rw [equal_velocity hr, equal_A hr,near.deriv_eq,abs_mul]
  calc
    _ ≤ 1*|deriv k r| * |A r| + |deriv A r| := by gcongr
    _ ≤ max 2 L := by simpa only [one_mul] using hp.trans (le_max_right 2 L)

def coreEnergy (s : ℝ) : ℝ :=
  Real.sqrt (∫ r in (0:ℝ)..Real.sqrt s, gradientDensity s r)

private theorem core_majorized :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℝ, 1≤s →
       IntervalIntegrable (gradientDensity s) volume 0 (Real.sqrt s) ∧
       coreEnergy s≤C*s^(-(5/4):ℝ) := by
  obtain ⟨C,cp,bound⟩ := core_bound
  refine ⟨C,cp,?_⟩
  intro s hs
  have sp := zero_lt_one.trans_le hs
  have order := Real.sqrt_nonneg s
  have bm (r : ℝ) (hr : r∈Icc (0:ℝ) (Real.sqrt s)) : gradientDensity s r ≤ C^2/s^3 := by
    rcases eq_or_lt_of_le hr.1 with h|hr0
    · subst r; simp [gradientDensity]; positivity
    have rs : r^2≤s := (Real.le_sqrt hr0.le sp.le).1 hr.2
    have g := bound hs hr0 rs
    let d := ‖deriv (phasedResidual (matchedPhase (2/3)) (2/3) s) r‖
    have gd : d≤C/s^2 := (le_div_iff₀ (sq_pos_of_pos sp)).2 (by simpa only [mul_comm] using g)
    change (r*d)^2≤_
    calc
      _ = r^2*d^2 := mul_pow _ _ _
      _ ≤ s*(C/s^2)^2 := mul_le_mul rs (pow_le_pow_left₀ (norm_nonneg _) gd 2)
        (sq_nonneg d) sp.le
      _ = _ := by field_simp
  have hi : IntervalIntegrable (gradientDensity s) volume 0 (Real.sqrt s) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le order]
    have hm : Measurable (gradientDensity s) := by unfold gradientDensity; fun_prop
    apply IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable (C^2/s^3)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤gradientDensity s r from sq_nonneg _)]
    exact bm r (Ioc_subset_Icc_self hr)
  refine ⟨hi,?_⟩
  have h := intervalIntegral.integral_mono_on order hi
    (g:=fun _ : ℝ => C^2/s^3) intervalIntegrable_const bm
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
  have hpow : Real.sqrt s/s^3 = (s^(-(5/4):ℝ))^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast s 3,← Real.rpow_sub sp,
      ← Real.rpow_natCast (s^(-(5/4):ℝ)) 2,← Real.rpow_mul sp.le]
    norm_num
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity,h.trans_eq (by rw [mul_pow,← hpow]; ring)⟩

private def profile (s r : ℝ) : ℂ :=
  unitPhase (((2/3)/max s 1)*k r)*((A r/(max s 1)^2:ℝ):ℂ)

private theorem profile_cont : Continuous (Function.uncurry profile) := by
  have h := smooth_k.continuous
  have ha := smooth_A.continuous
  unfold Function.uncurry profile unitPhase
  fun_prop (disch := intro p; positivity)

private theorem measurable_core : AEStronglyMeasurable coreEnergy (volume.restrict (Ioi (1:ℝ))) := by
  let f : ℝ×ℝ → ℝ := fun p => (p.2*‖deriv (profile p.1) p.2‖)^2
  have mf : Measurable f :=
    (measurable_snd.mul (measurable_deriv_with_param profile_cont).norm).pow_const 2
  let D : Set (ℝ×ℝ) := {p | 0<p.2 ∧ p.2≤Real.sqrt p.1}
  have ds : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (Real.continuous_sqrt.measurable.comp measurable_fst))
  have mb := Real.continuous_sqrt.measurable.comp
    ((mf.indicator ds).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  apply mb.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have sp : 0<s := zero_lt_one.trans hs
  change Real.sqrt (∫ x, D.indicator f (s,x)) =
    Real.sqrt (∫ x in (0:ℝ)..Real.sqrt s, gradientDensity s x)
  apply congrArg Real.sqrt
  rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg _), ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc (0:ℝ) (Real.sqrt s)
  · rw [indicator_of_mem (show (s,x)∈D from hx),indicator_of_mem hx]
    have eq : phasedResidual (matchedPhase (2/3)) (2/3) s =ᶠ[𝓝 x] profile s := by
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      have yy : 0<y := hy
      rw [force_value (2/3) sp yy,profile,max_eq_left hs.le,equal_A yy,matchedPhase,equal_phase yy]
    dsimp only [f,gradientDensity]
    rw [eq.deriv_eq]
  · rw [indicator_of_notMem (show (s,x)∉D from hx),indicator_of_notMem hx]

/-- Unconditional spacetime energy forcing bound on the full expanding
core, including the regular origin. -/
theorem full_core_integrable :
    IntegrableOn coreEnergy (Ioi (1:ℝ)) ∧
    ∃ C : ℝ, 0<C ∧ ∀ s : ℝ, 1≤s →
      IntervalIntegrable (gradientDensity s) volume 0 (Real.sqrt s) ∧
      coreEnergy s≤C*s^(-(5/4):ℝ) := by
  obtain ⟨C,hC,bound⟩ := core_majorized
  refine ⟨?_,C,hC,bound⟩
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/4:ℝ)< -1) zero_lt_one).const_mul C).mono'
    measurable_core
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤coreEnergy s from Real.sqrt_nonneg _)]
  exact (bound s hs.le).2

#print axioms full_core_integrable
end HBL.TypeIIDynamicSelection.GaugedBubbleCoreEnergy
