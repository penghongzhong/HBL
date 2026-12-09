import HBL.TypeIIDynamicSelection.GaugedBubbleCore
import HBL.TypeIIDynamicSelection.QuadraticPhaseProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Sharp far-field size of the residual of the explicitly phased Hartree
ground state.  The length law (T-t)^2 corresponds to β = 2/3. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace HBL.TypeIIDynamicSelection.GaugedBubbleFarField
open HBL.Modulation HBL.Modulation.Monopole GaugedBubbleCore GaugePhysical
open QuadraticPhaseProfile (J B k)
open ConformalRadialPairing (W)

def coefficient (β r : ℝ) : ℝ :=
  bubble r * (β*corePhase r-β^2*((coreVelocity r)^2+r*coreVelocity r))

def phasedResidual (P : ℝ → ℝ → ℝ) (β s r : ℝ) : ℂ :=
  complexRadialRenormalizedResidual
    (fun t x => unitPhase (P t x)*(bubble x:ℝ)) (β/s) 0 s r

private theorem phase_eq {r : ℝ} (hr : 0<r) : corePhase r = k r := by
  change (if r=0 then 0 else
    r^2/4-r*Real.arctan r+Real.log (1+r^2)+Real.arctan r/r-1) = _
  simp [k,hr.ne',dslope_of_ne _ hr.ne',slope_def_module,div_eq_mul_inv,mul_comm]

private theorem scaled_phase_limit :
    Tendsto (fun r : ℝ => bubble r * corePhase r / r) atTop (𝓝 (1/4)) := by
  have h := QuadraticPhaseProfile.phase_tail.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have a : Tendsto (fun r : ℝ => J r * r⁻¹ + 1/4) atTop (𝓝 (1/4)) := by
    simpa only [mul_zero,zero_add] using h.add_const (1/4)
  apply a.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [phase_eq hr]
  change (bubble r*k r-r/4)*r⁻¹+1/4=bubble r*k r/r
  field_simp
  ring

theorem velocity_limit :
    Tendsto (fun r : ℝ => coreVelocity r / r) atTop (𝓝 (1/2)) := by
  have a := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have z := tendsto_inv_atTop_zero (𝕜:=ℝ)
  have h := (((tendsto_const_nhds (x:=(1/2:ℝ)) (f:=atTop)).sub (a.mul z)).add (z.pow 2)).sub
    (a.mul (z.pow 3))
  apply (show Tendsto _ atTop (𝓝 (1/2:ℝ)) from by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  unfold coreVelocity
  field_simp

/-- Signed residual coefficient. The zero of its leading far-field term
at β = 1/3 is distinct from the target coefficient β = 2/3. -/
theorem coefficient_limit (β : ℝ) :
    Tendsto (fun r : ℝ => coefficient β r/r) atTop (𝓝 (β*(1-3*β)/4)) := by
  have a := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have u : Tendsto (fun r : ℝ => r*bubble r) atTop (𝓝 1) := by
    have h := Real.continuous_sin.continuousAt.tendsto.comp a
    rw [Real.sin_pi_div_two] at h
    simpa only [Function.comp_def,Real.sin_arctan,bubble,div_eq_mul_inv] using h
  have h := (scaled_phase_limit.const_mul β).sub
    ((u.mul ((velocity_limit.pow 2).add velocity_limit)).const_mul (β^2))
  convert h.congr' (f₂:=fun r : ℝ => coefficient β r/r) (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    dsimp only [coefficient]
    field_simp) using 2
  ring

/-- A universal radius works simultaneously for every positive time and
every exterior phase continuation agreeing to the relevant jets there. -/
theorem quadratic_pointwise_band :
    ∃ R : ℝ, 0<R ∧ ∀ (r s : ℝ) (P : ℝ → ℝ → ℝ), R≤r → 0<s →
      ((fun t => P t r) =ᶠ[𝓝 s] (fun t => ((2/3)/t)*corePhase r)) →
      (P s =ᶠ[𝓝 r] (fun x => ((2/3)/s)*corePhase x)) →
      r/12 ≤ s^2*‖phasedResidual P (2/3) s r‖ ∧
        s^2*‖phasedResidual P (2/3) s r‖ ≤ r/4 := by
  have h := (coefficient_limit (2/3)).abs
  norm_num at h
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (((tendsto_order.1 h).1 (1/12) (by norm_num)).and
      ((tendsto_order.1 h).2 (1/4) (by norm_num)))
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r s P hr hs ht hx
  have rp : 0<r := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hr)
  have hh := hR r ((le_max_left _ _).trans hr)
  change 1/12 < |coefficient (2/3) r/r| ∧ |coefficient (2/3) r/r| < 1/4 at hh
  rw [abs_div,abs_of_pos rp] at hh
  rw [show s^2*‖phasedResidual P (2/3) s r‖=|coefficient (2/3) r| from
    inverse_time_core_residual (2/3) s r P hs rp ht hx]
  constructor <;> linarith [(lt_div_iff₀ rp).1 hh.1,(div_lt_iff₀ rp).1 hh.2]

private theorem coeff_cont (β : ℝ) {r : ℝ} (hr : 0<r) :
    ContinuousAt (coefficient β) r := by
  have hp := (core_phase_hasDerivAt hr).continuousAt
  have hv : ContinuousAt coreVelocity r := by
    unfold coreVelocity
    fun_prop (disch := positivity)
  have hw : ContinuousAt bubble r := by
    unfold bubble
    fun_prop (disch := positivity)
  unfold coefficient
  fun_prop

/-- Three-dimensional radial squared L² norm over a dyadic annulus
(with unit angular measure), multiplied by the fourth power of time. -/
def scaledAnnularSquare (P : ℝ → ℝ → ℝ) (β s L : ℝ) : ℝ :=
  ∫ r in L..2*L, (r*(s^2*‖phasedResidual P β s r‖))^2

/-- The L² size of the explicit residual on an expanding annulus is
comparable to L^(5/2)/s² with absolute constants. The exterior phase
can depend arbitrarily on time away from the annulus. -/
theorem quadratic_annular_residual :
    ∃ R : ℝ, 0<R ∧ ∀ (L s : ℝ) (P : ℝ → ℝ → ℝ), R≤L → 0<s →
      (∀ r ∈ Icc L (2*L),
        ((fun t => P t r) =ᶠ[𝓝 s] (fun t => ((2/3)/t)*corePhase r)) ∧
        (P s =ᶠ[𝓝 r] (fun x => ((2/3)/s)*corePhase x))) →
      L^5/144 ≤ scaledAnnularSquare P (2/3) s L ∧
        scaledAnnularSquare P (2/3) s L ≤ L^5 := by
  obtain ⟨R,Rpos,band⟩ := quadratic_pointwise_band
  refine ⟨R,Rpos,?_⟩
  intro L s P hL hs agree
  have lp := Rpos.trans_le hL
  have order : L≤2*L := by linarith
  let f := fun r : ℝ => (r*|coefficient (2/3) r|)^2
  have hi : IntervalIntegrable f volume L (2*L) := by
    apply ContinuousOn.intervalIntegrable_of_Icc order
    intro r hr
    exact ((continuousAt_id.mul (coeff_cont (2/3) (lp.trans_le hr.1)).abs).pow 2).continuousWithinAt
  have he (r : ℝ) (hr : r∈Icc L (2*L)) :
      s^2*‖phasedResidual P (2/3) s r‖=|coefficient (2/3) r| :=
    inverse_time_core_residual (2/3) s r P hs (lp.trans_le hr.1) (agree r hr).1 (agree r hr).2
  have replacement : scaledAnnularSquare P (2/3) s L = ∫ r in L..2*L, f r := by
    unfold scaledAnnularSquare
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le order] at hr
    dsimp only [f]
    rw [he r hr]
  have bounds (r : ℝ) (hr : r∈Icc L (2*L)) :
      (L^2/12)^2 ≤ f r ∧ f r ≤ (L^2)^2 := by
    obtain ⟨a,b⟩ := band r s P (hL.trans hr.1) hs (agree r hr).1 (agree r hr).2
    rw [he r hr] at a b
    have rp : 0<r := lp.trans_le hr.1
    have rlo : L^2≤r^2 := by gcongr; exact hr.1
    have rhi : r^2≤(2*L)^2 := by gcongr; exact hr.2
    constructor
    · apply pow_le_pow_left₀ (by positivity : 0≤L^2/12)
      nlinarith [mul_le_mul_of_nonneg_left a rp.le]
    · apply pow_le_pow_left₀ (mul_nonneg rp.le (abs_nonneg _))
      nlinarith [mul_le_mul_of_nonneg_left b rp.le]
  have low := intervalIntegral.integral_mono_on order
    (f:=fun _ : ℝ => (L^2/12)^2) intervalIntegrable_const hi (fun r hr => (bounds r hr).1)
  have high := intervalIntegral.integral_mono_on order
    (g:=fun _ : ℝ => (L^2)^2) hi intervalIntegrable_const (fun r hr => (bounds r hr).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at low high
  rw [replacement]
  constructor <;> linarith only [low,high]

#print axioms quadratic_annular_residual
#print axioms coefficient_limit
#print axioms quadratic_pointwise_band
end HBL.TypeIIDynamicSelection.GaugedBubbleFarField
