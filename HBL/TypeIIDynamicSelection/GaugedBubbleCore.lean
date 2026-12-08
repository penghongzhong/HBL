import HBL.TypeIIDynamicSelection.GaugePhysical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! A normalized explicit spatial phase removes the entire first-order
dilation of the 3D Hartree bubble. This identity is local to the core,
which allows a smooth phase cutoff at large radius. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GaugedBubbleCore
open HBL.Modulation HBL.Modulation.Monopole GaugePhysical

private def phaseFormula (r : ℝ) : ℝ := r^2/4-r*Real.arctan r+Real.log (1+r^2)+Real.arctan r/r-1

/-- The regular normalization at the origin, with the explicit
formula on the positive half-line. -/
def corePhase (r : ℝ) : ℝ := if r = 0 then 0 else phaseFormula r

def coreVelocity (r : ℝ) : ℝ := r/2-Real.arctan r+1/r-Real.arctan r/r^2

def acceleration (r : ℝ) : ℝ :=
  1/2-1/(1+r^2)-1/r^2-1/((1+r^2)*r^2)+2*Real.arctan r/r^3

private theorem one_sq (r : ℝ) : HasDerivAt (fun x : ℝ => 1+x^2) (2*r) r := by
  apply (((hasDerivAt_id' r).pow 2).const_add 1).congr_deriv
  norm_num

theorem core_phase_hasDerivAt {r : ℝ} (hr : 0<r) :
    HasDerivAt corePhase (coreVelocity r) r := by
  apply HasDerivAt.congr_of_eventuallyEq (f := phaseFormula)
  · have x := hasDerivAt_id' r
    have a := Real.hasDerivAt_arctan r
    have d : 0 < 1+r^2 := by positivity
    have l := (Real.hasDerivAt_log d.ne').comp r (one_sq r)
    apply ((((((x.pow 2).div_const 4).sub (x.mul a)).add l).add (a.div x hr.ne')).sub_const 1).congr_deriv
    dsimp [coreVelocity]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds hr] with y hy
    have hpos : (0:ℝ) < y := hy
    simp [corePhase,hpos.ne']

private theorem velocity_diff {r : ℝ} (hr : 0<r) : HasDerivAt coreVelocity (acceleration r) r := by
  have x := hasDerivAt_id' r
  have a := Real.hasDerivAt_arctan r
  apply ((((x.div_const 2).sub a).add ((hasDerivAt_const r (1:ℝ)).div x hr.ne')).sub
    (a.div (x.pow 2) (pow_ne_zero 2 hr.ne'))).congr_deriv
  dsimp [acceleration]
  field_simp
  ring

private theorem W_deriv (r : ℝ) :
    HasDerivAt bubble (-(r/(1+r^2))*bubble r) r := by
  have d : 0<1+r^2 := by positivity
  have ds : 0<Real.sqrt (1+r^2) := Real.sqrt_pos.mpr d
  have h := ((one_sq r).sqrt d.ne').inv ds.ne'
  apply h.congr_deriv
  dsimp [bubble]
  field_simp
  have he : r * (Real.sqrt (1+r^2))^2 = r*(1+r^2) := by rw [Real.sq_sqrt d.le]
  nlinarith only [he]

/-- The explicit phase solves precisely the imaginary first-order
equation at W, derived from the physical Laplacian. -/
theorem dilation_cancellation {r : ℝ} (hr : 0<r) :
    bubble r/2+r*deriv bubble r+2*coreVelocity r*deriv bubble r+
      (acceleration r+(2/r)*coreVelocity r)*bubble r=0 := by
  rw [(W_deriv r).deriv]
  unfold acceleration coreVelocity
  field_simp
  ring

private theorem scaled_phase_second (a : ℝ) {r : ℝ} (hr : 0<r) :
    HasDerivAt (deriv (fun x => a*corePhase x)) (a*acceleration r) r := by
  have h : deriv (fun x => a*corePhase x) =ᶠ[𝓝 r] (fun x => a*coreVelocity x) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using ((core_phase_hasDerivAt hy).const_mul a).deriv
  exact ((velocity_diff hr).const_mul a).congr_of_eventuallyEq h

private theorem dW_diff (r : ℝ) : DifferentiableAt ℝ (deriv bubble) r := by
  have h : deriv bubble = fun x => -(x/(1+x^2))*bubble x :=
    funext fun x => (W_deriv x).deriv
  rw [h]
  exact (((differentiableAt_id.div (one_sq r).differentiableAt (by positivity)).neg).mul
    (W_deriv r).differentiableAt :)

private def Wc (r : ℝ) : ℂ := (bubble r:ℝ)

private theorem wc_diff (r : ℝ) : DifferentiableAt ℝ Wc r :=
  (W_deriv r).ofReal_comp.differentiableAt

private theorem wc_second (r : ℝ) : DifferentiableAt ℝ (deriv Wc) r := by
  have h : deriv Wc = fun x => ((-(x/(1+x^2))*bubble x:ℝ):ℂ) := by
    funext x
    exact (W_deriv x).ofReal_comp.deriv
  rw [h]
  have hb := (W_deriv r).differentiableAt
  have hden : (1:ℝ)+r^2 ≠ 0 := by positivity
  exact (Complex.ofRealCLM.differentiableAt.comp r
    (((differentiableAt_id.div (one_sq r).differentiableAt hden).neg).mul hb) :)

private theorem Wc_static {r : ℝ} (hr : 0<r) :
    complexRadialLaplacian Wc r + complexRadialHartreeNonlinearity Wc r = 0 := by
  have H := congrArg (fun x : ℝ => (x:ℂ)) (bubble_radialHartree_stationary hr)
  change complexRadialLaplacian (fun x => (bubble x : ℂ)) r + complexRadialHartreeNonlinearity (fun x => (bubble x : ℂ)) r = 0
  have h2 := dW_diff r
  rw [complexRadialLaplacian_ofReal bubble (fun x _ => (W_deriv x).differentiableAt) hr h2,
      complexRadialHartreeNonlinearity_ofReal]
  simpa using H

/-- The original nonlocal PDE on the phased bubble has an exact real
quadratic residual in the rotating frame. No higher term is discarded. -/
theorem gauged_bubble_residual (b : ℝ → ℝ) {s r db : ℝ} (hr : 0<r)
    (hb : HasDerivAt b db s) :
    complexRadialRenormalizedResidual
      (fun t x => unitPhase (b t*corePhase x)*(bubble x:ℝ)) (b s) 0 s r =
    unitPhase (b s*corePhase r) *
      ((-bubble r*(db*corePhase r+(b s)^2*((coreVelocity r)^2+r*coreVelocity r)):ℝ):ℂ) := by
  have hg := full_residual_spatial_phase (fun t x => b t*corePhase x) (fun _ x => Wc x)
    (b s) 0 s r hr (hb.mul_const _).differentiableAt (differentiableAt_const (Wc r))
    (fun _ hx => ((core_phase_hasDerivAt hx).const_mul _).differentiableAt)
    (fun x _ => wc_diff x) (scaled_phase_second (b s) hr).differentiableAt (wc_second r)
  have hzero := Wc_static hr
  have hd := congrArg (fun x : ℝ => (x:ℂ)) (dilation_cancellation hr)
  have hwr : deriv Wc r = ((deriv bubble r:ℝ):ℂ) :=
    (W_deriv r).differentiableAt.hasDerivAt.ofReal_comp.deriv
  rw [((core_phase_hasDerivAt hr).const_mul (b s)).deriv,(scaled_phase_second (b s) hr).deriv,
    (hb.mul_const _).deriv] at hg
  rw [show (fun t x => unitPhase (b t * corePhase x) * (bubble x : ℂ)) =
      fun t x => unitPhase (b t * corePhase x) * Wc x from rfl,hg]
  unfold complexRadialRenormalizedResidual complexRadialDilation
  rw [deriv_const,hwr]
  dsimp only [Wc]
  change complexRadialLaplacian (fun x => (bubble x : ℂ)) r + complexRadialHartreeNonlinearity (fun x => (bubble x : ℂ)) r = 0 at hzero
  push_cast at hd ⊢
  apply congrArg (fun z : ℂ => unitPhase (b s*corePhase r)*z)
  linear_combination hzero + Complex.I * (b s : ℂ) * hd

/-- Spatial cutoffs of the phase preserve the identity in the core. Even
the nonlocal part is unchanged there since the pointwise modulus outside
the core stays the actual bubble. -/
theorem cutoff_core_residual (b : ℝ → ℝ) (P : ℝ → ℝ → ℝ) {s r db : ℝ}
    (hr : 0<r) (hb : HasDerivAt b db s)
    (ht : (fun t => P t r) =ᶠ[𝓝 s] (fun t => b t*corePhase r))
    (hx : P s =ᶠ[𝓝 r] (fun x => b s*corePhase x)) :
    complexRadialRenormalizedResidual
      (fun t x => unitPhase (P t x)*(bubble x:ℝ)) (b s) 0 s r =
    unitPhase (b s*corePhase r) *
      ((-bubble r*(db*corePhase r+(b s)^2*((coreVelocity r)^2+r*coreVelocity r)):ℝ):ℂ) := by
  rw [← gauged_bubble_residual b hr hb]
  have hv : (fun y => unitPhase (P s y)*(bubble y:ℂ)) =ᶠ[𝓝 r]
      (fun y => unitPhase (b s*corePhase y)*(bubble y:ℂ)) := by
    filter_upwards [hx] with y hy using by rw [hy]
  have hs : (fun t => unitPhase (P t r)*(bubble r:ℂ)) =ᶠ[𝓝 s]
      (fun t => unitPhase (b t*corePhase r)*(bubble r:ℂ)) := by
    filter_upwards [ht] with t hq using by rw [hq]
  have hm (q : ℝ) : ‖unitPhase q‖ = 1 := by simp [unitPhase,Complex.norm_exp]
  have hN (q : ℝ → ℝ) := spatial_unit_nonlinearity (fun y => unitPhase (q y))
    (fun y => (bubble y:ℂ)) (fun y => hm (q y)) r
  have a := hx.eq_of_nhds
  change P s r = b s*corePhase r at a
  unfold complexRadialRenormalizedResidual complexRadialLaplacian complexRadialDilation
  rw [hs.deriv_eq,hv.deriv_eq,hv.deriv.deriv_eq,hN (P s),hN (fun y => b s*corePhase y)]
  dsimp only
  rw [a]

/-- The frozen power clock gives an exact scaled core error on each
positive radius, with arbitrary time-dependent phase cutoff in the exterior. -/
theorem inverse_time_core_residual (β s r : ℝ) (P : ℝ → ℝ → ℝ) (hs : 0<s) (hr : 0<r)
    (ht : (fun t => P t r) =ᶠ[𝓝 s] (fun t => (β/t)*corePhase r))
    (hx : P s =ᶠ[𝓝 r] (fun x => (β/s)*corePhase x)) :
    s^2 * ‖complexRadialRenormalizedResidual
      (fun t x => unitPhase (P t x)*(bubble x:ℝ)) (β/s) 0 s r‖ =
      |bubble r*(β*corePhase r-β^2*((coreVelocity r)^2+r*coreVelocity r))| := by
  have hb : HasDerivAt (fun t : ℝ => β/t) (-β/s^2) s := by
    apply ((hasDerivAt_const s β).div (hasDerivAt_id' s) hs.ne').congr_deriv
    ring
  rw [cutoff_core_residual _ P hr hb ht hx,norm_mul]
  have hn : ‖unitPhase ((β/s)*corePhase r)‖ = 1 := by simp [unitPhase,Complex.norm_exp]
  rw [hn,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have pull (a : ℝ) : s^2*|a| = |s^2*a| := by rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
  rw [pull]
  apply congrArg abs
  field_simp
  ring

#print axioms cutoff_core_residual
#print axioms inverse_time_core_residual
#print axioms core_phase_hasDerivAt
#print axioms dilation_cancellation
#print axioms gauged_bubble_residual
end HBL.TypeIIDynamicSelection.GaugedBubbleCore
