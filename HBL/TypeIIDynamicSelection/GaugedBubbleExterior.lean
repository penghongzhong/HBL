import HBL.TypeIIDynamicSelection.GaugedBubbleShell
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
namespace HBL.TypeIIDynamicSelection.GaugedBubbleExterior
open HBL.Modulation HBL.Modulation.Monopole GaugePhysical GaugedBubbleCore GaugedBubbleFarField
open ParabolicShellCalculus GaugedBubbleShell GaugedBubbleEnergySource

private def bare (r : ℝ) : ℂ := (bubble r:ℂ)

private theorem static_eq {r : ℝ} (hr : 0<r) :
    complexRadialLaplacian bare r+complexRadialHartreeNonlinearity bare r=0 := by
  have hd := (contDiff_infty_iff_deriv.mp bubble_contDiff_infty).1
  have hdd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp bubble_contDiff_infty).2).1
  unfold bare
  rw [complexRadialLaplacian_ofReal bubble (fun x _ => hd x) hr (hdd r),
    complexRadialHartreeNonlinearity_ofReal]
  exact_mod_cast bubble_radialHartree_stationary hr

private theorem outer_value {s r : ℝ} (hs : 0<s) (ho : 2<a s*r) :
    residual s r=Complex.I*((2/3)/s:ℝ)*(dilationGenerator bubble r:ℝ) := by
  have ap : 0<a s := by unfold a; positivity
  have rp : 0<r := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos ap.le h]
  have zero (s r : ℝ) (h : 2≤a s*r) : field s r=bare r := by
    simp [field,phase,cut_outer h,unitPhase,bare]
  have ht : (fun t => field t r)=ᶠ[𝓝 s] (fun _ => bare r) := by
    filter_upwards [((a_cont hs).mul continuousAt_const).eventually (gt_mem_nhds ho)]
      with t ht using zero t r ht.le
  have hx : field s=ᶠ[𝓝 r] bare := by
    filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds ho)]
      with x hx using zero s x hx.le
  have hn : complexRadialHartreeNonlinearity (field s) r=complexRadialHartreeNonlinearity bare r := by
    have mag (x : ℝ) : ‖field s x‖=‖bare x‖ := by simp [field,bare,unitPhase,norm_mul,Complex.norm_exp]
    simp only [complexRadialHartreeNonlinearity,mag,zero s r ho.le]
  change complexRadialRenormalizedResidual field ((2/3)/s) 0 s r=_
  rw [complexRadialRenormalizedResidual,ht.deriv_eq,deriv_const,complexRadialLaplacian,
    complexRadialDilation,hx.deriv_eq,hx.deriv.deriv_eq,hx.eq_of_nhds,hn]
  have hd := (contDiff_infty_iff_deriv.mp bubble_contDiff_infty).1 r
  have st := static_eq rp
  have dl := complexRadialDilation_ofReal (u:=bubble) hd
  change bare r/2+(r:ℂ)*deriv bare r=(dilationGenerator bubble r:ℂ) at dl
  rw [dl]
  unfold complexRadialLaplacian at st
  push_cast
  linear_combination st

private theorem bubble_jet (r : ℝ) :
    HasDerivAt bubble (-(r/(1+r^2))*bubble r) r := by
  have d : 0<1+r^2 := by positivity
  have ds : 0<Real.sqrt (1+r^2) := Real.sqrt_pos.mpr d
  have hj : HasDerivAt (fun x : ℝ => 1+x^2) (2*r) r := by
    convert ((hasDerivAt_id' r).pow 2).const_add 1 using 1
    norm_num
  have h := (hj.sqrt d.ne').inv ds.ne'
  apply h.congr_deriv
  dsimp [bubble]
  field_simp
  nlinarith only [congrArg (fun x : ℝ => r*x) (Real.sq_sqrt d.le)]

private theorem dilation_jet (r : ℝ) :
    HasDerivAt (dilationGenerator bubble) (r*(r^2-5)/(2*(1+r^2))*bubble r^3) r := by
  have hh : dilationGenerator bubble = fun x => (1-x^2)*bubble x^3/2 := by
    funext x
    rw [dilationGenerator_bubble_closed,bubble]
    ring
  rw [hh]
  apply ((((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul
    ((bubble_jet r).pow 3)).div_const 2).congr_deriv
  dsimp
  field_simp
  ring

theorem outer_gradient {s r : ℝ} (hs : 0<s) (ho : 2<a s*r) :
    ‖deriv (residual s) r‖ ≤ 2/(s*r^2) := by
  have ap : 0<a s := by unfold a; positivity
  have rp : 0<r := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos ap.le h]
  have hn : residual s=ᶠ[𝓝 r] (fun x =>
      Complex.I*((2/3)/s:ℝ)*(dilationGenerator bubble x:ℝ)) := by
    filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds ho)]
      with x hx using outer_value hs hx
  rw [hn.deriv_eq,((dilation_jet r).ofReal_comp.const_mul (Complex.I*((2/3)/s:ℝ))).deriv]
  have wb : 0<bubble r := by unfold bubble; positivity
  have unit : r*bubble r≤1 := by
    simpa only [Real.sin_arctan,bubble,div_eq_mul_inv] using Real.sin_le_one (Real.arctan r)
  have cube := pow_le_one₀ (mul_nonneg rp.le wb.le) unit (n:=3)
  have coef : |r^2-5|≤5*(1+r^2) := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg r]
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_div,abs_of_pos rp,abs_of_pos wb,abs_of_pos hs,abs_pow,abs_of_pos (by positivity : 0<(1+r^2))]
  norm_num
  apply (le_div_iff₀ (mul_pos hs (sq_pos_of_pos rp))).2
  have hh : |r^2-5|/(1+r^2)≤5 := (div_le_iff₀ (by positivity)).2 coef
  have H := mul_le_mul hh cube (by positivity : 0≤(r*bubble r)^3) (by norm_num : 0≤(5:ℝ))
  have hpos : 0<1+r^2 := by positivity
  field_simp at H ⊢
  nlinarith only [H, hpos]

/-- On the open core all time and space derivatives of the residual at a
fixed positive radius agree with the original untruncated reference. -/
theorem inner_derivative {s r : ℝ} (hs : 0<s) (hr : 0<r) (hi : a s*r<1) :
    deriv (residual s) r=deriv (phasedResidual (matchedPhase (2/3)) (2/3) s) r := by
  have eq (x : ℝ) (xp : 0<x) (h : a s*x<1) :
      residual s x=phasedResidual (matchedPhase (2/3)) (2/3) s x := by
    have tp : (fun t => phase t x)=ᶠ[𝓝 s] (fun t => ((2/3)/t)*corePhase x) := by
      filter_upwards [((a_cont hs).mul continuousAt_const).eventually (lt_mem_nhds h)] with t ht
      simp [phase,cut_inner ht.le]
    have sp : phase s=ᶠ[𝓝 x] (fun y => ((2/3)/s)*corePhase y) := by
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds h)] with y hy
      simp [phase,cut_inner hy.le]
    have hb : HasDerivAt (fun t : ℝ => (2/3)/t) (-(2/3)/s^2) s := by
      apply ((hasDerivAt_const s (2/3:ℝ)).div (hasDerivAt_id' s) hs.ne').congr_deriv
      ring
    exact (cutoff_core_residual _ phase xp hb tp sp).trans (gauged_bubble_residual _ xp hb).symm
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioi_mem_nhds hr,(continuous_const.mul continuous_id).continuousAt.eventually
    (lt_mem_nhds hi)] with x xp hx using eq x xp hx

#print axioms outer_gradient
#print axioms inner_derivative
end HBL.TypeIIDynamicSelection.GaugedBubbleExterior
