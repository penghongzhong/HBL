import HBL.TypeIIDynamicSelection.ConformalRadialPairing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The regular first imaginary profile of the radial quadratic-scale construction. -/
noncomputable section
open Filter Set
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticPhaseProfile
open ConformalRadialPairing (W Z)

def k (r : ℝ) := r^2/4-r*Real.arctan r+Real.log (1+r^2)+dslope Real.arctan 0 r-1
def B (r : ℝ) := W r*k r
def J (r : ℝ) := B r-r/4
private def dk (r : ℝ) := r/2+1/r-(1+1/r^2)*Real.arctan r
private def ddk (r : ℝ) := 1/2-2/r^2+2*Real.arctan r/r^3
private def dW (r : ℝ) := -r*W r^3
private theorem wnorm (r : ℝ) : W r^2*(1+r^2)=1 := by
  unfold W
  rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
private theorem wj (r : ℝ) : HasDerivAt W (dW r) r := by
  have hp : 0<1+r^2 := by positivity
  have hj := ((((hasDerivAt_id r).pow 2).const_add 1).sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  apply hj.congr_deriv
  unfold dW W
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,id_eq,mul_one]
  ring
private theorem wj' (r : ℝ) : HasDerivAt dW (-W r^3+3*r^2*W r^5) r := by
  apply ((hasDerivAt_id r).neg.mul ((wj r).pow 3)).congr_deriv
  dsimp [dW]; ring

private theorem quotient {r : ℝ} (hr : r≠0) : dslope Real.arctan 0 r = Real.arctan r / r := by
  simp [dslope_of_ne _ hr,slope_def_module,div_eq_mul_inv,mul_comm]

private theorem kj {r : ℝ} (hr : r≠0) : HasDerivAt k (dk r) r := by
  have jt := Real.hasDerivAt_arctan r
  have hj := (((((hasDerivAt_id r).pow 2).div_const 4).sub ((hasDerivAt_id r).mul jt)).add
    ((((hasDerivAt_id r).pow 2).const_add 1).log (by dsimp; positivity))).add (jt.div (hasDerivAt_id r) hr)
  apply (hj.sub_const 1).congr_of_eventuallyEq (f₁:=k) (by
    filter_upwards [eventually_ne_nhds hr] with x hx
    simp [k,quotient hx])
    |>.congr_deriv
  dsimp [dk]
  field_simp
  ring

private theorem kj' {r : ℝ} (hr : r≠0) : HasDerivAt dk (ddk r) r := by
  have d := (((hasDerivAt_id r).div_const 2).add ((hasDerivAt_const r 1).div (hasDerivAt_id r) hr)).sub
    ((((hasDerivAt_const r 1).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr)).const_add 1).mul (Real.hasDerivAt_arctan r))
  apply d.congr_deriv
  dsimp [ddk]
  field_simp
  ring

theorem profile_origin : B 0=0 ∧ Continuous B := by
  constructor
  · simp [B,k,Real.deriv_arctan]
  · have h : Continuous (dslope Real.arctan 0) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · exact continuousAt_dslope_same.mpr (Real.differentiableAt_arctan _)
      · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_arctan.continuousAt
    apply (continuous_iff_continuousAt.mpr (fun r => (wj r).continuousAt)).mul
    unfold k
    fun_prop (disch := intro x; positivity)

private def dB (r : ℝ) := dW r*k r+W r*dk r
private theorem bj {r : ℝ} (hr : r≠0) : HasDerivAt B (dB r) r := (wj r).mul (kj hr)

/-- Exact imaginary elliptic row. The source is the closed formula for the
scale generator of the Hartree bubble. -/
theorem phase_row {r : ℝ} (hr : 0<r) :
    deriv (deriv B) r+(2/r)*deriv B r+3*W r^4*B r = -Z r := by
  have jj := ((wj' r).mul (kj hr.ne')).add ((wj r).mul (kj' hr.ne'))
  have e : deriv B =ᶠ[𝓝 r] dB := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using (bj (show 0<y from hy).ne').deriv
  have eq (r : ℝ) : Z r = (1-r^2)/2*W r^3 := by unfold Z W; ring
  rw [e.deriv_eq,show deriv dB r = _ from jj.deriv,(bj hr.ne').deriv,eq]
  have w := wnorm r
  have hstat : -W r^3+3*r^2*W r^5+(2/r)*dW r+3*W r^5=0 := by
    dsimp [dW]
    field_simp
    linear_combination 3*W r^3*w
  have htransport : ddk r+2/(r*(1+r^2))*dk r=(r^2-1)/(2*(1+r^2)) := by
    dsimp [dk,ddk]
    field_simp
    ring
  have hcross : 2*dW r+(2/r)*W r=2/(r*(1+r^2))*W r := by
    dsimp [dW]
    field_simp
    linear_combination -r^2*W r*w
  have hz : W r*((r^2-1)/(2*(1+r^2))) = -((1-r^2)/2*W r^3) := by
    field_simp
    linear_combination (1-r^2)*W r*w
  dsimp only [B,dB,Pi.mul_apply,Pi.add_apply]
  linear_combination k r*hstat+dk r*hcross+W r*htransport+hz

private theorem quotient_smooth : ContDiff ℝ (⊤ : ℕ∞) (dslope Real.arctan 0) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    obtain ⟨p,hp⟩ := (Real.contDiff_arctan (n:=⊤)).contDiffAt.analyticAt (x:=(0:ℝ))
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · apply ((Real.contDiff_arctan.contDiffAt).div contDiffAt_id hx).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with y hy using quotient hy

theorem phase_profile_smooth : ContDiff ℝ (⊤ : ℕ∞) B := by
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := by unfold W; fun_prop (disch := intro x; positivity)
  apply hW.mul
  unfold k
  have ar := Real.contDiff_arctan (n:=(⊤ : ℕ∞))
  have h := quotient_smooth
  fun_prop (disch := intro x; positivity)

/-- The constant tail created when the linear term r/4 is removed. -/
theorem phase_tail : Tendsto J atTop (𝓝 (-(Real.pi/2))) := by
  have ta := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have u : Tendsto (fun r : ℝ => r*W r) atTop (𝓝 1) := by
    have h := Real.continuous_sin.continuousAt.tendsto.comp ta
    rw [Real.sin_pi_div_two] at h
    simpa only [Function.comp_def,Real.sin_arctan,W,div_eq_mul_inv] using h
  have w : Tendsto W atTop (𝓝 0) := by
    change Tendsto (fun r : ℝ => (Real.sqrt (1+r^2))⁻¹) atTop (𝓝 0)
    simpa only [Function.comp_def,Real.cos_pi_div_two,Real.cos_arctan,one_div] using Real.continuous_cos.continuousAt.tendsto.comp ta
  have ss : Tendsto (fun r : ℝ => 1+r^2) atTop atTop := by
    exact tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide))
  have d : Tendsto (fun r : ℝ => Real.sqrt (1+r^2)+r) atTop atTop :=
    tendsto_atTop_mono (fun r => le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  have l : Tendsto (fun r : ℝ => W r*Real.log (1+r^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,W,Real.sqrt_eq_rpow,div_eq_mul_inv,mul_comm] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero).comp ss
  have aa := ta.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have limit := (((((u.mul (tendsto_inv_atTop_zero.comp d)).div_const 4).neg.sub
    (u.mul ta)).add l).add (w.mul aa)).sub w
  apply (show Tendsto _ atTop (𝓝 (-(Real.pi/2))) from by simpa using limit).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [J,B,k,quotient hr.ne',W]
  have hr0 : 0 < Real.sqrt (1+r^2) := by positivity
  have hsq := Real.sq_sqrt (by positivity : 0≤1+r^2)
  field_simp
  linear_combination r^2*hsq

private theorem unit_bounds {r : ℝ} (hr : 1≤r) :
    0 ≤ W r ∧ W r ≤ 1 ∧ 0 ≤ r*W r ∧ r*W r ≤ 1 ∧ r^2*(1-r*W r) ≤ 1 := by
  have hp : 0<r := by linarith
  have w : 0<W r := by unfold W; positivity
  have hu : (r*W r)^2+W r^2=1 := by linear_combination wnorm r
  have u0 : 0≤r*W r := by positivity
  have u1 : r*W r≤1 := by nlinarith only [sq_nonneg (W r),hu,sq_nonneg (r*W r-1)]
  have w1 : W r≤1 := by nlinarith only [sq_nonneg (r*W r),hu,sq_nonneg (W r-1)]
  have eq : 1-(r*W r)^2=W r^2 := by linarith only [hu]
  have c : 1-r*W r ≤ 1-(r*W r)^2 := by nlinarith only [mul_nonneg u0 (sub_nonneg.mpr u1)]
  have d := mul_le_mul_of_nonneg_left c (sq_nonneg r)
  rw [eq] at d
  exact ⟨w.le,w1,u0,u1,by nlinarith only [d,hu,sq_nonneg (W r)]⟩

/-- First differentiated matching error in the physical core radius. -/
theorem phase_tail_deriv {r : ℝ} (hr : 1≤r) :
    r^2*|deriv J r| ≤ 10+Real.log (1+r^2) := by
  have hp : 0<r := by linarith
  obtain ⟨w0,w1,u0,u1,hsmall⟩ := unit_bounds hr
  let u := r*W r
  let a := Real.arctan r
  let l := Real.log (1+r^2)
  have ha : 0≤a := Real.arctan_nonneg.mpr hp.le
  have ha2 : a ≤ 2 := by linarith [Real.arctan_lt_pi_div_two r,Real.pi_lt_four]
  have hl : 0≤l := Real.log_nonneg (by nlinarith only [sq_nonneg r])
  have hnorm := wnorm r
  have e :  r^2*deriv J r =
      r^2*(1-u)*(u^2+u-1)/4 + u + u^3 - u^3*l - 2*(u^2*W r)*a - W r*a := by
    have hj : HasDerivAt J (dB r-1/4) r := (bj hp.ne').sub ((hasDerivAt_id r).div_const 4)
    rw [hj.deriv]
    simp only [dB,dW,k,dk,quotient hp.ne',u,a,l]
    field_simp
    linear_combination 8*r^2*W r*Real.arctan r*hnorm
  have u20 : 0≤u^2 := sq_nonneg _
  have u21 : u^2≤1 := pow_le_one₀ u0 u1
  have u30 : 0≤u^3 := pow_nonneg u0 _
  have u31 : u^3≤1 := pow_le_one₀ u0 u1
  have coeff0 : 0≤r^2*(1-u) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr u1)
  have c1 : |r^2*(1-u)*(u^2+u-1)|≤1 := by
    rw [abs_mul,abs_of_nonneg coeff0]
    have hb : |u^2+u-1|≤1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul hsmall hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have wc : 0≤u^2*W r := mul_nonneg u20 w0
  have wc1 : u^2*W r≤1 := (mul_le_mul u21 w1 w0 zero_le_one).trans_eq (one_mul _)
  have ca := mul_le_mul wc1 ha2 ha zero_le_one
  have cb := mul_le_mul w1 ha2 ha zero_le_one
  have cl := mul_le_mul_of_nonneg_right u31 hl
  rw [show r^2*|deriv J r|=|r^2*deriv J r| by rw [abs_mul,abs_of_nonneg (sq_nonneg r)],e,abs_le]
  change -(10+l) ≤ _ ∧ _ ≤ 10+l
  obtain ⟨clo,chi⟩ := abs_le.mp c1
  dsimp only [u] at *
  constructor <;> nlinarith only [ca,cb,cl,u0,u1,u30,u31,clo,chi,hl,
    mul_nonneg wc ha,mul_nonneg w0 ha,mul_nonneg u30 hl]

/-- The matching error also has the differentiated second-order tail. -/
theorem phase_tail_deriv_two : ∃ C : ℝ, ∀ r : ℝ, 1≤r →
    r^3*|deriv (deriv J) r| ≤ C+2*Real.log (1+r^2) := by
  have cont : Continuous J := profile_origin.2.sub (continuous_id.div_const _)
  obtain ⟨d,hd⟩ : BddAbove (Set.range (fun r : ℝ => |J (max r 1)|)) := by
    obtain ⟨R,hR⟩ := eventually_atTop.mp (phase_tail.abs.eventually (gt_mem_nhds
      (show |-(Real.pi/2)| < |-(Real.pi/2)|+1 by linarith)))
    let S := max R 1
    obtain ⟨v,hv⟩ := (isCompact_Icc.image_of_continuousOn
      (cont.abs.continuousOn : ContinuousOn (fun x => |J x|) (Icc 1 S))).bddAbove
    refine ⟨max v (|-(Real.pi/2)|+1),?_⟩
    rintro _ ⟨r,rfl⟩
    rcases le_or_gt (max r 1) S with h|h
    · exact (hv (mem_image_of_mem _ ⟨le_max_right r 1,h⟩)).trans (le_max_left _ _)
    · exact (hR _ ((le_max_left R 1).trans h.le)).le.trans (le_max_right _ _)
  refine ⟨25+3*d,?_⟩
  intro r hr
  have hp : 0<r := by linarith
  have hb : |J r| ≤ d := by simpa [max_eq_left hr] using hd (mem_range_self r)
  obtain ⟨w0,w1,u0,u1,hsmall⟩ := unit_bounds hr
  let u := r*W r
  have u31 : u^3≤1 := pow_le_one₀ u0 u1
  have u41 : u^4≤1 := pow_le_one₀ u0 u1
  have co : |r^2*(1-u^3)| ≤ 3 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr u31)),
      show r^2*(1-u^3)=r^2*(1-u)*(1+u+u^2) by ring]
    have h2 : u^2≤1 := pow_le_one₀ u0 u1
    have k : 1+u+u^2 ≤ 3 := by linarith
    exact (mul_le_mul hsmall k (by dsimp [u]; positivity) zero_le_one).trans_eq (one_mul _)
  have jj : deriv J=ᶠ[𝓝 r] fun x => deriv B x-1/4 := by
    filter_upwards [Ioi_mem_nhds hp] with x hx
    have h := (bj (show 0<x from hx).ne').sub ((hasDerivAt_id x).div_const 4)
    rw [show deriv J x = dB x-1/4 from h.deriv,(bj (show 0<x from hx).ne').deriv]
  have sj (x : ℝ) : HasDerivAt (deriv B) (deriv (deriv B) x) x := by
    exact ((phase_profile_smooth.of_le (show (2:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) by norm_num)).differentiable_deriv_two x).hasDerivAt
  have j2 : deriv (deriv J) r=deriv (deriv B) r := by
    rw [jj.deriv_eq]; exact ((sj r).sub_const _).deriv
  have j1 := jj.self_of_nhds
  have row := phase_row hp
  have ze : Z r = (1-r^2)/2*W r^3 := by unfold Z W; ring
  have eq : r^3*deriv (deriv J) r = -(2*(r^2*deriv J r)) -
      3*(u^3*W r)*J r-3*u^4/4 - (r^2*(1-u^3)+u^3)/2 := by
    rw [j2,j1,J]
    dsimp only [u]
    field_simp at row
    rw [ze] at row
    linear_combination r^2*row
  have u30 : 0≤u^3 := pow_nonneg u0 _
  have hcoef : u^3*W r≤1 := (mul_le_mul u31 w1 w0 zero_le_one).trans_eq (one_mul _)
  have prod : |u^3*W r*J r| ≤ d := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg u30 w0)]
    simpa only [one_mul] using mul_le_mul hcoef hb (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have d1 := phase_tail_deriv hr
  rw [show r^2*|deriv J r|=|r^2*deriv J r| by rw [abs_mul,abs_of_nonneg (sq_nonneg r)]] at d1
  rw [show r^3*|deriv (deriv J) r|=|r^3*deriv (deriv J) r| by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hp.le _)],eq,abs_le]
  obtain ⟨h1,h2⟩ := abs_le.mp d1
  obtain ⟨h3,h4⟩ := abs_le.mp prod
  obtain ⟨h5,h6⟩ := abs_le.mp co
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6,u30,u31,u41,pow_nonneg (show 0≤u from u0) 4]

#print axioms phase_tail_deriv_two
#print axioms phase_tail_deriv
#print axioms phase_profile_smooth
#print axioms phase_tail
#print axioms phase_row
end HBL.TypeIIDynamicSelection.QuadraticPhaseProfile
