import HBL.TypeIIDynamicSelection.ConformalRadialPairing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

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

private theorem matching_bounded : ∃ d : ℝ, ∀ r : ℝ, 1≤r → |J r|≤d := by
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
  exact ⟨d,fun r hr => by simpa [max_eq_left hr] using hd (mem_range_self r)⟩

/-- The matching error also has the differentiated second-order tail. -/
theorem phase_tail_deriv_two : ∃ C : ℝ, ∀ r : ℝ, 1≤r →
    r^3*|deriv (deriv J) r| ≤ C+2*Real.log (1+r^2) := by
  obtain ⟨d,bd⟩ := matching_bounded
  refine ⟨25+3*d,?_⟩
  intro r hr
  have hp : 0<r := by linarith
  have hb := bd r hr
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

/-- Quantitative zeroth-order matching to the constant imaginary tail. -/
theorem phase_tail_value {r : ℝ} (hr : 1≤r) :
    r*|J r+Real.pi/2| ≤ 8+Real.log (1+r^2) := by
  have hp : 0<r := by linarith
  obtain ⟨w0,w1,u0,u1,small⟩ := unit_bounds hr
  let u := r*W r
  let a := Real.arctan r
  let h := Real.sqrt (1+r^2)+r
  let l := Real.log (1+r^2)
  have ha : 0≤a := Real.arctan_nonneg.mpr hp.le
  have ha2 : a ≤ 2 := by linarith [Real.arctan_lt_pi_div_two r,Real.pi_lt_four]
  have hl : 0≤l := Real.log_nonneg (by nlinarith only [sq_nonneg r])
  have hA : 0≤r*(Real.pi/2-a) := by
    apply mul_nonneg hp.le; exact sub_nonneg.mpr (Real.arctan_lt_pi_div_two r).le
  have hB : r*(Real.pi/2-a) ≤ 1 := by
    rw [show Real.pi/2-a=Real.arctan r⁻¹ from (Real.arctan_inv_of_pos hp).symm]
    exact (mul_le_mul_of_nonneg_left (Real.arctan_le_self (inv_nonneg.mpr hp.le)) hp.le).trans_eq
      (mul_inv_cancel₀ hp.ne')
  have ht0 : 0≤r*(1-u) := mul_nonneg hp.le (sub_nonneg.mpr u1)
  have ht1 : r*(1-u)≤1 := by
    apply le_trans _ small
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hr,mul_nonneg hp.le (sub_nonneg.mpr hr)]) (sub_nonneg.mpr u1)
  have hp' : 0 < h := by dsimp [h]; positivity
  have frac : 0 ≤ r/h ∧ r/h≤1 := ⟨div_nonneg hp.le hp'.le,(div_le_one hp').2 (by dsimp [h]; linarith [Real.sqrt_nonneg (1+r^2)])⟩
  have hq := mul_le_mul frac.2 u1 u0 zero_le_one
  have hqa := mul_le_mul ht1 ha2 ha zero_le_one
  have hw := mul_le_mul w1 ha2 ha zero_le_one
  have hlog := mul_le_mul_of_nonneg_right u1 hl
  have eq : r*(J r+Real.pi/2) = -(r/h*u)/4 + r*(Real.pi/2-a) + (r*(1-u))*a + u*l + W r*a-u := by
    simp only [J,B,k,quotient hp.ne',a,u,h,l,W]
    have hh : 0 < Real.sqrt (1+r^2) := by positivity
    have hh' : 0 < Real.sqrt (1+r^2)+r := by positivity
    field_simp
    linear_combination -2*r^2*Real.sq_sqrt (by positivity : 0≤1+r^2)
  rw [show r*|J r+Real.pi/2|=|r*(J r+Real.pi/2)| by rw [abs_mul,abs_of_nonneg hp.le],eq,abs_le]
  change -(8+l) ≤ _ ∧ _ ≤ 8+l
  constructor <;> linarith only [hq,hqa,hw,hlog,u1,u0,hl,hA,hB,
    mul_nonneg frac.1 u0,mul_nonneg ht0 ha,mul_nonneg w0 ha,mul_nonneg u0 hl]

private theorem jtransport {r : ℝ} (hr : 0<r) :
    deriv (deriv J) r = -(2/r)*deriv J r-3*W r^4*B r-Z r-1/(2*r) := by
  have jj (x : ℝ) (hx : 0<x) : deriv J x = deriv B x-1/4 := by
    rw [(show HasDerivAt J (dB x-1/4) x from (bj hx.ne').sub ((hasDerivAt_id x).div_const 4)).deriv,
      (bj hx.ne').deriv]
  have je : deriv J=ᶠ[𝓝 r] fun x => deriv B x-1/4 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using jj x hx
  have bd := (phase_profile_smooth.of_le (show (2:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) by norm_num)).differentiable_deriv_two
  rw [je.deriv_eq,((bd r).hasDerivAt.sub_const _).deriv,jj r hr]
  have row := phase_row hr
  field_simp at row ⊢
  linear_combination 8*row

private theorem third_identity {r : ℝ} (hr : 0<r) :
    let u := r*W r
    r^4*deriv (deriv (deriv J)) r =
      -(2*(r^3*deriv (deriv J) r))+2*(r^2*deriv J r)
      +12*u^5*(W r*B r)-3*u^4*(deriv J r+1/4)+(r^2*(1-u^5)+5*u^5)/2 := by
  dsimp only
  have jd : ContDiff ℝ (⊤:ℕ∞) J := phase_profile_smooth.sub (contDiff_id.div_const _)
  have hd := ((jd.of_le (show (2:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) by norm_num)).differentiable_deriv_two r).hasDerivAt
  have ze (x : ℝ) : Z x=(1-x^2)/2*W x^3 := by unfold Z W; ring
  have zder := ((((hasDerivAt_const r 1).sub ((hasDerivAt_id r).pow 2)).div_const 2).mul ((wj r).pow 3))
  have z' : HasDerivAt Z ((r^3-5*r)/2*W r^5) r := by
    apply (zder.congr_of_eventuallyEq (Eventually.of_forall ze)).congr_deriv
    dsimp [dW]; linear_combination r*W r^3*wnorm r
  have tr := (((((hasDerivAt_const r 2).div (hasDerivAt_id r) hr.ne').neg.mul hd).sub
    (((((wj r).pow 4).const_mul 3)).mul (bj hr.ne'))).sub z').sub
    ((hasDerivAt_const r 1).div ((hasDerivAt_id r).const_mul 2) (by dsimp; positivity))
  have e := tr.congr_of_eventuallyEq (f₁:=deriv (deriv J)) (by
    filter_upwards [Ioi_mem_nhds hr] with x hx using jtransport hx)
  rw [e.deriv,show deriv J r=dB r-1/4 from ((bj hr.ne').sub ((hasDerivAt_id r).div_const 4)).deriv]
  dsimp only [dW,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,Pi.mul_apply,Pi.div_apply,Pi.neg_apply]
  field_simp
  ring

/-- Third derivative required when differentiating the matched core residual. -/
theorem phase_tail_deriv_three : ∃ C : ℝ, ∀ r : ℝ, 1≤r →
    r^4*|deriv (deriv (deriv J)) r| ≤ C+9*Real.log (1+r^2) := by
  obtain ⟨d,bd⟩ := matching_bounded
  obtain ⟨A,second⟩ := phase_tail_deriv_two
  refine ⟨2*A+12*d+65,?_⟩
  intro r hr
  have hp : 0<r := by linarith
  let u := r*W r
  obtain ⟨w0,w1,u0,u1,small⟩ := unit_bounds hr
  have u50 : 0≤u^5 := pow_nonneg u0 _
  have u51 : u^5≤1 := pow_le_one₀ u0 u1
  have u40 : 0≤u^4 := pow_nonneg u0 _
  have u41 : u^4≤1 := pow_le_one₀ u0 u1
  have tail := bd r hr
  have hb : |W r*B r|≤d+1/4 := by
    rw [show W r*B r=W r*J r+u/4 by dsimp [J,u];ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg w0,abs_of_nonneg (show 0≤u/4 by positivity)]
    linarith only [mul_le_mul w1 tail (abs_nonneg _) zero_le_one,u1]
  have hbp : |u^5*(W r*B r)|≤d+1/4 := by
    rw [abs_mul,abs_of_nonneg u50]
    simpa only [one_mul] using mul_le_mul u51 hb (abs_nonneg _) zero_le_one
  have hr2 : 1≤r^2 := by nlinarith only [hr,mul_nonneg hp.le (sub_nonneg.mpr hr)]
  have h1 := phase_tail_deriv hr
  have h2 := second r hr
  have h3 : |deriv J r|≤10+Real.log (1+r^2) :=
    (le_mul_of_one_le_left (abs_nonneg _) hr2).trans h1
  have g : |u^4*(deriv J r+1/4)|≤10+Real.log (1+r^2)+1/4 := by
    rw [abs_mul,abs_of_nonneg u40]
    have h := abs_add_le (deriv J r) (1/4)
    norm_num at h
    exact (mul_le_of_le_one_left (abs_nonneg _) u41).trans (by linarith)
  have c0 : 0≤r^2*(1-u^5) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr u51)
  have c5 : r^2*(1-u^5)≤5 := by
    rw [show r^2*(1-u^5)=r^2*(1-u)*(1+u+u^2+u^3+u^4) by ring]
    have h2' : u^2≤1 := pow_le_one₀ u0 u1
    have h3' : u^3≤1 := pow_le_one₀ u0 u1
    have h : 1+u+u^2+u^3+u^4≤5 := by linarith
    exact (mul_le_mul small h (by dsimp [u]; positivity) zero_le_one).trans_eq (one_mul _)
  rw [show r^2*|deriv J r|=|r^2*deriv J r| by rw [abs_mul,abs_of_nonneg (sq_nonneg r)]] at h1
  rw [show r^3*|deriv (deriv J) r|=|r^3*deriv (deriv J) r| by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hp.le 3)]] at h2
  rw [show r^4*|deriv (deriv (deriv J)) r|=|r^4*deriv (deriv (deriv J)) r| by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hp.le 4)],third_identity hp,abs_le]
  obtain ⟨b1,b2⟩ := abs_le.mp h1
  obtain ⟨b3,b4⟩ := abs_le.mp h2
  obtain ⟨b5,b6⟩ := abs_le.mp hbp
  obtain ⟨b7,b8⟩ := abs_le.mp g
  dsimp only [u] at *
  constructor <;> nlinarith only [b1,b2,b3,b4,b5,b6,b7,b8,c0,c5,u51,u50]

/-- The forcing in the imaginary linearized equation is the actual
energy-critical scaling derivative of the ground state. -/
theorem phase_scale_cancellation {r : ℝ} (hr : 0<r) :
    W r/2+r*deriv W r + deriv (deriv B) r+(2/r)*deriv B r+3*W r^4*B r=0 := by
  have row := phase_row hr
  have z : Z r=(1-r^2)/2*W r^3 := by unfold Z W;ring
  rw [z] at row
  rw [(wj r).deriv,dW]
  linear_combination row-W r/2*wnorm r

theorem phase_even (r : ℝ) : B (-r)=B r := by
  by_cases h : r=0
  · simp [h]
  · simp [B,W,k,quotient h,quotient (neg_ne_zero.mpr h),Real.arctan_neg]

/-- Global first-order envelope used on the support of the joining cutoff. -/
theorem uniform_matching_slope : ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, 0≤r →
    |J r|≤C ∧ |deriv J r|≤C ∧ |B r|≤C*(1+r) ∧ |deriv B r|≤C := by
  obtain ⟨d,jtail⟩ := matching_bounded
  have hJ : ContDiff ℝ (⊤:ℕ∞) J := phase_profile_smooth.sub (contDiff_id.div_const _)
  let m := fun r => |J r|+|deriv J r|
  have cm : Continuous m := hJ.continuous.abs.add (hJ.continuous_deriv (by norm_num)).abs
  obtain ⟨v,hv⟩ := (isCompact_Icc.image_of_continuousOn
    (cm.continuousOn : ContinuousOn m (Icc (0:ℝ) 1))).bddAbove
  let C := 13+|v|+|d|
  have hC : 13≤C := by dsimp [C]; linarith [abs_nonneg v,abs_nonneg d]
  refine ⟨C+1,by linarith,?_⟩
  intro r hr
  have bounds : |J r|≤C ∧ |deriv J r|≤C := by
    rcases le_or_gt r 1 with h|h
    · have b := hv (mem_image_of_mem m (show r∈Icc (0:ℝ) 1 from ⟨hr,h⟩))
      change |J r|+|deriv J r| ≤ v at b
      dsimp [C]; constructor <;> linarith [abs_nonneg (J r),abs_nonneg (deriv J r),le_abs_self v,abs_nonneg d]
    · refine ⟨(jtail r h.le).trans (by dsimp [C]; linarith [le_abs_self d,abs_nonneg v]),?_⟩
      have k := phase_tail_deriv h.le
      have l := Real.log_le_sub_one_of_pos (by positivity : 0<1+r^2)
      have h2 : 1≤r^2 := by nlinarith only [h.le,mul_nonneg hr (sub_nonneg.mpr h.le)]
      have : |deriv J r|≤11 := by
        by_contra! contra
        nlinarith only [k,l,h2,mul_lt_mul_of_pos_left contra (sq_pos_of_pos (by linarith : 0<r))]
      linarith
  have db := (phase_profile_smooth.differentiable (by norm_num) r).hasDerivAt
  have dj : deriv J r=deriv B r-1/4 := (db.sub ((hasDerivAt_id r).div_const 4)).deriv
  have value : B r=J r+r/4 := by unfold J;ring
  have slope : deriv B r=deriv J r+1/4 := by linarith
  rw [value,slope]
  have bt := abs_add_le (J r) (r/4)
  rw [abs_of_nonneg (show 0≤r/4 by positivity)] at bt
  have dt := abs_add_le (deriv J r) (1/4)
  norm_num at dt
  exact ⟨by linarith [bounds.1],by linarith [bounds.2],
    by nlinarith only [bt,bounds.1,hr,mul_nonneg (by linarith : 0≤C) hr],by linarith [bounds.2]⟩

#print axioms uniform_matching_slope
#print axioms phase_scale_cancellation
#print axioms phase_tail_deriv_three
#print axioms phase_tail_value
#print axioms phase_tail_deriv_two
#print axioms phase_tail_deriv
#print axioms phase_profile_smooth
#print axioms phase_tail
#print axioms phase_row
end HBL.TypeIIDynamicSelection.QuadraticPhaseProfile
