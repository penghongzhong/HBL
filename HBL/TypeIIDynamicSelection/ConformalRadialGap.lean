import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Radial Poincaré gaps in the stereographic coordinate x=arctan r.
The proof uses nodal interpolation and a positive polynomial supersolution.
No spectral decomposition or unproved coercivity estimate is assumed. -/
noncomputable section
open MeasureTheory Set
namespace HBL.TypeIIDynamicSelection.ConformalRadialGap

def edge : ℝ := Real.pi/2
def mass (h : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..edge, h x^2
def paired (h g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..edge, h x*g x
def wave (k x : ℝ) := Real.sin (k*x)
def slope (k x : ℝ) := k*Real.cos (k*x)
private def gap (k : ℝ) (h dh : ℝ → ℝ) (x : ℝ) := dh x^2-k^2*h x^2

private theorem cell {a b k : ℝ} (hab : a < b) (hk : k^2*(b-a)^2 ≤ 7)
    {h dh : ℝ → ℝ} (hjet : ∀ x ∈ uIcc a b, HasDerivAt h (dh x) x)
    (dcont : ContinuousOn dh (uIcc a b)) (ha : h a=0) (hb : h b=0) :
    0 ≤ ∫ x in a..b, gap k h dh x := by
  let p := fun x : ℝ => (x-a)*(b-x)+(b-a)^2/28
  let dp := fun x : ℝ => a+b-2*x
  let m := fun x : ℝ => dp x / p x
  let flux := fun x : ℝ => m x * h x^2
  let dflux := fun x : ℝ => (-2/p x-m x^2)*h x^2 + m x*(2*h x*dh x)
  have hh : ContinuousOn h (uIcc a b) := fun x hx => (hjet x hx).continuousAt.continuousWithinAt
  have pp (x : ℝ) (hx : x ∈ uIcc a b) : 0 < p x := by
    rw [uIcc_of_le hab.le] at hx
    dsimp [p]
    have hpos : 0 < (b-a)^2 := pow_pos (sub_pos.mpr hab) _
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  have pk (x : ℝ) : k^2*p x ≤ 2 := by
    dsimp only [p]
    nlinarith only [hk,mul_nonneg (sq_nonneg k) (sq_nonneg (2*x-a-b))]
  have hp (x : ℝ) : HasDerivAt p (dp x) x := by
    unfold p dp
    apply ((((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_const x b).sub (hasDerivAt_id x))).add_const ((b-a)^2/28)).congr_deriv
    simp only [Pi.sub_apply, id_eq]
    ring
  have hm (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt m (-2/p x-m x^2) x := by
    have d : HasDerivAt dp (-2) x := by
      apply ((hasDerivAt_const x (a+b)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv
      norm_num
    apply (d.div (hp x) (pp x hx).ne').congr_deriv
    dsimp only [m]
    field_simp
  have cm : ContinuousOn m (uIcc a b) := fun x hx => (hm x hx).continuousAt.continuousWithinAt
  have cp : ContinuousOn p (uIcc a b) := fun x _ => (hp x).continuousAt.continuousWithinAt
  have cd : ContinuousOn dflux (uIcc a b) :=
    ((((continuousOn_const.div cp (fun x hx => (pp x hx).ne')).sub (cm.pow 2)).mul (hh.pow 2)).add
      (cm.mul ((continuousOn_const.mul hh).mul dcont)))
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=flux) (f':=dflux) (fun x hx => by
    have t := (hm x hx).mul ((hjet x hx).pow 2)
    apply t.congr_deriv
    simp only [dflux,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]) cd.intervalIntegrable
  have end0 : flux b-flux a = 0 := by simp [flux,ha,hb]
  rw [end0] at ft
  rw [← ft]
  apply intervalIntegral.integral_mono_on hab.le cd.intervalIntegrable
    (((dcont.pow 2).sub (continuousOn_const.mul (hh.pow 2))).intervalIntegrable)
  intro x hx
  have hpos := pp x (uIcc_of_le hab.le ▸ hx)
  have hcoef := (le_div_iff₀ hpos).2 (pk x)
  dsimp [dflux,gap]
  rw [neg_div]
  nlinarith only [sq_nonneg (dh x-m x*h x),mul_le_mul_of_nonneg_right hcoef (sq_nonneg (h x))]

private theorem pi_sq : Real.pi^2 < 10 := by
  nlinarith [Real.pi_lt_d2,Real.pi_pos,mul_pos (sub_pos.mpr Real.pi_lt_d2) (show 0 < 3.15+Real.pi by linarith [Real.pi_pos])]

private theorem slope_jet (k x : ℝ) : HasDerivAt (slope k) (-k^2*wave k x) x := by
  apply (((hasDerivAt_id x).const_mul k).cos.const_mul k).congr_deriv
  simp [wave]; ring

private theorem wave_jet (k x : ℝ) : HasDerivAt (wave k) (slope k x) x := by
  apply ((hasDerivAt_id x).const_mul k).sin.congr_deriv
  simp [slope,mul_comm]

private theorem wave_C (k : ℝ) : Continuous (wave k) := by unfold wave; fun_prop
private theorem slope_C (k : ℝ) : Continuous (slope k) := by unfold slope; fun_prop

private theorem green {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hdf : Continuous df) (h0 : f 0=0) (he : f edge=0) (k : ℝ) :
    paired df (slope k) = k^2*paired f (wave k) := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  let D := fun x => df x*slope k x-k^2*(f x*wave k x)
  have dc : Continuous D := (hdf.mul (slope_C k)).sub (continuous_const.mul (fc.mul (wave_C k)))
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=edge)
    (f:=(fun x => f x*slope k x)) (f':=D) (fun x _ => by
      apply ((hf x).mul (slope_jet k x)).congr_deriv
      dsimp only [D]
      ring) (dc.intervalIntegrable _ _)
  dsimp only [D] at eq
  rw [intervalIntegral.integral_sub (f:=fun x => df x*slope k x) (g:=fun x => k^2*(f x*wave k x))
    ((hdf.mul (slope_C k)).intervalIntegrable _ _) ((continuous_const.mul (fc.mul (wave_C k))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,h0,he,zero_mul,zero_mul,sub_self] at eq
  exact sub_eq_zero.mp eq

private theorem paired_symm (f g : ℝ → ℝ) : paired f g=paired g f := by
  unfold paired
  simp only [mul_comm]
private theorem end₂ : wave 2 edge=0 := by simp [wave,edge,show 2*(Real.pi/2)=Real.pi by ring]
private theorem end₄ : wave 4 edge=0 := by simp [wave,edge,show 4*(Real.pi/2)=2*Real.pi by ring]
private theorem orth24 : paired (wave 2) (wave 4)=0 := by
  have h := green (wave_jet 2) (slope_C 2) (by simp [wave]) end₂ 4
  have j := green (wave_jet 4) (slope_C 4) (by simp [wave]) end₄ 2
  rw [paired_symm (slope 4),paired_symm (wave 4)] at j
  linarith

private theorem nodal3 {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x) (hd : Continuous df)
    (h0 : f 0=0) (h1 : f (Real.pi/6)=0) (h2 : f (Real.pi/3)=0) (h3 : f edge=0) :
    0 ≤ ∫ x in (0:ℝ)..edge, gap 5 f df x := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have gc : Continuous (gap 5 f df) := (hd.pow 2).sub (continuous_const.mul (fc.pow 2))
  have jp := Real.pi_pos
  have c₁ := cell (k:=5) (a:=0) (b:=Real.pi/6) (by linarith) (by nlinarith only [pi_sq])
    (fun x _ => hf x) hd.continuousOn h0 h1
  have c₂ := cell (k:=5) (a:=Real.pi/6) (b:=Real.pi/3) (by linarith) (by nlinarith only [pi_sq])
    (fun x _ => hf x) hd.continuousOn h1 h2
  have c₃ := cell (k:=5) (a:=Real.pi/3) (b:=edge) (by unfold edge; linarith)
    (by unfold edge; nlinarith only [pi_sq]) (fun x _ => hf x) hd.continuousOn h2 h3
  have hh := add_nonneg (add_nonneg c₁ c₂) c₃
  rwa [intervalIntegral.integral_add_adjacent_intervals (gc.intervalIntegrable _ _) (gc.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (gc.intervalIntegrable _ _) (gc.intervalIntegrable _ _)] at hh

private theorem nodal2 {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x) (hd : Continuous df)
    (h0 : f 0=0) (h1 : f (Real.pi/4)=0) (h2 : f edge=0) :
    0 ≤ ∫ x in (0:ℝ)..edge, gap 3 f df x := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have gc : Continuous (gap 3 f df) := (hd.pow 2).sub (continuous_const.mul (fc.pow 2))
  have jp := Real.pi_pos
  have c₁ := cell (k:=3) (a:=0) (b:=Real.pi/4) (by linarith) (by nlinarith only [pi_sq])
    (fun x _ => hf x) hd.continuousOn h0 h1
  have c₂ := cell (k:=3) (a:=Real.pi/4) (b:=edge) (by unfold edge; linarith)
    (by unfold edge; nlinarith only [pi_sq]) (fun x _ => hf x) hd.continuousOn h1 h2
  have hh := add_nonneg c₁ c₂
  rwa [intervalIntegral.integral_add_adjacent_intervals (gc.intervalIntegrable _ _) (gc.intervalIntegrable _ _)] at hh

private def comb (a : ℝ) (f : ℝ → ℝ) (b : ℝ) (g : ℝ → ℝ) (x : ℝ) := a*f x+b*g x
private theorem comb_c {a b : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (comb a f b g) := (continuous_const.mul hf).add (continuous_const.mul hg)
private theorem comb_d {a b : ℝ} {f g df dg : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hg : ∀ x, HasDerivAt g (dg x) x) (x : ℝ) :
    HasDerivAt (comb a f b g) (comb a df b dg x) x := ((hf x).const_mul a).add ((hg x).const_mul b)

private theorem paired_left (a b : ℝ) {f g v : ℝ → ℝ} (fc : Continuous f) (gc : Continuous g) (vc : Continuous v) :
    paired (comb a f b g) v = a*paired f v+b*paired g v := by
  have e : (fun x => comb a f b g x*v x) = fun x => a*(f x*v x)+b*(g x*v x) := by funext x; unfold comb; ring
  unfold paired
  rw [e,intervalIntegral.integral_add (f:=fun x => a*(f x*v x)) (g:=fun x => b*(g x*v x))
    ((continuous_const.mul (fc.mul vc)).intervalIntegrable _ _) ((continuous_const.mul (gc.mul vc)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

private theorem paired_right (a b : ℝ) {f g v : ℝ → ℝ} (fc : Continuous f) (gc : Continuous g) (vc : Continuous v) :
    paired v (comb a f b g) = a*paired v f+b*paired v g := by
  rw [paired_symm v,paired_left a b fc gc vc,paired_symm f v,paired_symm g v]

private theorem self_eq (f : ℝ → ℝ) : paired f f=mass f := by simp [paired,mass,pow_two]
private theorem mass_comb (a b : ℝ) {f g : ℝ → ℝ} (fc : Continuous f) (gc : Continuous g) :
    mass (comb a f b g) = a^2*mass f+2*a*b*paired f g+b^2*mass g := by
  rw [← self_eq,paired_left a b fc gc (comb_c fc gc),paired_right a b fc gc fc,
    paired_right a b fc gc gc,self_eq,self_eq,paired_symm g f]
  ring

private theorem mass_nn {f : ℝ → ℝ} : 0 ≤ mass f :=
  intervalIntegral.integral_nonneg (by unfold edge; positivity) (fun _ _ => sq_nonneg _)

private theorem remove_modes {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hd : Continuous df) (h0 : f 0=0) (he : f edge=0) {a b k : ℝ}
    (h2 : paired f (wave 2)=0) (h4 : b=0 ∨ paired f (wave 4)=0)
    (hk2 : 4 ≤ k^2) (hk4 : b=0 ∨ 16 ≤ k^2)
    (hn : 0 ≤ ∫ x in (0:ℝ)..edge, gap k (comb 1 f (-1) (comb a (wave 2) b (wave 4)))
      (comb 1 df (-1) (comb a (slope 2) b (slope 4))) x) : k^2*mass f ≤ mass df := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  let P := comb a (wave 2) b (wave 4)
  let DP := comb a (slope 2) b (slope 4)
  have pc : Continuous P := comb_c (wave_C _) (wave_C _)
  have dc : Continuous DP := comb_c (slope_C _) (slope_C _)
  have w0 (k : ℝ) : wave k 0=0 := by simp [wave]
  have se2 : mass (slope 2)=4*mass (wave 2) := by
    simpa only [self_eq,show (2:ℝ)^2=4 by norm_num] using green (wave_jet 2) (slope_C 2) (w0 2) end₂ 2
  have se4 : mass (slope 4)=16*mass (wave 4) := by
    simpa only [self_eq,show (4:ℝ)^2=16 by norm_num] using green (wave_jet 4) (slope_C 4) (w0 4) end₄ 4
  have so : paired (slope 2) (slope 4)=0 := by
    rw [green (wave_jet 2) (slope_C 2) (w0 _) end₂,orth24,mul_zero]
  have v0 : paired f P=0 := by
    unfold P
    rw [paired_right a b (wave_C _) (wave_C _) fc,h2]
    rcases h4 with h | h <;> simp [h]
  have d0 : paired df DP=0 := by
    unfold DP
    rw [paired_right a b (slope_C _) (slope_C _) hd,green hf hd h0 he,green hf hd h0 he,h2]
    rcases h4 with h | h <;> simp [h]
  have small : mass DP ≤ k^2*mass P := by
    unfold DP P
    rw [mass_comb a b (slope_C _) (slope_C _),mass_comb a b (wave_C _) (wave_C _),so,orth24,se2,se4]
    have m₂ := mul_le_mul_of_nonneg_right hk2 (mul_nonneg (sq_nonneg a) (mass_nn (f:=wave 2)))
    rcases hk4 with h | h
    · rw [h]; nlinarith only [m₂]
    · nlinarith only [m₂,mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg b) (mass_nn (f:=wave 4)))]
  change 0 ≤ ∫ x in (0:ℝ)..edge, (comb 1 df (-1) DP x)^2-k^2*(comb 1 f (-1) P x)^2 at hn
  rw [intervalIntegral.integral_sub (f:=fun x => (comb 1 df (-1) DP x)^2)
    (g:=fun x => k^2*(comb 1 f (-1) P x)^2) (((comb_c hd dc).pow 2).intervalIntegrable _ _)
    ((continuous_const.mul ((comb_c fc pc).pow 2)).intervalIntegrable _ _),intervalIntegral.integral_const_mul] at hn
  change 0 ≤ mass (comb 1 df (-1) DP)-k^2*mass (comb 1 f (-1) P) at hn
  rw [mass_comb 1 (-1) hd dc,mass_comb 1 (-1) fc pc,v0,d0] at hn
  nlinarith only [hn,small]

/-- Eliminate the real negative and scale directions in the physical conformal coordinate. -/
theorem real_mode_gap {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hd : Continuous df) (h0 : f 0=0) (he : f edge=0)
    (h2 : paired f (wave 2)=0) (h4 : paired f (wave 4)=0) : 25*mass f ≤ mass df := by
  let c := Real.sin (Real.pi/3)
  have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  let a := (f (Real.pi/6)+f (Real.pi/3))/(2*c)
  let b := (f (Real.pi/6)-f (Real.pi/3))/(2*c)
  have w₁ : wave 2 (Real.pi/6)=c := by unfold wave c; congr 1; ring
  have w₂ : wave 2 (Real.pi/3)=c := by
    unfold wave c
    rw [show 2*(Real.pi/3)=Real.pi-(Real.pi/3) by ring,Real.sin_pi_sub]
  have w₃ : wave 4 (Real.pi/6)=c := by simpa only [wave,show 4*(Real.pi/6)=2*(Real.pi/3) by ring] using w₂
  have w₄ : wave 4 (Real.pi/3)= -c := by
    unfold wave c
    rw [show 4*(Real.pi/3)=Real.pi/3+Real.pi by ring,Real.sin_add_pi]
  have hh := nodal3 (comb_d (a:=1) (b:=(-1)) hf (comb_d (a:=a) (b:=b) (wave_jet 2) (wave_jet 4)))
    (comb_c hd (comb_c (slope_C _) (slope_C _))) (by simp [comb,wave,h0]) (by
      simp only [comb,w₁,w₃,one_mul,neg_one_mul]
      dsimp [a,b]; field_simp [hc.ne']; ring) (by
      simp only [comb,w₂,w₄,one_mul,neg_one_mul]
      dsimp [a,b]; field_simp [hc.ne']; ring)
    (by simp [comb,he,end₂,end₄])
  simpa only [show (5:ℝ)^2=25 by norm_num] using
    remove_modes hf hd h0 he h2 (Or.inr h4) (by norm_num) (Or.inr (by norm_num)) hh

/-- Eliminate the imaginary phase direction. -/
theorem imaginary_mode_gap {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hd : Continuous df) (h0 : f 0=0) (he : f edge=0)
    (h2 : paired f (wave 2)=0) : 9*mass f ≤ mass df := by
  let a := f (Real.pi/4)
  have w : wave 2 (Real.pi/4)=1 := by
    rw [wave,show 2*(Real.pi/4)=Real.pi/2 by ring,Real.sin_pi_div_two]
  have hh := nodal2 (comb_d (a:=1) (b:=(-1)) hf (comb_d (a:=a) (b:=0) (wave_jet 2) (wave_jet 4)))
    (comb_c hd (comb_c (slope_C _) (slope_C _))) (by simp [comb,wave,h0]) (by simp [comb,w,a])
    (by simp [comb,he,end₂,end₄])
  simpa only [show (3:ℝ)^2=9 by norm_num] using
    remove_modes hf hd h0 he h2 (Or.inl rfl) (by norm_num) (Or.inl rfl) hh

#print axioms real_mode_gap
#print axioms imaginary_mode_gap
end HBL.TypeIIDynamicSelection.ConformalRadialGap
