module
public import HBL.V7.Original32LogKernel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.GCongr

/-! A finite interval Fourier transform in the squared radial variable. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Complex
namespace HBL.V7.Item42
abbrev Row := ℝ → ℂ
structure Direction where
  p : ℂ
  unit : ‖p‖ = 1
  pure : p.re = 0

variable (d : Direction) (H x : ℝ)

def wave (t u : ℝ) : ℂ := exp (d.p * t * ((u:ℂ)-x))
def coef (f : Row) (t : ℝ) : ℂ := ∫ u in (0:ℝ)..H, wave d x t u * f u

theorem norm_wave (t u : ℝ) : ‖wave d x t u‖ = 1 := by
  simp [wave,Complex.norm_exp,mul_re,mul_im,d.pure]

theorem wave_deriv (t u : ℝ) :
    HasDerivAt (wave d x t) (d.p * t * wave d x t u) u := by
  have h := (((hasDerivAt_id' u).ofReal_comp.sub_const (x:ℂ)).const_mul (d.p*t)).cexp
  simpa only [wave,Complex.ofReal_one,mul_one,mul_comm (d.p * t) (exp _)] using! h

theorem wave_cont (t : ℝ) : Continuous (wave d x t) :=
  continuous_iff_continuousAt.2 fun u => (wave_deriv d x t u).continuousAt

theorem coef_bound {H : ℝ} (h : 0 ≤ H) (f : Row) (t : ℝ) :
    ‖coef d H x f t‖ ≤ ∫ u in (0:ℝ)..H, ‖f u‖ := by
  unfold coef
  apply (intervalIntegral.norm_integral_le_integral_norm h).trans_eq
  simp_rw [norm_mul,norm_wave,one_mul]

structure Jet (H : ℝ) (n : ℕ) (b : ℕ → Row) : Prop where
  int : ∀ j ≤ n, IntervalIntegrable (b j) volume 0 H
  cont : ∀ j < n, ContinuousOn (b j) (uIcc 0 H)
  deriv : ∀ j < n, ∀ u ∈ Ioo (min 0 H) (max 0 H), HasDerivAt (b j) (b (j+1) u) u
  ends : ∀ j < n, b j 0 = 0 ∧ b j H = 0

variable {H : ℝ} {n : ℕ} {b : ℕ → Row}

theorem Jet.step (h : Jet H n b) {j : ℕ} (hj : j < n) (t : ℝ) :
    coef d H x (b (j+1)) t = -(d.p * t) * coef d H x (b j) t := by
  have he := (wave_cont d x t).continuousOn (s := uIcc 0 H)
  have ha := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u' := fun u => d.p * t * wave d x t u)
    he (h.cont j hj) (fun u _ => wave_deriv d x t u) (h.deriv j hj)
    ((continuous_const.mul (wave_cont d x t)).intervalIntegrable _ _)
    (h.int (j+1) hj)
  rw [(h.ends j hj).1, (h.ends j hj).2] at ha
  simp only [mul_zero,sub_zero,zero_sub,mul_assoc] at ha
  unfold coef
  rw [ha, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,neg_mul,mul_assoc]

theorem Jet.shift (h : Jet H n b) {j : ℕ} (hj : j ≤ n) (t : ℝ) :
    coef d H x (b j) t = (-(d.p*t))^j * coef d H x (b 0) t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [h.step d x hj, ih (by omega), pow_succ']
    ring

theorem Jet.size (h : Jet H n b) {j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ‖coef d H x (b j) t‖ = t^j * ‖coef d H x (b 0) t‖ := by
  rw [h.shift d x hj, norm_mul, norm_pow, norm_neg, norm_mul,d.unit,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]

theorem Jet.estimate (h : Jet H n b) (hh : 0 ≤ H) {t : ℝ} (ht : 0 ≤ t) :
    t^n * ‖coef d H x (b 0) t‖ ≤ ∫ u in (0:ℝ)..H, ‖b n u‖ := by
  rw [← h.size d x le_rfl ht]
  exact coef_bound d x hh _ _

#print axioms norm_wave
#print axioms Jet.step
#print axioms Jet.shift
#print axioms Jet.estimate
end HBL.V7.Item42
