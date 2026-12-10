module
public import HBL.V7.Original42Frequency
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.LinearCombination

/-! The diagonal logarithm. Only a zero-frequency scalar normalization is used. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Complex
namespace HBL.V7.Item42
variable (d : Direction) {H x : ℝ} {f g : Row}

theorem vlog_cont (hf : ContinuousOn f (uIcc 0 H)) (x : ℝ) :
    ContinuousOn (V x (logRow x f)) (uIcc 0 H) := by
  have hc : Continuous (fun u : ℝ => -(↑((u-x)*Real.log (u-x)) : ℂ)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_mul_log.comp
     (continuous_id'.sub continuous_const))).neg
  convert hc.continuousOn.mul hf using 1
  ext u
  simp only [V,logRow,Pi.mul_apply,ofReal_mul,ofReal_sub]
  all_goals ring

theorem vlog_deriv {u : ℝ} (hu : u ≠ x) (hd : HasDerivAt f (g u) u) :
    HasDerivAt (V x (logRow x f)) (logRow x f u - f u + V x (logRow x g) u) u := by
  have he : V x (logRow x f) = fun y : ℝ => -(↑((y-x)*Real.log (y-x)) : ℂ)*f y := by
    funext y
    simp only [V,logRow,ofReal_mul,ofReal_sub]
    ring
  rw [he]
  have h := ((Real.hasDerivAt_mul_log (sub_ne_zero.mpr hu)).comp u
    ((hasDerivAt_id' u).sub_const x)).ofReal_comp.neg.fun_mul hd
  convert h using 1
  · rfl
  simp only [Pi.neg_apply,Function.comp_apply,V,logRow,ofReal_mul,ofReal_add,ofReal_one,ofReal_sub]
  ring

def combination (d : Direction) (H x : ℝ) (f g : Row) (t : ℝ) :=
  d.p*t*coef d H x (logRow x f) t + coef d H x (logRow x g) t

theorem combo_deriv (hx : 0 < x) (hy : x < H)
    (hf : ContinuousOn f (uIcc 0 H)) (he : f 0 = 0 ∧ f H = 0)
    (hd : ∀ u ∈ Ioo 0 H, HasDerivAt f (g u) u)
    (hl : IntervalIntegrable (logRow x f) volume 0 H)
    (hr : IntervalIntegrable (logRow x g) volume 0 H) (t : ℝ) :
    HasDerivAt (combination d H x f g) (d.p * coef d H x f t) t := by
  have hh := (hx.trans hy).le
  have hs := split_parts d hx hy (vlog_cont hf x)
    (by simp [V,logRow,he.1,he.2]) ((hl.sub hf.intervalIntegrable).add (vInt hr x))
    (fun u hu hn => vlog_deriv hn (hd u hu)) t
  unfold coef at hs
  simp only [mul_add,mul_sub] at hs
  rw [intervalIntegral.integral_add ((wInt d hl x t).sub
      (wInt d hf.intervalIntegrable x t)) (wInt d (vInt hr x) x t),
    intervalIntegral.integral_sub (wInt d hl x t) (wInt d hf.intervalIntegrable x t)] at hs
  have z := (((hasDerivAt_id' t).ofReal_comp.const_mul d.p).fun_mul
    (freq d hh hl x t)).fun_add (freq d hh hr x t)
  convert z using 1
  · rfl
  simp only [ofReal_one,mul_one]
  unfold coef
  linear_combination -d.p * hs

theorem projection (hx : 0 < x) (hy : x < H)
    (hf : ContinuousOn f (uIcc 0 H)) (he : f 0 = 0 ∧ f H = 0)
    (hd : ∀ u ∈ Ioo 0 H, HasDerivAt f (g u) u)
    (hl : IntervalIntegrable (logRow x f) volume 0 H)
    (hr : IntervalIntegrable (logRow x g) volume 0 H)
    (hi : IntegrableOn (coef d H x f) (Ioi 0))
    (h0 : coef d H x (logRow x g) 0 = d.p *
      (Real.pi * f x - ∫ s in Ioi (0:ℝ), coef d H x f s))
    {t : ℝ} (ht : 0 ≤ t) :
    combination d H x f g t = d.p * (Real.pi * f x - ∫ s in Ioi t, coef d H x f s) := by
  have hc : Continuous (coef d H x f) := continuous_iff_continuousAt.2 fun v =>
    (freq d (hx.trans hy).le hf.intervalIntegrable x v).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc 0 t) => combo_deriv d hx hy hf he hd hl hr s)
    ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,← intervalIntegral.integral_Ioi_sub_Ioi hi ht] at h
  have haz : combination d H x f g 0 = d.p * (Real.pi * f x -
      ∫ s in Ioi (0:ℝ), coef d H x f s) := by simp [combination,h0]
  rw [haz] at h
  linear_combination -h

#print axioms vlog_deriv
#print axioms combo_deriv
#print axioms projection
end HBL.V7.Item42
