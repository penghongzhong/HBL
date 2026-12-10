module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Two-sided growth via a local energy inequality. No logarithm of the
energy is taken and the argument applies also to zero initial data. -/
@[expose] public section
noncomputable section
open Real Set
namespace HBL.V7.Item48

variable {S s t : ℝ}

private theorem change_weight {x y a b : ℝ}
    (h : x * exp (-a) ≤ y * exp (-b)) : x ≤ exp (a-b) * y := by
  have r := mul_le_mul_of_nonneg_left h (exp_pos a).le
  rw [mul_left_comm (exp a) x, ← exp_add, add_neg_cancel, exp_zero, mul_one,
      mul_left_comm (exp a) y, ← exp_add, ← sub_eq_add_neg, mul_comm y] at r
  exact r

private theorem weight_deriv {f p : ℝ → ℝ} {u a b : ℝ}
    (hf : HasDerivAt f a u) (hp : HasDerivAt p b u) :
    HasDerivAt (fun v => f v * exp (-p v)) ((a-b*f u)*exp (-p u)) u := by
  convert hf.mul hp.neg.exp using 1
  rw [Pi.neg_apply]
  ring

theorem forward {f p d b : ℝ → ℝ}
    (hf : ∀ u ≥ S, HasDerivAt f (d u) u)
    (hp : ∀ u ≥ S, HasDerivAt p (b u) u)
    (h : ∀ u ≥ S, d u ≤ b u * f u)
    (hs : S ≤ s) (ht : s ≤ t) : f t ≤ exp (p t-p s)*f s := by
  have hd := fun (u : ℝ) (hu : S ≤ u) => weight_deriv (hf u hu) (hp u hu)
  apply change_weight
  apply antitoneOn_of_deriv_nonpos (convex_Ici S) (f := fun v => f v * exp (-p v))
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    _ hs (hs.trans ht) ht
  intro u hu
  rw [(hd u (interior_subset hu)).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h u (interior_subset hu))) (exp_pos _).le

theorem backward {f p d b : ℝ → ℝ}
    (hf : ∀ u ≥ S, HasDerivAt f (d u) u)
    (hp : ∀ u ≥ S, HasDerivAt p (b u) u)
    (h : ∀ u ≥ S, b u * f u ≤ d u)
    (hs : S ≤ s) (ht : s ≤ t) : f s ≤ exp (p s-p t)*f t := by
  have hd := fun (u : ℝ) (hu : S ≤ u) => weight_deriv (hf u hu) (hp u hu)
  apply change_weight
  apply monotoneOn_of_deriv_nonneg (convex_Ici S) (f := fun v => f v * exp (-p v))
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    _ hs (hs.trans ht) ht
  intro u hu
  rw [(hd u (interior_subset hu)).deriv]
  exact mul_nonneg (sub_nonneg.mpr (h u (interior_subset hu))) (exp_pos _).le

/-- A scalar norm-equivalent energy for a trajectory. The error has a
bounded primitive on the late half-line. Its derivative participates in
the differential inequality, not in an assumed propagator bound. -/
structure Energy (S μ K : ℝ) (n : ℝ → ℝ) where
  E : ℝ → ℝ
  d : ℝ → ℝ
  R : ℝ → ℝ
  r : ℝ → ℝ
  below : ∀ u ≥ S, n u ≤ E u
  above : ∀ u ≥ S, E u ≤ K * n u
  diff : ∀ u ≥ S, HasDerivAt E (d u) u
  prim : ∀ u ≥ S, HasDerivAt R (r u) u
  osc : ∀ u ≥ S, ∀ v ≥ u, R v - R u ≤ K
  control : ∀ u ≥ S, |d u| ≤ (μ/u + r u)*E u

theorem energy_rates {μ K : ℝ} {n : ℝ → ℝ} (hn : ∀ u ≥ S, 0 ≤ n u)
    (hS : 0 < S) (w : Energy S μ K n) (hs : S ≤ s) (ht : s ≤ t) :
    n t ≤ exp K*K*(t/s)^μ*n s ∧ n s ≤ exp K*K*(t/s)^μ*n t := by
  let p := fun u => μ*log u + w.R u
  let b := fun u => μ/u + w.r u
  have hp (u : ℝ) (hu : S ≤ u) : HasDerivAt p (b u) u := by
    dsimp only [p,b]
    rw [div_eq_mul_inv]
    exact
      ((Real.hasDerivAt_log (hS.trans_le hu).ne').const_mul μ).add (w.prim u hu)
  have hp' (u : ℝ) (hu : S ≤ u) : HasDerivAt (fun v => -p v) (-b u) u := (hp u hu).neg
  have hm (u : ℝ) (hu : S ≤ u) : -b u * w.E u ≤ w.d u := by
    rw [neg_mul]
    exact (abs_le.mp (w.control u hu)).1
  have h₁ := forward w.diff hp (fun u hu => (abs_le.mp (w.control u hu)).2) hs ht
  have h₂ := backward w.diff hp' hm hs ht
  have ht' := hs.trans ht
  have hs0 := hS.trans_le hs
  have ht0 := hS.trans_le ht'
  have h₃ : exp (p t-p s) ≤ exp K * (t/s)^μ := by
    rw [Real.rpow_def_of_pos (div_pos ht0 hs0), Real.log_div ht0.ne' hs0.ne',
      ← Real.exp_add, Real.exp_le_exp]
    dsimp [p]
    linarith only [w.osc s hs t ht]
  have h₄ (u : ℝ) (hu : S ≤ u) : exp (p t-p s)*w.E u ≤ exp K*K*(t/s)^μ*n u :=
    calc
      _ ≤ (exp K*(t/s)^μ)*(K*n u) := mul_le_mul h₃ (w.above u hu)
        ((hn u hu).trans (w.below u hu)) (by positivity)
      _ = _ := by ring
  rw [neg_sub_neg] at h₂
  exact ⟨(w.below t ht').trans (h₁.trans (h₄ s hs)),(w.below s hs).trans (h₂.trans (h₄ t ht'))⟩

#print axioms forward
#print axioms backward
#print axioms energy_rates
end HBL.V7.Item48
