import HBL.V7.PhaseThreshold
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
All-order Euler derivative estimates for the actual bubble cubed.
The recursion is polynomial on the compact variable q=r²/(1+r²).
-/
noncomputable section
open Set Polynomial
namespace HBL.V7.BubbleEuler
open HBL.V7.Phase

def q (r : ℝ) : ℝ := r^2/(1+r^2)

def w (r : ℝ) : ℝ := phiD r

def D (f : ℝ → ℝ) (r : ℝ) : ℝ := r*deriv f r

def P : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => C 2*X*(1-X)*(P n).derivative-C 3*X*P n

def iterD (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  match n with
  | 0 => f
  | n+1 => D (iterD n f)

theorem q_mem (r : ℝ) : q r ∈ Icc (0:ℝ) 1 := by
  unfold q
  refine ⟨by positivity,?_⟩
  exact (div_le_iff₀ (by positivity : 0 < 1+r^2)).2 (by nlinarith)

theorem q_deriv (r : ℝ) : HasDerivAt q (2*r/(1+r^2)^2) r := by
  have hnum : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
    convert (hasDerivAt_id r).pow 2 using 1
    all_goals first | rfl | norm_num
  have hden := (hasDerivAt_const r (1:ℝ)).add hnum
  have h := hnum.div hden (by positivity : (1+r^2:ℝ) ≠ 0)
  change HasDerivAt q ((2*r*(1+r^2)-r^2*(0+2*r))/(1+r^2)^2) r at h
  convert h using 1
  ring

theorem q_euler (r : ℝ) : D q r = 2*q r*(1-q r) := by
  unfold D
  rw [(q_deriv r).deriv]
  unfold q
  field_simp [show (1+r^2:ℝ) ≠ 0 by positivity]
  ring

theorem w_nonneg (r : ℝ) : 0 ≤ w r := by
  unfold w phiD
  exact inv_nonneg.mpr (pow_nonneg (root_pos r).le 3)

theorem w_euler (r : ℝ) : D w r = -3*q r*w r := by
  unfold D w
  rw [(phiD_deriv r).deriv]
  unfold pot q phi phiD
  rw [← root_sq r]
  field_simp [(root_pos r).ne']

theorem polynomial_step (p : ℝ[X]) (r : ℝ) :
    D (fun x => p.eval (q x)*w x) r =
      (C 2*X*(1-X)*p.derivative-C 3*X*p).eval (q r)*w r := by
  have h1 := (p.hasDerivAt (q r)).comp r (q_deriv r)
  have h2 : HasDerivAt w (-pot r*phi r) r := phiD_deriv r
  have h := h1.mul h2
  change HasDerivAt (fun x => p.eval (q x)*w x)
    (p.derivative.eval (q r)*(2*r/(1+r^2)^2)*w r+p.eval (q r)*(-pot r*phi r)) r at h
  unfold D
  rw [h.deriv]
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_one]
  have hq := q_euler r
  unfold D at hq
  rw [(q_deriv r).deriv] at hq
  have hw := w_euler r
  change r*deriv w r = -3*q r*w r at hw
  rw [h2.deriv] at hw
  calc
    _ = p.eval (q r)*(r*(-pot r*phi r))+
        p.derivative.eval (q r)*w r*(r*(2*r/(1+r^2)^2)) := by ring
    _ = _ := by rw [hw,hq]; ring

theorem iterD_polynomial (n : ℕ) :
    iterD n w = fun r => (P n).eval (q r)*w r := by
  induction n with
  | zero => funext r; simp [iterD,P]
  | succ n ih =>
    funext r
    change D (iterD n w) r = _
    rw [ih,polynomial_step]
    rfl

theorem bubbleEuler_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, |iterD n w r| ≤ C*w r := by
  have hc : Continuous (fun x : ℝ => |(P n).eval x|) := (P n).continuous.abs
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro r
  rw [iterD_polynomial,abs_mul,abs_of_nonneg (w_nonneg r)]
  exact mul_le_mul_of_nonneg_right
    ((hB ⟨q r,q_mem r,rfl⟩).trans (le_max_left _ _)) (w_nonneg r)

#print axioms q_euler
#print axioms w_euler
#print axioms iterD_polynomial
#print axioms bubbleEuler_bound
end HBL.V7.BubbleEuler
