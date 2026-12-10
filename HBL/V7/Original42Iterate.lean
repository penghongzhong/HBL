module
public import HBL.V7.Original42Osc
public import Mathlib.Tactic.LinearCombination

/-! Quantitative iteration of the frequency identity. -/
@[expose] public section
noncomputable section
open Complex MeasureTheory Set
namespace HBL.V7.Item42

def localSum (z : ℂ) (w : ℝ) (a : ℕ → ℂ) (N : ℕ) :=
  ∑ j ∈ Finset.range N, z^j * a j / (w:ℂ)^(j+1)

def defect (z : ℂ) (w : ℝ) (a F : ℕ → ℂ) (n : ℕ) :=
  (w:ℂ)^n * (F 0 - localSum z w a n) - z^n * F n

theorem iterate {z : ℂ} {w : ℝ} {a F E : ℕ → ℂ} {N : ℕ} {Q : ℝ}
    (hz : ‖z‖ = 1) (hw : 0 < w)
    (hr : ∀ j ≤ N, (w:ℂ)*F j = a j - E j + z*F (j+1))
    (he : ∀ j ≤ N, w^(N-j)*‖E j‖ ≤ Q) :
    w^(N+1) * ‖F 0 - localSum z w a N‖ ≤
      ((N:ℝ)+1)*Q + ‖a N‖ + ‖F (N+1)‖ := by
  have wc : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have step (n : ℕ) (hn : n ≤ N) :
      defect z w a F (n+1) = w * defect z w a F n - z^n * E n := by
    unfold defect localSum
    rw [Finset.sum_range_succ]
    have h : (w:ℂ)^(n+1)*(z^n*a n/(w:ℂ)^(n+1)) = z^n*a n :=
      mul_div_cancel₀ _ (pow_ne_zero _ wc)
    linear_combination (norm := ring) z^n * (hr n hn) - h
  have bound (n : ℕ) (hn : n ≤ N+1) :
      w^(N+1-n)*‖defect z w a F n‖ ≤ n*Q := by
    induction n with
    | zero => simp [defect, localSum]
    | succ n ih =>
      have h := ih (by omega)
      rw [show N+1-n = N-n+1 by omega, pow_succ, mul_assoc] at h
      rw [step n (by omega), Nat.add_sub_add_right, Nat.cast_succ,add_mul,one_mul]
      apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ w^(N-n))).trans
      rw [mul_add,norm_mul,norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hw]
      exact add_le_add h (he _ (by omega))
  have hl := bound (N+1) le_rfl
  rw [Nat.sub_self,pow_zero,one_mul,Nat.cast_succ] at hl
  have hi : (w:ℂ)^(N+1)*(F 0-localSum z w a N) =
      defect z w a F (N+1) + z^N*a N + z^(N+1)*F (N+1) := by
    unfold defect localSum
    rw [Finset.sum_range_succ]
    have h : (w:ℂ)^(N+1)*(z^N*a N/(w:ℂ)^(N+1)) = z^N*a N :=
      mul_div_cancel₀ _ (pow_ne_zero _ wc)
    linear_combination h
  have hn := (congrArg norm hi).le.trans (norm_add_le _ _)
  have ha := norm_add_le (defect z w a F (N+1)) (z^N*a N)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,
    norm_mul (z^(N+1)),norm_pow,hz,one_pow,one_mul] at hn
  rw [norm_mul,norm_pow,hz,one_pow,one_mul] at ha
  exact hn.trans (add_le_add (ha.trans (add_le_add hl le_rfl)) le_rfl)

#print axioms iterate
end HBL.V7.Item42
