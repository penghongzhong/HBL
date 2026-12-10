module
public import HBL.V7.Original24Op

/-! The differential part on twice differentiable representatives
and its quantitative L² estimate for a weak first derivative. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace HBL.V7.Item24
variable {R L : ℝ} {η : ℝ → ℝ} {T M : Op}

theorem local_identity (a f : ℝ → ℂ) (r : ℝ)
    (ha : Differentiable ℝ a) (ha' : DifferentiableAt ℝ (deriv a) r)
    (hf : Differentiable ℝ f) (hf' : DifferentiableAt ℝ (deriv f) r) (V : ℂ) :
    (-deriv (deriv (fun y => a y * f y)) r - V * (a r * f r))
        - a r * (-deriv (deriv f) r - V * f r) =
      -2 * deriv a r * deriv f r - deriv (deriv a) r * f r := by
  have d : deriv (fun y => a y * f y) =
      (deriv a * f + a * deriv f) := by
    funext y
    exact ((ha y).hasDerivAt.mul (hf y).hasDerivAt).deriv
  have dd := (ha'.hasDerivAt.mul (hf r).hasDerivAt).add ((ha r).hasDerivAt.mul hf'.hasDerivAt)
  rw [d,dd.deriv]
  ring

def band (R : ℝ) (f g : X) : Prop :=
  ∀ᵐ x ∂μ, g x = (Icc R (2*R)).indicator (fun r => f r) x

def local_row (R D : ℝ) (a : ℝ → ℂ) (f g : X) : Prop :=
  (∀ r, r ∉ Icc R (2*R) → a r = 0) ∧ (∀ r, ‖a r‖ ≤ D) ∧
  ∀ᵐ x ∂μ, g x = a x * f x

theorem local_bound {D : ℝ} {a : ℝ → ℂ} {f fA g : X}
    (hb : band R f fA) (hg : local_row R D a f g) : ‖g‖ ≤ D*‖fA‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hb,hg.2.2] with r hr hg'
  rw [hr,hg']
  by_cases h : r ∈ Icc R (2*R)
  · rw [indicator_of_mem h,norm_mul]
    exact mul_le_mul_of_nonneg_right (hg.2.1 r) (norm_nonneg _)
  · simp [indicator_of_notMem h,hg.1 r h]

theorem full_bound (m : Mask η 1 L) (hR : 0 < R) (hT : Test T)
    (hm : realizes M (fun x => η (x/R)))
    (a : ℝ → ℂ) (B D : ℝ) (f f' fA dfA g h : X)
    (hf : band R f fA) (hd : band R f' dfA)
    (hg : local_row R (B*R⁻¹) (deriv a) f' g)
    (hh : local_row R (D*R⁻¹^2) (deriv (deriv a)) f h) :
    let e := -(g+g)-h
    let b := 2*(B*R⁻¹)*‖dfA‖ + (D*R⁻¹^2)*‖fA‖
    ‖e‖ ≤ b ∧ ‖e - comm T M f‖ ≤ b + Real.sqrt (cost L * R⁻¹^7)*‖f‖ := by
  have h₁ := local_bound hd hg
  have h₂ := local_bound hf hh
  have hi : ‖-(g+g)-h‖ ≤ 2*(B*R⁻¹)*‖dfA‖ + (D*R⁻¹^2)*‖fA‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith only [h₁,h₂,norm_add_le g g]
  exact ⟨hi,(norm_sub_le _ _).trans (add_le_add hi ((full_operator (ι := ℕ) m hR hT hm).2 f))⟩

#print axioms local_identity
#print axioms local_bound
#print axioms full_bound
end HBL.V7.Item24

