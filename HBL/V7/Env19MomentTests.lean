import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Compact double primitives of tests with zero zeroth and first moments.
This constructs the test required to eliminate affine homogeneous
distributional solutions, rather than assuming distributional regularity. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval
namespace HBL.V7.Env19MomentTests

def primitive (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, f x

theorem primitive_derivative (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) :
    HasDerivAt (primitive f) (f r) r :=
  (hf.integral_hasStrictDerivAt 0 r).hasDerivAt

theorem primitive_smooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (primitive_derivative f hf.continuous r).differentiableAt, ?_⟩
  have he : deriv (primitive f) = f :=
    funext fun r => (primitive_derivative f hf.continuous r).deriv
  rw [he]
  exact hf

def doublePrimitive (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * primitive f r - primitive (fun x => x * f x) r

theorem doublePrimitive_derivative (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) :
    HasDerivAt (doublePrimitive f) (primitive f r) r := by
  have h₁ := primitive_derivative f hf r
  have h₂ := primitive_derivative (fun x => x * f x) (continuous_id.mul hf) r
  have h := ((hasDerivAt_id r).mul h₁).sub h₂
  convert h using 1
  · funext x
    simp only [doublePrimitive, Pi.sub_apply, Pi.mul_apply, id_eq]
  · simp only [id_eq, one_mul]
    ring

theorem doublePrimitive_smooth_second
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (doublePrimitive f) ∧
      deriv (deriv (doublePrimitive f)) = f := by
  have he : deriv (doublePrimitive f) = primitive f :=
    funext fun r => (doublePrimitive_derivative f hf.continuous r).deriv
  constructor
  · apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun r => (doublePrimitive_derivative f hf.continuous r).differentiableAt, ?_⟩
    rw [he]
    exact primitive_smooth f hf
  · rw [he]
    exact funext fun r => (primitive_derivative f hf.continuous r).deriv

private theorem primitive_zero_left
    (f : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a) (hf : ∀ x ≤ a, f x = 0)
    (r : ℝ) (hr : r ≤ a) :
    primitive f r = 0 := by
  unfold primitive
  have hz : (∫ x in (0 : ℝ)..r, f x) = ∫ _x in (0 : ℝ)..r, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hf x (hx.2.trans (max_le ha hr))
  rw [hz, intervalIntegral.integral_zero]

private theorem primitive_zero_right
    (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ)
    (hfar : ∀ x ≥ b, f x = 0) (hzero : primitive f b = 0)
    (r : ℝ) (hr : b ≤ r) :
    primitive f r = 0 := by
  have hz : (∫ x in b..r, f x) = 0 := by
    calc
      (∫ x in b..r, f x) = ∫ _x in b..r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hfar x (by simpa [min_eq_left hr] using hx.1)
      _ = 0 := intervalIntegral.integral_zero
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 b) (hf.intervalIntegrable (μ := volume) b r)
  change primitive f b + (∫ x in b..r, f x) = primitive f r at hsplit
  rw [hzero, hz, zero_add] at hsplit
  exact hsplit.symm

/-- The two zero moments are sufficient to obtain an actual smooth compact
double primitive with precisely the same bounding interval. -/
theorem compact_double_primitive
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) (ha : 0 ≤ a)
    (hlo : ∀ x ≤ a, f x = 0) (hhi : ∀ x ≥ b, f x = 0)
    (hm₀ : primitive f b = 0)
    (hm₁ : primitive (fun x => x * f x) b = 0) :
    ∃ phi : ℝ → ℝ, ContDiff ℝ ∞ phi ∧
      (∀ x ≤ a, phi x = 0) ∧ (∀ x ≥ b, phi x = 0) ∧
      deriv (deriv phi) = f := by
  have h := doublePrimitive_smooth_second f hf
  refine ⟨doublePrimitive f, h.1, ?_, ?_, h.2⟩
  · intro r hr
    unfold doublePrimitive
    rw [primitive_zero_left f a ha hlo r hr,
      primitive_zero_left (fun x => x * f x) a ha
        (fun x hx => by rw [hlo x hx, mul_zero]) r hr, mul_zero, sub_self]
  · intro r hr
    unfold doublePrimitive
    rw [primitive_zero_right f hf.continuous b hhi hm₀ r hr,
      primitive_zero_right (fun x => x * f x) (continuous_id.mul hf.continuous) b
        (fun x hx => by rw [hhi x hx, mul_zero]) hm₁ r hr, mul_zero, sub_self]

/-- A vanishing second distributional derivative annihilates every smooth
test with two zero moments. The remaining two-dimensional moment
factorization and a.e. identification will use this lemma. -/
theorem weak_second_zero_annihilates_zero_moments
    (u f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) (ha : 0 < a)
    (hlo : ∀ x ≤ a, f x = 0) (hhi : ∀ x ≥ b, f x = 0)
    (hm₀ : primitive f b = 0)
    (hm₁ : primitive (fun x => x * f x) b = 0)
    (hweak : ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi →
      (∀ x ≤ a, phi x = 0) → (∀ x ≥ b, phi x = 0) →
      (∫ r in Ioi (0 : ℝ), u r * deriv (deriv phi) r) = 0) :
    (∫ r in Ioi (0 : ℝ), u r * f r) = 0 := by
  obtain ⟨phi, hp, hpl, hph, hsecond⟩ :=
    compact_double_primitive f hf a b ha.le hlo hhi hm₀ hm₁
  have h := hweak phi hp hpl hph
  rw [hsecond] at h
  exact h

#print axioms primitive_derivative
#print axioms primitive_smooth
#print axioms doublePrimitive_derivative
#print axioms doublePrimitive_smooth_second
#print axioms compact_double_primitive
#print axioms weak_second_zero_annihilates_zero_moments
end HBL.V7.Env19MomentTests
