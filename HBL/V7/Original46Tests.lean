module
public import HBL.V7.Original38Decay
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Weak integral tests for a real Hilbert realization of the Hessian.
The two square integrals are the marginal tests. The weak amplitude
can contain the actual scalar exterior Riesz error. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace HBL.V7.Item46
open Original38

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

structure Test (E Ω : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (D : ℝ) where
  μ : Measure Ω
  u : E → Ω → ℝ
  v : E → Ω → ℝ
  um : ∀ x, AEStronglyMeasurable (u x) μ
  vm : ∀ y, AEStronglyMeasurable (v y) μ
  row : ∀ x, ‖x‖ = 1 → Integrable (fun ω => u x ω ^ 2) μ ∧ (∫ ω, u x ω ^ 2 ∂μ) ≤ D
  col : ∀ y, ‖y‖ = 1 → Integrable (fun ω => v y ω ^ 2) μ ∧ (∫ ω, v y ω ^ 2 ∂μ) ≤ D

variable {D A : ℝ}

def Test.form (F : Test E Ω D) (a : Ω → ℝ) (x y : E) :=
  ∫ ω, a ω * F.u x ω * F.v y ω ∂F.μ

theorem Test.bound (F : Test E Ω D) {a : Ω → ℝ} (hA : 0 ≤ A)
    (ha : ∀ᵐ ω ∂F.μ, |a ω| ≤ A) (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |F.form a x y| ≤ A * D := by
  obtain ⟨hu,hu'⟩ := F.row x hx
  obtain ⟨hv,hv'⟩ := F.col y hy
  have hi := (hu.add hv).const_mul (A/2)
  have hb : ∀ᵐ ω ∂F.μ, ‖a ω * F.u x ω * F.v y ω‖ ≤ A/2*(F.u x ω ^ 2+F.v y ω ^ 2) := by
    filter_upwards [ha] with w hw
    rw [Real.norm_eq_abs,mul_assoc,abs_mul,abs_mul]
    apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ |F.u x w| * |F.v y w|)).trans
    have h : |F.u x w| * |F.v y w| ≤ (F.u x w ^ 2+F.v y w ^ 2)/2 := by
      nlinarith only [sq_nonneg (|F.u x w| - |F.v y w|), sq_abs (F.u x w), sq_abs (F.v y w)]
    exact (mul_le_mul_of_nonneg_left h hA).trans_eq (by ring)
  unfold form
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hi hb).trans
  simp only [Pi.add_apply, integral_const_mul, integral_add hu hv]
  exact (mul_le_mul_of_nonneg_left (add_le_add hu' hv') (by positivity : 0 ≤ A/2)).trans_eq
    (by ring)

theorem Test.finite (F : Test E Ω D) {a : Ω → ℝ} (hA : 0 ≤ A)
    (hm : AEStronglyMeasurable a F.μ) (ha : ∀ᵐ ω ∂F.μ, |a ω| ≤ A)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Integrable (fun ω => a ω * F.u x ω * F.v y ω) F.μ := by
  have hi := ((F.row x hx).1.add (F.col y hy).1).const_mul (A/2)
  refine hi.mono' ((hm.mul (F.um x)).mul (F.vm y)) ?_
  filter_upwards [ha] with w hw
  rw [Real.norm_eq_abs,mul_assoc,abs_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ |F.u x w| * |F.v y w|)).trans
  have h : |F.u x w| * |F.v y w| ≤ (F.u x w ^ 2+F.v y w ^ 2)/2 := by
    nlinarith only [sq_nonneg (|F.u x w| - |F.v y w|), sq_abs (F.u x w), sq_abs (F.v y w)]
  exact (mul_le_mul_of_nonneg_left h hA).trans_eq (by simp only [Pi.add_apply]; ring)

theorem of_tests {T : E →L[ℝ] E} {a : Ω → ℝ} (F : Test E Ω D) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (ha : ∀ᵐ ω ∂F.μ, |a ω| ≤ A)
    (ht : ∀ x y, ⟪T x,y⟫ = F.form a x y) :
    ‖T‖ ≤ A*D := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
  intro x y hx hy
  rw [RCLike.re_to_real,ht x y]
  exact (le_abs_self _).trans (F.bound hA ha x y hx hy)

/-- A weak identity on all test vectors, including those away from the bubble.
The inner row is measured only inside the moving ball. The other row covers
all contributions that do not have this support property. -/
structure SplitTests (E Ω : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (D ν κ p s : ℝ) (z : ℝ → ℂ) (U : E →L[ℝ] E) where
  inner : Test E Ω D
  rest : Test E Ω D
  radius : Ω → ℝ
  support : ∀ᵐ ω ∂inner.μ, radius ω ∈ Icc 0 (innerRadius s)
  a : Ω → ℝ
  mi : AEStronglyMeasurable (fun w => κ*potential (lengthScale ν s) z (radius w) -
      κ*(lengthScale ν s * moment0 z)) inner.μ
  ma : AEStronglyMeasurable a rest.μ
  bound : ∀ᵐ ω ∂rest.μ, |a ω| ≤ D*s^(-1-p)
  pairing : ∀ x y, ⟪U x,y⟫ =
    inner.form (fun w => κ*potential (lengthScale ν s) z (radius w) -
      κ*(lengthScale ν s * moment0 z)) x y + rest.form a x y

theorem SplitTests.estimate {ν κ p s C : ℝ} {z : ℝ → ℂ} {U : E →L[ℝ] E}
    (F : SplitTests E Ω D ν κ p s z U)
    (hD : 0 ≤ D) (hk : 0 ≤ κ) (hc : 0 ≤ C) (hs : 1 ≤ s)
    (hp : p ≤ 3/(4*ν)) (herr : ∀ R ∈ Icc 0 (innerRadius s),
      ‖error (lengthScale ν s) z R‖ ≤ C*s^(-1-3/(4*ν))) :
    ‖U‖ ≤ (κ*C+D)*D*s^(-1-p) := by
  have hs' := zero_lt_one.trans_le hs
  have hb : ∀ᵐ ω ∂F.inner.μ, |κ*potential (lengthScale ν s) z (F.radius ω) -
      κ*(lengthScale ν s * moment0 z)| ≤ κ*(C*s^(-1-p)) := by
    filter_upwards [F.support] with w hw
    rw [← mul_sub,abs_mul,abs_of_nonneg hk,← Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ hk
    exact (herr _ hw).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith)) hc)
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
  intro x y hx hy
  rw [RCLike.re_to_real,F.pairing x y]
  have h1 := F.inner.bound (by positivity) hb x y hx hy
  have h2 := F.rest.bound (by positivity) F.bound x y hx hy
  exact (add_le_add ((le_abs_self _).trans h1) ((le_abs_self _).trans h2)).trans_eq (by ring)

#print axioms Test.bound
#print axioms Test.finite
#print axioms of_tests
#print axioms SplitTests.estimate
end HBL.V7.Item46
