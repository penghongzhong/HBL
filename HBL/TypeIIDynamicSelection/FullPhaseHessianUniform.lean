import HBL.TypeIIDynamicSelection.FullPhaseHessian
import Mathlib.Tactic

/-! A uniform second-order bound for the full Hartree phase Hessian in
the weighted pointwise norm. The envelope of a varying cutoff is explicit. -/
noncomputable section
open MeasureTheory Set
namespace HBL.TypeIIDynamicSelection.FullPhaseHessianUniform
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.FullPhaseHessian
open scoped BigOperators

private def node (j : Fin 7) : ℝ := (j.val : ℝ) - 3

/-- Coefficients of the degree-six Lagrange interpolation formula after
subtracting its constant and linear coefficients and dividing by t². -/
private def weight (t : ℝ) : Fin 7 → ℝ := ![
  (t^4 - 3*t^3 - 5*t^2 + 15*t + 4)/720,
  (-t^4 + 2*t^3 + 10*t^2 - 20*t - 9)/120,
  (t^4 - t^3 - 13*t^2 + 13*t + 36)/48,
  (-t^4 + 14*t^2 - 49)/36,
  (t^4 + t^3 - 13*t^2 - 13*t + 36)/48,
  (-t^4 - 2*t^3 + 10*t^2 + 20*t - 9)/120,
  (t^4 + 3*t^3 - 5*t^2 - 15*t + 4)/720]

private theorem weight_identity (P : ℝ → ℂ) (a d e f g k m : ℂ)
    (hp : ∀ b : ℝ, P b = a + b * (d + b * (e + b * (f + b * (g + b * (k + b * m)))))) (b : ℝ) :
    P b - a - b * d = (b:ℂ)^2 * ∑ j : Fin 7, (weight b j : ℂ) * P (node j) := by
  simp only [hp, Fin.sum_univ_succ]
  norm_num [weight, node]
  push_cast
  ring

private theorem interpolation_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : ℝ → ℂ) (a d e f g k m : ℂ),
      (∀ b : ℝ, P b = a + b * (d + b * (e + b * (f + b * (g + b * (k + b * m)))))) →
      ∀ (M : ℝ), (∀ j : Fin 7, ‖P (node j)‖ ≤ M) → ∀ b : ℝ, |b| ≤ 1 →
      ‖P b - a - b * d‖ ≤ b ^ 2 * (K * M) := by
  let S (b : ℝ) := ∑ j : Fin 7, |weight b j|
  have hc : Continuous S := by
    apply continuous_finset_sum
    intro j _
    fin_cases j <;> simp [weight] <;> fun_prop
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max N 0, le_max_right _ _, fun P a d e f g k m hp M hM b hb => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hs : S b ≤ max N 0 := (le_abs_self _).trans ((hN b (abs_le.mp hb)).trans (le_max_left _ _))
  rw [weight_identity P a d e f g k m hp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ∑ j : Fin 7, ‖(weight b j : ℂ) * P (node j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 7, |weight b j| * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
    _ = S b * M := by simp only [S, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hM0

private theorem global_linear_bound (U h : ℝ → ℂ) (hU : Measurable U) (hh : Measurable h)
    (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hUB : ∀ x : ℝ, 0 < x → ‖U x‖ ≤ M * bubble x)
    (hhB : ∀ x : ℝ, 0 < x → ‖h x‖ ≤ E * bubble x) (r : ℝ) (hr : 0 < r) :
    ‖actualHartreeComplexLinearization U h r‖ ≤ 21 * M ^ 6 * E * bubble r ^ 5 := by
  have hW (x : ℝ) : 0 ≤ bubble x := by unfold bubble; positivity
  have hpoly (x : ℝ) (hx : 0 < x) := actual_Hartree_complex_Taylor_polynomial_bounds (U x) (h x)
    (mul_nonneg hM (hW x)) (mul_nonneg hE (hW x)) (hUB x hx) (hhB x hx)
  have hb0 (x : ℝ) (hx : 0 < x) : |‖U x‖ ^ 4| ≤ M ^ 4 * bubble x ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hUB x hx) 4
  have hb1 (x : ℝ) (hx : 0 < x) : |actualHartreeComplexDensityLinear (U x) (h x)| ≤
      (4 * M^3 * E) * bubble x ^ 4 := (hpoly x hx).1.trans_eq (by ring)
  have hm : Measurable (fun x => actualHartreeComplexDensityLinear (U x) (h x)) := by
    unfold actualHartreeComplexDensityLinear actualHartreeComplexRealPair
    fun_prop
  have hA := (actual_Hartree_bubble_four_potential_domination _ (hU.norm.pow_const 4)
    (show 0 ≤ M ^ 4 by positivity) hb0 hr).2
  have hD := (actual_Hartree_bubble_four_potential_domination _ hm (by positivity) hb1 hr).2
  have wr := hW r
  have hc := (hpoly r hr).2.2.1
  have hq := (hpoly r hr).2.2.2.1
  unfold actualHartreeComplexLinearization
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul hA hq (norm_nonneg _) (by positivity))
    (mul_le_mul hD hc (norm_nonneg _) (by positivity))).trans_eq (by ring)

/-- For |b|M ≤ 1 the whole complex remainder has a weighted uniform bound.
The positive envelope M may vary with a cutoff, and E is linear in the test. -/
theorem uniform_quadratic_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ → ℝ) (h : ℝ → ℂ)
      (_ : Continuous B) (_ : HasCompactSupport B) (_ : Continuous h) (_ : HasCompactSupport h)
      (M E : ℝ) (_ : 0 < M) (_ : 0 ≤ E),
      (∀ x : ℝ, 0 < x → |B x| ≤ M * bubble x) →
      (∀ x : ℝ, 0 < x → ‖h x‖ ≤ E * bubble x) →
      ∀ b : ℝ, |b| * M ≤ 1 → ∀ r : ℝ, 0 < r →
      ‖actualHartreeComplexLinearization (background B b) h r -
        actualHartreeComplexLinearization (fun x => (bubble x : ℂ)) h r -
        (b : ℂ) * firstVariation B h r‖ ≤ C * b ^ 2 * M ^ 2 * E * bubble r ^ 5 := by
  obtain ⟨K, hK, hi⟩ := interpolation_bound
  refine ⟨K * (21 * 4^6), by positivity, fun B h hB sB hh sh M E hM hE Bbd hbd b hb r hr => ?_⟩
  obtain ⟨a₂, a₃, a₄, a₅, a₆, hp⟩ := degree_six_model B h hB sB hh sh r hr
  let A := actualHartreeComplexLinearization (fun x => (bubble x : ℂ)) h r
  let D := firstVariation B h r
  let P (t : ℝ) := actualHartreeComplexLinearization (background B (t/M)) h r
  have mn : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have polys (t : ℝ) : P t = A + t * (D * (M:ℂ)⁻¹ + t * (a₂ * ((M:ℂ)⁻¹)^2 + t * (a₃ * ((M:ℂ)⁻¹)^3 +
      t * (a₄ * ((M:ℂ)⁻¹)^4 + t * (a₅ * ((M:ℂ)⁻¹)^5 + t * (a₆ * ((M:ℂ)⁻¹)^6)))))) := by
    dsimp only [P, A, D]
    rw [hp (t/M), Complex.ofReal_div]
    rw [div_eq_mul_inv]
    ring
  have samples (j : Fin 7) : ‖P (node j)‖ ≤ 21 * 4 ^ 6 * E * bubble r ^ 5 := by
    apply global_linear_bound _ h _ hh.measurable 4 E (by norm_num) hE _ hbd r hr
    · have wb : Continuous bubble := by unfold bubble; fun_prop (discharger := intros; positivity)
      apply Continuous.measurable
      have eq (x : ℝ) : background B (node j / M) x = (bubble x : ℂ) +
          ((((node j / M) * B x : ℝ) : ℂ) * Complex.I) := by apply Complex.ext <;> simp [background]
      change Continuous (fun x => background B (node j / M) x)
      simp only [eq]
      fun_prop
    · intro x hx
      have hW : 0 ≤ bubble x := by unfold bubble; positivity
      have hn : |node j| ≤ 3 := by fin_cases j <;> norm_num [node]
      have he : |(node j / M) * B x| ≤ 3 * bubble x := by
        rw [abs_mul, abs_div, abs_of_pos hM]
        calc
          _ ≤ (|node j| / M) * (M * bubble x) :=
            mul_le_mul_of_nonneg_left (Bbd x hx) (by positivity)
          _ = |node j| * bubble x := by field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hn hW
      have hu : background B (node j / M) x = (bubble x : ℂ) +
          (((node j / M) * B x : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [background]
      rw [hu]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hW]
      linarith
  have hb' : |b * M| ≤ 1 := by simpa only [abs_mul, abs_of_pos hM] using hb
  have H := hi P _ _ _ _ _ _ _ polys _ samples (b*M) hb'
  have hpnt : P (b*M) = actualHartreeComplexLinearization (background B b) h r := by
    dsimp [P]
    rw [mul_div_cancel_right₀ b hM.ne']
  have hterm : ((b*M:ℝ):ℂ) * (D * (M:ℂ)⁻¹) = (b:ℂ) * D := by
    push_cast
    field_simp
    all_goals ring
  rw [hpnt, hterm] at H
  exact H.trans_eq (by ring)

#print axioms uniform_quadratic_envelope
end HBL.TypeIIDynamicSelection.FullPhaseHessianUniform
