import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! A necessary compatibility condition for the imaginary equation at a constant
modulation parameter and zero phase velocity, obtained by testing in a fixed
spatial annulus. All real limits below are limits at positive infinity. -/

noncomputable section
open Filter Set
open scoped Topology

namespace HBL.TypeIIDynamicSelection

/-- A nonzero limit for the logarithmically scaled derivative excludes every
finite limit of the tested coordinate. The argument compares the endpoints
of one late interval `[S, 2*S]` using the mean value theorem. -/
theorem weak_test_nonzero_scaled_derivative_precludes_limit
    (A v : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (hv : ∀ᶠ t : ℝ in atTop, HasDerivAt A (v t) t)
    (hscaled : Tendsto (fun t => t * v t) atTop (𝓝 c)) (L : ℝ) :
    ¬ Tendsto A atTop (𝓝 L) := by
  intro hlim
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hlarge : ∀ᶠ t : ℝ in atTop, |c| / 2 < |t * v t| :=
    (tendsto_order.1 hscaled.abs).1 _ (by linarith)
  have hnear : ∀ᶠ t : ℝ in atTop, |A t - L| < |c| / 16 := by
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp hlim) (|c| / 16) (by positivity)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hv.and (hlarge.and hnear))
  let x : ℝ := max S 1
  have hSx : S ≤ x := le_max_left _ _
  have hx1 : 1 ≤ x := le_max_right _ _
  have hx : 0 < x := by linarith
  have hx2 : x < 2 * x := by linarith
  obtain ⟨z, hz, hm⟩ := exists_hasDerivAt_eq_slope A v hx2
    (fun t ht => (hS t (le_trans hSx ht.1)).1.continuousAt.continuousWithinAt)
    (fun t ht => (hS t (le_trans hSx ht.1.le)).1)
  rw [show 2 * x - x = x by ring] at hm
  have hprod := (eq_div_iff hx.ne').mp hm
  have hdiff : |A (2 * x) - A x| < |c| / 8 := by
    have hfirst := (hS (2 * x) (hSx.trans hx2.le)).2.2
    have hsecond := (hS x hSx).2.2
    have htriangle : |A (2 * x) - A x| ≤ |A (2 * x) - L| + |A x - L| := by
      simpa only [Real.dist_eq] using (dist_triangle_right (A (2 * x)) (A x) L)
    linarith
  have hzpos : 0 < z := hx.trans hz.1
  have hbound : |z * v z| ≤ 2 * |A (2 * x) - A x| := calc
    |z * v z| = z * |v z| := by rw [abs_mul, abs_of_pos hzpos]
    _ ≤ (2 * x) * |v z| := mul_le_mul_of_nonneg_right hz.2.le (abs_nonneg _)
    _ = 2 * |v z * x| := by rw [abs_mul, abs_of_pos hx]; ring
    _ = 2 * |A (2 * x) - A x| := by rw [hprod]
  have hlower := (hS z (hSx.trans hz.1.le)).2.1
  linarith

/-- For a tested balance at constant parameter and zero phase velocity, an
actual `β/s` dilation with nonzero limiting test and an `o(1/s)` error
preclude a finite terminal value of the real coordinate. -/
theorem weak_test_hessian_drift_precludes_limit
    (A b D E : ℝ → ℝ) {β d : ℝ} (hβ : 0 < β) (hd : d ≠ 0)
    (hA : ∀ᶠ t : ℝ in atTop, DifferentiableAt ℝ A t)
    (hbalance : ∀ᶠ t : ℝ in atTop, deriv A t + b t * D t + E t = 0)
    (hb : Tendsto (fun t => t * b t) atTop (𝓝 β))
    (hD : Tendsto D atTop (𝓝 d))
    (hE : Tendsto (fun t => t * E t) atTop (𝓝 0)) (L : ℝ) :
    ¬ Tendsto A atTop (𝓝 L) := by
  have hprod : Tendsto (fun t => -((t * b t) * D t + t * E t))
      atTop (𝓝 (-(β * d))) := by
    simpa only [add_zero] using ((hb.mul hD).add hE).neg
  apply weak_test_nonzero_scaled_derivative_precludes_limit A (deriv A)
    (neg_ne_zero.mpr (mul_ne_zero hβ.ne' hd)) _ _ L
  · filter_upwards [hA] with t ht using ht.hasDerivAt
  · apply hprod.congr'
    filter_upwards [hbalance] with t ht
    have heq : deriv A t = -(b t * D t + E t) := by linarith
    rw [heq]
    ring

/-- The exact clock is a special case of the asymptotic one. -/
theorem weak_test_exact_inverse_clock_precludes_limit
    (A D E : ℝ → ℝ) {β d : ℝ} (hβ : 0 < β) (hd : d ≠ 0)
    (hA : ∀ᶠ t : ℝ in atTop, DifferentiableAt ℝ A t)
    (hbalance : ∀ᶠ t : ℝ in atTop, deriv A t + (β / t) * D t + E t = 0)
    (hD : Tendsto D atTop (𝓝 d))
    (hE : Tendsto (fun t => t * E t) atTop (𝓝 0)) (L : ℝ) :
    ¬ Tendsto A atTop (𝓝 L) := by
  apply weak_test_hessian_drift_precludes_limit A (fun t => β / t) D E
    hβ hd hA hbalance _ hD hE L
  apply (tendsto_const_nhds (x := β)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp

end HBL.TypeIIDynamicSelection

#print axioms HBL.TypeIIDynamicSelection.weak_test_hessian_drift_precludes_limit
#print axioms HBL.TypeIIDynamicSelection.weak_test_exact_inverse_clock_precludes_limit
