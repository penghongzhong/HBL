import HBL.V7.Item14CartesianScaling

/-! Real directional differentiability of the physical inverse-square Hartree term.
The potential along a real line is a quartic polynomial. Its five interpolation
values are genuine absolutely convergent integrals. -/

noncomputable section
open MeasureTheory
namespace HBL.V7.Item14
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private theorem quartic_norm_bound (a b : ℂ) :
    ‖a + b‖ ^ 4 ≤ 16 * (‖a‖ ^ 4 + ‖b‖ ^ 4) := by
  rcases le_total ‖a‖ ‖b‖ with h | h
  · have hh : ‖a + b‖ ≤ 2 * ‖b‖ := (norm_add_le a b).trans (by linarith)
    have hp := pow_le_pow_left₀ (norm_nonneg _) hh 4
    nlinarith [pow_nonneg (norm_nonneg a) 4]
  · have hh : ‖a + b‖ ≤ 2 * ‖a‖ := (norm_add_le a b).trans (by linarith)
    have hp := pow_le_pow_left₀ (norm_nonneg _) hh 4
    nlinarith [pow_nonneg (norm_nonneg b) 4]

/-- Every potential on the line is absolutely integrable at the given spatial point. -/
theorem densityRow_direction_integrable (v w : Field) (x : X)
    (hvCont : Continuous v) (hwCont : Continuous w)
    (hv : Integrable (densityRow v x)) (hw : Integrable (densityRow w x)) (t : ℝ) :
    Integrable (densityRow (fun y => v y + (t : ℂ) * w y) x) := by
  refine ((hv.fun_add (hw.const_mul (‖(t : ℂ)‖ ^ 4))).const_mul 16).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have hs : Measurable (fun y : X => y - x) := measurable_id.sub measurable_const
    have hc : Continuous (fun y : X => v y + (t : ℂ) * w y) :=
      hvCont.add (continuous_const.mul hwCont)
    exact (hs.norm.pow_const 2).inv.mul (hc.measurable.norm.pow_const 4)
  · filter_upwards with y
    have hk : 0 ≤ physicalHartreeKernel (y - x) := inv_nonneg.mpr (sq_nonneg _)
    have hp := mul_le_mul_of_nonneg_left
      (quartic_norm_bound (v y) ((t : ℂ) * w y)) hk
    change ‖physicalHartreeKernel (y - x) * ‖v y + (t : ℂ) * w y‖ ^ 4‖ ≤
      16 * (densityRow v x y + ‖(t : ℂ)‖ ^ 4 * densityRow w x y)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk
      (pow_nonneg (norm_nonneg (v y + (t : ℂ) * w y)) 4))]
    unfold densityRow
    rw [norm_mul, mul_pow] at hp
    exact hp.trans_eq (by ring)

private theorem norm_sq_real_line (a b : ℂ) (t : ℝ) :
    ‖a + (t : ℂ) * b‖ ^ 2 =
      (a.re^2 + a.im^2) + t * (2 * (a.re * b.re + a.im * b.im)) +
      t^2 * (b.re^2 + b.im^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Lagrange interpolation at 0, 1, -1, 2, -2. -/
private def interpolateQuartic (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((t - 1) * (t + 1) * (t - 2) * (t + 2) / 4) * f 0 +
  (-(t + 2) * (t + 1) * t * (t - 2) / 6) * f 1 +
  (-(t + 2) * t * (t - 1) * (t - 2) / 6) * f (-1) +
  ((t + 2) * (t + 1) * t * (t - 1) / 24) * f 2 +
  ((t + 1) * t * (t - 1) * (t - 2) / 24) * f (-2)

set_option maxHeartbeats 600000 in
private theorem interpolate_sq_quadratic (k a b c t : ℝ) :
    k * (a + t * b + t^2 * c)^2 =
      interpolateQuartic (fun s => k * (a + s * b + s^2 * c)^2) t := by
  unfold interpolateQuartic
  ring

private theorem interpolate_norm_four (k : ℝ) (a b : ℂ) (t : ℝ) :
    k * ‖a + (t : ℂ) * b‖^4 =
      interpolateQuartic (fun s => k * ‖a + (s : ℂ) * b‖^4) t := by
  have he (s : ℝ) : ‖a + (s : ℂ) * b‖^4 = (‖a + (s : ℂ) * b‖^2)^2 := by ring
  simp_rw [he, norm_sq_real_line]
  exact interpolate_sq_quadratic _ _ _ _ _

private theorem integral_interpolateQuartic (D : ℝ → X → ℝ)
    (hi : ∀ s, Integrable (D s)) (t : ℝ) :
    (∫ y : X, interpolateQuartic (fun s => D s y) t) =
      interpolateQuartic (fun s => ∫ y : X, D s y) t := by
  have h0 := (hi 0).const_mul ((t - 1) * (t + 1) * (t - 2) * (t + 2) / 4)
  have h1 := (hi 1).const_mul (-(t + 2) * (t + 1) * t * (t - 2) / 6)
  have hn1 := (hi (-1)).const_mul (-(t + 2) * t * (t - 1) * (t - 2) / 6)
  have h2 := (hi 2).const_mul ((t + 2) * (t + 1) * t * (t - 1) / 24)
  have hn2 := (hi (-2)).const_mul ((t + 1) * t * (t - 1) * (t - 2) / 24)
  unfold interpolateQuartic
  rw [integral_add (((h0.fun_add h1).fun_add hn1).fun_add h2) hn2,
    integral_add ((h0.fun_add h1).fun_add hn1) h2, integral_add (h0.fun_add h1) hn1,
    integral_add h0 h1]
  simp only [integral_const_mul]

/-- The full Hartree potential, including the actual kernel and volume integral,
is differentiable at every real parameter along the line. -/
theorem potential_direction_differentiable (v w : Field) (x : X)
    (hvCont : Continuous v) (hwCont : Continuous w)
    (hv : Integrable (densityRow v x)) (hw : Integrable (densityRow w x)) :
    Differentiable ℝ (fun t : ℝ =>
      ∫ y : X, densityRow (fun z => v z + (t : ℂ) * w z) x y) := by
  let D : ℝ → X → ℝ := fun s => densityRow (fun z => v z + (s : ℂ) * w z) x
  have hi : ∀ s, Integrable (D s) :=
    densityRow_direction_integrable v w x hvCont hwCont hv hw
  have he : (fun t => ∫ y : X, D t y) =
      interpolateQuartic (fun s => ∫ y : X, D s y) := by
    funext t
    rw [← integral_interpolateQuartic D hi t]
    apply integral_congr_ae
    filter_upwards with y
    exact interpolate_norm_four (physicalHartreeKernel (y - x)) (v y) (w y) t
  change Differentiable ℝ (fun t => ∫ y : X, D t y)
  rw [he]
  unfold interpolateQuartic
  fun_prop

/-- Real directional differentiability, including the pointwise cubic factor. -/
theorem hartree_direction_differentiableAt (v w : Field) (x : X)
    (hvCont : Continuous v) (hwCont : Continuous w)
    (hv : Integrable (densityRow v x)) (hw : Integrable (densityRow w x)) :
    DifferentiableAt ℝ (fun t : ℝ => hartree (fun y => v y + (t : ℂ) * w y) x) 0 := by
  let p : ℝ → ℝ := fun t => ∫ y : X, densityRow (fun z => v z + (t : ℂ) * w z) x y
  have hp : DifferentiableAt ℝ p 0 :=
    (potential_direction_differentiable v w x hvCont hwCont hv hw) 0
  change DifferentiableAt ℝ (fun t : ℝ => ((hartreeKappa * p t : ℝ) : ℂ) *
    (‖v x + (t : ℂ) * w x‖^2 : ℝ) * (v x + (t : ℂ) * w x)) 0
  simp_rw [norm_sq_real_line]
  fun_prop

#print axioms densityRow_direction_integrable
#print axioms potential_direction_differentiable
#print axioms hartree_direction_differentiableAt

end HBL.V7.Item14
