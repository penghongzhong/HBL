import HBL.V7.Original34TerminalCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Concentration of the energy of a dilated three-dimensional gradient.
No choice of phase is needed, only the almost everywhere density formula. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item50Mass

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev E := EuclideanSpace ℂ (Fin 3)
abbrev H := MeasureTheory.Lp E 2 (volume : Measure X)

theorem square (W : H) : (∫ x : X, ‖W x‖^2) = ‖W‖^2 := by
  rw [← real_inner_self_eq_norm_sq W, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem weighted {a : ℝ} (hp : 0 < a) {B W : H}
    (hd : ∀ᵐ x : X, ‖B x‖^2 = a⁻¹ ^3 * ‖W (a⁻¹ • x)‖^2) (φ : X → ℝ) :
    (∫ x : X, φ x * ‖B x‖^2) = ∫ y : X, φ (a • y) * ‖W y‖^2 := by
  let f := fun y : X => φ (a • y) * ‖W y‖^2
  calc
    _ = ∫ x : X, a⁻¹ ^3 * f (a⁻¹ • x) := by
      apply integral_congr_ae
      filter_upwards [hd] with x hx
      rw [hx, show f (a⁻¹ • x) = φ x * ‖W (a⁻¹ • x)‖^2 by
        unfold f; rw [smul_inv_smul₀ hp.ne']]
      ring
    _ = ∫ y : X, f y := by
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hp.le,
        show Module.finrank ℝ X = 3 by simp [X], smul_eq_mul, ← mul_assoc, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), one_mul]

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {B : ι → H} {W : H}

theorem fixed (hp : ∀ᶠ t in l, 0 < a t)
    (hd : ∀ᶠ t in l, ∀ᵐ x : X, ‖B t x‖^2 = (a t)⁻¹ ^3 * ‖W ((a t)⁻¹ • x)‖^2) :
    ∀ᶠ t in l, ‖B t‖ = ‖W‖ := by
  filter_upwards [hp,hd] with t ht h
  have hh := weighted ht h (fun _ => 1)
  simp only [one_mul,square] at hh
  nlinarith [norm_nonneg (B t),norm_nonneg W]

theorem mass [l.IsCountablyGenerated] (ha : Tendsto a l (𝓝 0))
    (hp : ∀ᶠ t in l, 0 < a t)
    (hd : ∀ᶠ t in l, ∀ᵐ x : X, ‖B t x‖^2 = (a t)⁻¹ ^3 * ‖W ((a t)⁻¹ • x)‖^2)
    (φ : X → ℝ) (hc : Continuous φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    Tendsto (fun t => ∫ x : X, φ x * ‖B t x‖^2) l (𝓝 (φ 0 * ‖W‖^2)) := by
  have hi : Integrable (fun y : X => ‖W y‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp W).aestronglyMeasurable).mp (Lp.memLp W)
  have hm (t : ι) : AEStronglyMeasurable (fun y : X => φ (a t • y) * ‖W y‖^2) volume :=
    (show Continuous (fun y : X => φ (a t • y)) by fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  have hb (t : ι) (y : X) : ‖φ (a t • y) * ‖W y‖^2‖ ≤ C * ‖W y‖^2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖W y‖)]
    exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)
  have hl (y : X) : Tendsto (fun t => φ (a t • y) * ‖W y‖^2) l (𝓝 (φ 0 * ‖W y‖^2)) := by
    have hy : Tendsto (fun t => a t • y) l (𝓝 (0:X)) := by
      simpa only [zero_smul] using ha.smul (tendsto_const_nhds (x := y))
    exact (hc.continuousAt.tendsto.comp hy).mul_const _
  have hv := tendsto_integral_filter_of_dominated_convergence
    (F := fun t y => φ (a t • y) * ‖W y‖^2) (f := fun y => φ 0 * ‖W y‖^2)
    (fun y => C * ‖W y‖^2) (Eventually.of_forall hm)
    (Eventually.of_forall fun t => Eventually.of_forall (hb t)) (hi.const_mul C)
    (Eventually.of_forall hl)
  rw [integral_const_mul,square] at hv
  refine hv.congr' ?_
  filter_upwards [hp,hd] with t ht h
  exact (weighted ht h φ).symm

#print axioms square
#print axioms weighted
#print axioms fixed
#print axioms mass
end HBL.V7.Item50Mass
