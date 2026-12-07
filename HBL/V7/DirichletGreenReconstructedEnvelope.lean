import HBL.V7.DirichletGreenActualNonlocal
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.DirichletGreenReconstructedEnvelope
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.V7.DirichletGreenActualSlope HBL.V7.DirichletGreenActualNonlocal

/-- A differentiable Dirichlet representative with continuous derivative
and the forced exterior quadratic limit has the global pointwise
envelope needed for the actual nonlocal limit. -/
theorem envelope_of_dirichlet_and_quadratic_limit (a : ℝ → ℝ) (A : ℝ)
    (hzero : a 0 = 0) (hd : Differentiable ℝ a)
    (hc : Continuous (deriv a))
    (hlim : Tendsto (fun r => a r/r^2) atTop (𝓝 A)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r > 0, |a r| ≤ M*r*Real.sqrt (1+r^2) := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
  let R := max N 1
  have hR : 0 ≤ R := zero_le_one.trans (le_max_right N 1)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) R) hc.continuousOn
  let M := max (max D 0) (|A|+1)
  have hM : 0 ≤ M := (le_max_right D 0).trans (le_max_left _ _)
  have hDM : D ≤ M := (le_max_left D 0).trans (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro r hr
  have hs := Real.sq_sqrt (show 0 ≤ 1+r^2 by positivity)
  have hs0 := Real.sqrt_nonneg (1+r^2)
  have hs1 : 1 ≤ Real.sqrt (1+r^2) := by nlinarith [sq_nonneg r]
  have hsr : r ≤ Real.sqrt (1+r^2) := by nlinarith
  by_cases h : r ≤ R
  · have hb := (convex_Icc (0:ℝ) R).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hd x) hD
      (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl,hR⟩)
      (show r ∈ Icc 0 R from ⟨hr.le,h⟩)
    rw [hzero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos hr] at hb
    calc
      |a r| ≤ D*r := hb
      _ ≤ M*r := mul_le_mul_of_nonneg_right hDM hr.le
      _ = M*r*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hM hr.le)
  · have ht := hN r ((le_max_left N 1).trans (le_of_lt (lt_of_not_ge h)))
    rw [Real.dist_eq] at ht
    have hb : |a r/r^2| ≤ |A|+1 := by
      calc
        _ = |(a r/r^2-A)+A| := by rw [sub_add_cancel]
        _ ≤ |a r/r^2-A|+|A| := abs_add_le _ _
        _ ≤ _ := by linarith
    rw [abs_div,abs_of_nonneg (sq_nonneg r)] at hb
    have hq := (div_le_iff₀ (show 0 < r^2 by positivity)).1 hb
    calc
      |a r| ≤ (|A|+1)*r^2 := hq
      _ ≤ M*r^2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r)
      _ = M*r*r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsr (mul_nonneg hM hr.le)

/-- Remove the independent global envelope and measurability hypotheses
from the previous actual-source refined limit, by using the regularity
of the same Dirichlet representative. -/
theorem reconstructed_refined_tail_of_C1 (a g : ℝ → ℝ) (ω ell : ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure)
    (hzero : a 0 = 0) (hd : Differentiable ℝ a)
    (hc : Continuous (deriv a))
    (hExterior : ∀ᶠ r in atTop,
      a r = -ω/2*r^2+ell*r-5*ω*Real.log r+halfLineMinGreen g r)
    (hSourceIdentity : ∀ᶠ r in atTop,
      g r = ω*resonanceMinus r + 3*potential r*a r + nonlocalApply a r - ω + 5*ω/r^2) :
    Tendsto (fun r => r*(a r-(-ω/2*r^2+ell*r-5*ω*Real.log r+
      (∫ t, t*g t ∂halfLineMeasure))))
      atTop (𝓝 (hartreeKappa*ω*Real.pi^3-9*ell/2)) := by
  obtain ⟨M,hM,hP⟩ := envelope_of_dirichlet_and_quadratic_limit a (-ω/2)
    hzero hd hc (reconstructed_real_quadratic_coefficient a g ω ell hg hm hExterior)
  exact reconstructed_refined_tail_from_actual_source a g ω ell M hg hm
    hd.continuous.aemeasurable hM hP hExterior hSourceIdentity

#print axioms envelope_of_dirichlet_and_quadratic_limit
#print axioms reconstructed_refined_tail_of_C1
end HBL.V7.DirichletGreenReconstructedEnvelope
