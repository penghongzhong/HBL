import HBL.V7.DotItem16.Item16ActualTailLimit
import HBL.V7.DirichletGreenActualCubicSource

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.DirichletGreenActualNonlocal
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.V7.Item16Reuse HBL.V7.DirichletGreenActualSlope
open HBL.V7.DirichletGreenActualCubicSource HBL.V7.DirichletGreenCubicLimit

/-- Reuse the exact signed nonlocal operator limit proved in historical
item 16. The quadratic coefficient is obtained from the same Green
reconstruction, rather than assumed independently. -/
theorem reconstructed_nonlocal_limit (a g : ℝ → ℝ) (ω ell M : ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure)
    (ha : AEMeasurable a (volume.restrict (Ioi (0:ℝ))))
    (hM : 0 ≤ M) (hP : ∀ r > 0, |a r| ≤ M*r*Real.sqrt (1+r^2))
    (hExterior : ∀ᶠ r in atTop,
      a r = -ω/2*r^2+ell*r-5*ω*Real.log r+halfLineMinGreen g r) :
    Tendsto (fun r => r^3*nonlocalApply a r) atTop
      (𝓝 (-2*hartreeKappa*ω*Real.pi^3)) := by
  have h := original16_actual_operator_limit a ha M (-ω/2) hM hP
    (reconstructed_real_quadratic_coefficient a g ω ell hg hm hExterior)
  rw [show 4*hartreeKappa*(-ω/2)*Real.pi^3 = -2*hartreeKappa*ω*Real.pi^3 by ring] at h
  exact h

/-- The full refined real tail follows from the exact exterior identity
and original envelope, without an independent nonlocal asymptotic premise. -/
theorem reconstructed_refined_tail_from_actual_source (a g : ℝ → ℝ) (ω ell M : ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure)
    (ha : AEMeasurable a (volume.restrict (Ioi (0:ℝ))))
    (hM : 0 ≤ M) (hP : ∀ r > 0, |a r| ≤ M*r*Real.sqrt (1+r^2))
    (hExterior : ∀ᶠ r in atTop,
      a r = -ω/2*r^2+ell*r-5*ω*Real.log r+halfLineMinGreen g r)
    (hSourceIdentity : ∀ᶠ r in atTop,
      g r = ω*resonanceMinus r + 3*potential r*a r + nonlocalApply a r - ω + 5*ω/r^2) :
    Tendsto (fun r => r*(a r-(-ω/2*r^2+ell*r-5*ω*Real.log r+
      (∫ t, t*g t ∂halfLineMeasure))))
      atTop (𝓝 (hartreeKappa*ω*Real.pi^3-9*ell/2)) := by
  exact reconstructed_real_refined_tail a g ω ell hartreeKappa hg hm hExterior
    (reconstructed_actual_cubic_source a g ω ell hg hm hExterior hSourceIdentity
      (reconstructed_nonlocal_limit a g ω ell M hg hm ha hM hP hExterior))

#print axioms reconstructed_nonlocal_limit
#print axioms reconstructed_refined_tail_from_actual_source
end HBL.V7.DirichletGreenActualNonlocal
