import HBL.V7.DirichletGreenReconstructedEnvelope

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.DirichletGreenSmoothModel
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.V7.DirichletGreenReconstructedEnvelope

/-- The canonical reconstructed representative, with a smooth model
vanishing at the origin, has its own Dirichlet value and continuous
first derivative. No separate regularity of the solution is required. -/
theorem smooth_model_green_C1 (m g : ℝ → ℝ)
    (hm : ContDiff ℝ ∞ m) (hm0 : m 0 = 0)
    (hg : Integrable g halfLineMeasure) :
    (m 0 + halfLineMinGreen g 0 = 0) ∧
    Differentiable ℝ (fun r => m r + halfLineMinGreen g r) ∧
    Continuous (deriv (fun r => m r + halfLineMinGreen g r)) := by
  have hG := halfLineMinGreen_C1_of_integrable g hg
  obtain ⟨hmd,hmc⟩ := contDiff_infty_iff_deriv.mp hm
  have hD (r : ℝ) : HasDerivAt (fun t => m t + halfLineMinGreen g t)
      (deriv m r + halfLineL1GreenSlope g r) r := by
    exact (hmd r).hasDerivAt.add (hG.1 r)
  have hEq : deriv (fun r => m r + halfLineMinGreen g r) =
      (fun r => deriv m r + halfLineL1GreenSlope g r) := by
    funext r
    exact (hD r).deriv
  refine ⟨?_, fun r => (hD r).differentiableAt, ?_⟩
  · rw [hm0,halfLineMinGreen_zero,add_zero]
  · rw [hEq]
    exact hmc.continuous.add hG.2

/-- Exact refined tail for the actual model-plus-Green representative.
The exterior identity and regularity of the reconstructed solution
are consequences of the model; only the actual exterior source
identity remains to be supplied by the normalized inverse. -/
theorem smooth_model_green_refined_tail (m g : ℝ → ℝ) (omega ell : ℝ)
    (hm : ContDiff ℝ ∞ m) (hm0 : m 0 = 0)
    (hg : Integrable g halfLineMeasure)
    (hgm : Integrable (fun t => t*g t) halfLineMeasure)
    (hModel : ∀ᶠ r in atTop, m r = -omega/2*r^2+ell*r-5*omega*Real.log r)
    (hSource : ∀ᶠ r in atTop,
      g r = omega*resonanceMinus r +
        3*potential r*(m r+halfLineMinGreen g r) +
        nonlocalApply (fun t => m t+halfLineMinGreen g t) r - omega + 5*omega/r^2) :
    Tendsto (fun r => m r + halfLineMinGreen g r -
      (-omega/2*r^2+ell*r-5*omega*Real.log r))
      atTop (𝓝 (∫ t, t*g t ∂halfLineMeasure)) ∧
    Tendsto (fun r => r*(m r+halfLineMinGreen g r -
      (-omega/2*r^2+ell*r-5*omega*Real.log r+
        (∫ t, t*g t ∂halfLineMeasure))))
      atTop (𝓝 (hartreeKappa*omega*Real.pi^3-9*ell/2)) := by
  obtain ⟨hzero,hd,hc⟩ := smooth_model_green_C1 m g hm hm0 hg
  have hExterior : ∀ᶠ r in atTop,
      m r+halfLineMinGreen g r =
        -omega/2*r^2+ell*r-5*omega*Real.log r+halfLineMinGreen g r := by
    filter_upwards [hModel] with r hr
    rw [hr]
  exact ⟨HBL.V7.DirichletGreenActualSlope.reconstructed_real_constant_tail
    (fun r => m r+halfLineMinGreen g r) g omega ell hg hgm hExterior,
    reconstructed_refined_tail_of_C1
      (fun r => m r+halfLineMinGreen g r) g omega ell hg hgm
      hzero hd hc hExterior hSource⟩

#print axioms smooth_model_green_C1
#print axioms smooth_model_green_refined_tail
end HBL.V7.DirichletGreenSmoothModel
