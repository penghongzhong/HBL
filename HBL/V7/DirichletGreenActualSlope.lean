import HBL.V7.DirichletGreenCubicLimit
import HBL.InnerReconstruction.GreenLimit
import HBL.MonopoleLogCharge

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.DirichletGreenActualSlope
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

/-- The same exterior Green reconstruction has the full constant
tail without assuming a cubic source expansion. -/
theorem reconstructed_real_constant_tail (a g : ℝ → ℝ) (ω ell : ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure)
    (hExterior : ∀ᶠ r in atTop,
      a r = -ω/2*r^2+ell*r-5*ω*Real.log r+halfLineMinGreen g r) :
    Tendsto (fun r => a r-(-ω/2*r^2+ell*r-5*ω*Real.log r))
      atTop (𝓝 (∫ t, t*g t ∂halfLineMeasure)) := by
  apply (halfLineMinGreen_tendsto_firstMoment g hg hm).congr'
  filter_upwards [hExterior] with r hr
  rw [hr]
  ring

/-- The affine slope required by the original nonlocal cubic expansion
is a consequence of the actual Green representation, not a separate
assumption on the reconstructed real solution. -/
theorem reconstructed_real_affine_slope (a g : ℝ → ℝ) (ω ell : ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure)
    (hExterior : ∀ᶠ r in atTop,
      a r = -ω/2*r^2+ell*r-5*ω*Real.log r+halfLineMinGreen g r) :
    Tendsto (fun r => (a r+ω/2*r^2)/r) atTop (𝓝 ell) := by
  have hG := (halfLineMinGreen_tendsto_firstMoment g hg hm).mul
    tendsto_inv_atTop_zero
  have h0 : Tendsto (fun r => halfLineMinGreen g r*r⁻¹) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using hG
  have hlog : Tendsto (fun r : ℝ => (-5*ω)*(Real.log r/r)) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using log_div_self_tendsto_zero.const_mul (-5*ω)
  have h : Tendsto (fun r : ℝ => ell+(-5*ω)*(Real.log r/r)+
      halfLineMinGreen g r*r⁻¹) atTop (𝓝 ell) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hlog).add h0
  apply h.congr'
  filter_upwards [hExterior,eventually_gt_atTop (0:ℝ)] with r hr hp
  rw [hr]
  field_simp [hp.ne'] <;> ring

/-- Consequently the quadratic growth coefficient is forced too. -/
theorem reconstructed_real_quadratic_coefficient (a g : ℝ → ℝ) (ω ell : ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure)
    (hExterior : ∀ᶠ r in atTop,
      a r = -ω/2*r^2+ell*r-5*ω*Real.log r+halfLineMinGreen g r) :
    Tendsto (fun r => a r/r^2) atTop (𝓝 (-ω/2)) := by
  have h := ((reconstructed_real_affine_slope a g ω ell hg hm hExterior).mul
    tendsto_inv_atTop_zero).sub_const (ω/2)
  have h0 : Tendsto (fun r => ((a r+ω/2*r^2)/r)*r⁻¹-ω/2)
      atTop (𝓝 (-ω/2)) := by
    simpa only [mul_zero,zero_sub,neg_div] using h
  apply h0.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  field_simp [hr.ne'] <;> ring

#print axioms reconstructed_real_constant_tail
#print axioms reconstructed_real_affine_slope
#print axioms reconstructed_real_quadratic_coefficient
end HBL.V7.DirichletGreenActualSlope
