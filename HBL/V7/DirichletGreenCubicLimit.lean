import HBL.V7.DirichletGreenCubicTail

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.DirichletGreenCubicLimit
open HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.V7.DirichletGreenCubicTail

/-- The quantitative Green tail estimate implies the actual asymptotic
limit of the same Green representative. -/
theorem green_cubic_tail_tendsto (g : ℝ → ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure) (C : ℝ)
    (hc : Tendsto (fun t => t^3*g t) atTop (𝓝 C)) :
    Tendsto (fun r => r*(halfLineMinGreen g r-(∫ t, t*g t ∂halfLineMeasure)))
      atTop (𝓝 (-C/2)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨R,hR⟩ := Metric.tendsto_atTop.1 hc ε hε
  refine ⟨max R 1, ?_⟩
  intro r hr
  have hp : 0 < r := zero_lt_one.trans_le ((le_max_right R 1).trans hr)
  have hb (t : ℝ) (ht : r < t) : |t^3*g t-C| ≤ ε := by
    have h := hR t ((le_max_left R 1).trans (hr.trans ht.le))
    rw [Real.dist_eq] at h
    exact h.le
  have he := green_cubic_tail_error g hg hm r C ε hp hε.le hb
  rw [Real.dist_eq]
  calc
    _ = |r*(halfLineMinGreen g r-(∫ t, t*g t ∂halfLineMeasure))+C/2| := by
      congr 1
      ring
    _ ≤ ε/2 := he
    _ < ε := by linarith

/-- The exterior affine model and the actual cubic source determine
the original manuscript's inverse-radius coefficient, for the same
reconstructed solution. No coefficient or limit for that solution is
assumed; the cubic limit is required on the actual source. -/
theorem reconstructed_real_refined_tail (a g : ℝ → ℝ) (ω ell κ : ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure)
    (hExterior : ∀ᶠ r in atTop,
      a r = -ω/2*r^2+ell*r-5*ω*Real.log r+halfLineMinGreen g r)
    (hSource : Tendsto (fun r => r^3*g r) atTop
      (𝓝 (9*ell-2*κ*ω*Real.pi^3))) :
    Tendsto (fun r => r*(a r-(-ω/2*r^2+ell*r-5*ω*Real.log r+
      (∫ t, t*g t ∂halfLineMeasure))))
      atTop (𝓝 (κ*ω*Real.pi^3-9*ell/2)) := by
  have h := green_cubic_tail_tendsto g hg hm
    (9*ell-2*κ*ω*Real.pi^3) hSource
  rw [show -(9*ell-2*κ*ω*Real.pi^3)/2 = κ*ω*Real.pi^3-9*ell/2 by ring] at h
  apply h.congr'
  filter_upwards [hExterior] with r hr
  rw [hr]
  ring

#print axioms green_cubic_tail_tendsto
#print axioms reconstructed_real_refined_tail
end HBL.V7.DirichletGreenCubicLimit
