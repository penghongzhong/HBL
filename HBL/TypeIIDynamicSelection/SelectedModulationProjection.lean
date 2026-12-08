import HBL.MonopoleComplexResidual
import HBL.ThresholdTestExistence

/-! Two-channel projection of the original renormalized radial Hartree equation.
All moments use the manuscript's fixed, normalized compact threshold tests. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection
open HBL.Modulation HBL.Modulation.Monopole

private abbrev supportMeasure := volume.restrict (Ioc (0 : ℝ) (Real.exp 1))

private def tested (ζ f : ℝ → ℝ) : Prop :=
  Integrable (fun r => ζ r * (r * f r)) supportMeasure

private abbrev moment (ζ f : ℝ → ℝ) :=
  compactThresholdPairing (Real.exp 1) ζ f

private theorem projected_row (ζ T D P F : ℝ → ℝ) (b ω : ℝ)
    (hT : tested ζ T) (hD : tested ζ D) (hP : tested ζ P)
    (h : ∀ r, 0 < r → F r = T r + b * D r + ω * P r) :
    moment ζ F = moment ζ T + b * moment ζ D + ω * moment ζ P := by
  unfold moment compactThresholdPairing radialU
  have he : (fun r => ζ r * (r * F r)) =ᵐ[supportMeasure]
      (fun r => ζ r * (r * T r) + b * (ζ r * (r * D r)) + ω * (ζ r * (r * P r))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [h r hr.1]
    ring
  have hTD : Integrable (fun r => ζ r * (r * T r) + b * (ζ r * (r * D r))) supportMeasure :=
    hT.add (hD.const_mul b)
  rw [integral_congr_ae he, integral_add hTD (hP.const_mul ω),
    integral_add hT (hD.const_mul b), integral_const_mul, integral_const_mul]

/-- Two real tested rows, ordered by the scale and phase orthogonality conditions. -/
def modulationRow (x y : ℝ → ℝ) : ℝ × ℝ :=
  (moment normalizedZetaPlus x, moment normalizedZetaMinus y)

def scaleColumn (v : ℝ → ℂ) : ℝ × ℝ :=
  modulationRow (fun r => (complexRadialDilation v r).re)
    (fun r => (complexRadialDilation v r).im)

def phaseColumn (v : ℝ → ℂ) : ℝ × ℝ :=
  modulationRow (fun r => (v r).im) (fun r => -(v r).re)

def physicalForcing (v : ℝ → ℂ) : ℝ × ℝ :=
  modulationRow (fun r => -(complexRadialLaplacian v r + complexRadialHartreeNonlinearity v r).im)
    (fun r => (complexRadialLaplacian v r + complexRadialHartreeNonlinearity v r).re)

def modulationArea (x y : ℝ × ℝ) : ℝ := x.1*y.2 - x.2*y.1

def selectedJacobian (v : ℝ → ℂ) : ℝ :=
  modulationArea (scaleColumn v) (phaseColumn v)

def selectedNumerator (v : ℝ → ℂ) : ℝ :=
  modulationArea (physicalForcing v) (phaseColumn v)

/-- Finite integrals of the time, scale, and phase columns on the compact
threshold support. The physical forcing is integrable by the equation. -/
structure ModulationMomentIntegrable (v vₛ : ℝ → ℂ) : Prop where
  timeRe : Integrable (fun r => normalizedZetaPlus r * (r * (vₛ r).re)) supportMeasure
  timeIm : Integrable (fun r => normalizedZetaMinus r * (r * (vₛ r).im)) supportMeasure
  scaleRe : Integrable (fun r => normalizedZetaPlus r * (r * (complexRadialDilation v r).re)) supportMeasure
  scaleIm : Integrable (fun r => normalizedZetaMinus r * (r * (complexRadialDilation v r).im)) supportMeasure
  phaseRe : Integrable (fun r => normalizedZetaPlus r * (r * (v r).im)) supportMeasure
  phaseIm : Integrable (fun r => normalizedZetaMinus r * (r * -(v r).re)) supportMeasure

/-- Actual radial Hartree with zero residual and tangent threshold
orthogonality determines the numerator, even at a singular tested matrix. -/
theorem physical_hartree_scale_projection (U : ℝ → ℝ → ℂ) (b ω s : ℝ)
    (hPDE : ∀ r, 0 < r → complexRadialRenormalizedResidual U b ω s r = 0)
    (hI : ModulationMomentIntegrable (U s) (fun r => deriv (fun t => U t r) s))
    (hOrth : modulationRow (fun r => (deriv (fun t => U t r) s).re)
      (fun r => (deriv (fun t => U t r) s).im) = (0, 0)) :
    selectedNumerator (U s) = b * selectedJacobian (U s) := by
  let H := fun r => complexRadialLaplacian (U s) r + complexRadialHartreeNonlinearity (U s) r
  let T := fun r => deriv (fun t => U t r) s
  let D := complexRadialDilation (U s)
  have hp := projected_row normalizedZetaPlus (fun r => (T r).re) (fun r => (D r).re)
    (fun r => (U s r).im) (fun r => -(H r).im) b ω hI.timeRe hI.scaleRe hI.phaseRe (by
      intro r hr
      have he := congrArg Complex.im (hPDE r hr)
      simp [complexRadialRenormalizedResidual, Complex.mul_re, Complex.mul_im] at he
      dsimp [T, D, H]
      linarith)
  have hm := projected_row normalizedZetaMinus (fun r => (T r).im) (fun r => (D r).im)
    (fun r => -(U s r).re) (fun r => (H r).re) b ω hI.timeIm hI.scaleIm hI.phaseIm (by
      intro r hr
      have he := congrArg Complex.re (hPDE r hr)
      simp [complexRadialRenormalizedResidual, Complex.mul_re, Complex.mul_im] at he
      dsimp [T, D, H]
      linarith)
  have p0 := congrArg Prod.fst hOrth
  have m0 := congrArg Prod.snd hOrth
  change moment normalizedZetaPlus (fun r => (T r).re) = 0 at p0
  change moment normalizedZetaMinus (fun r => (T r).im) = 0 at m0
  rw [p0, zero_add] at hp
  rw [m0, zero_add] at hm
  change moment _ (fun r => -(H r).im) * moment _ (fun r => -(U s r).re) -
      moment _ (fun r => (H r).re) * moment _ (fun r => (U s r).im) = _
  rw [hp, hm]
  change _ = b * (moment _ (fun r => (D r).re) * moment _ (fun r => -(U s r).re) -
      moment _ (fun r => (D r).im) * moment _ (fun r => (U s r).im))
  ring

/-- The derivative of the *scaled* numerator preserves cancellation between
the changing clock, physical forcing, and the moving two-channel determinant.
Time differentiability of b and omega is not required. -/
theorem projected_clock_mu_derivative (U : ℝ → ℝ → ℂ) (q b : ℝ → ℝ) (s N' D' : ℝ)
    (hproj : ∀ᶠ t in 𝓝 s, selectedNumerator (U t) = b t * selectedJacobian (U t))
    (hD : selectedJacobian (U s) ≠ 0)
    (hN' : HasDerivAt (fun t => q t * selectedNumerator (U t)) N' s)
    (hD' : HasDerivAt (fun t => selectedJacobian (U t)) D' s) :
    HasDerivAt (fun t => (2 * b t * q t - 1)/4)
      ((N' - q s * b s * D') / (2 * selectedJacobian (U s))) s := by
  have hns := hproj.self_of_nhds
  have hdiv := hN'.div hD' hD
  have hder := ((hdiv.const_mul 2).sub_const 1).div_const 4
  have heq : (fun t => (2 * b t * q t - 1)/4) =ᶠ[𝓝 s]
      (fun t => (2 * ((q t * selectedNumerator (U t)) / selectedJacobian (U t)) - 1)/4) := by
    filter_upwards [hproj, hD'.continuousAt.eventually_ne hD] with t hp hd
    rw [hp]
    field_simp <;> ring
  apply (hder.congr_of_eventuallyEq heq)
    |>.congr_deriv
  rw [hns]
  field_simp
  ring

/-- On a constrained orbit, differentiating the two fixed threshold pairings
forces the tested velocity to vanish. The hypotheses on these derivatives are
precisely the two interchanges of time derivative and compact test integral. -/
theorem modulation_tangent_of_fixed_moments (U : ℝ → ℝ → ℂ) (s : ℝ)
    (hfixed : ∀ᶠ t in 𝓝 s,
      modulationRow (fun r => (U t r).re) (fun r => (U t r).im) =
        (moment normalizedZetaPlus bubble, 0))
    (hp : HasDerivAt (fun t => moment normalizedZetaPlus (fun r => (U t r).re))
      (moment normalizedZetaPlus (fun r => (deriv (fun t => U t r) s).re)) s)
    (hm : HasDerivAt (fun t => moment normalizedZetaMinus (fun r => (U t r).im))
      (moment normalizedZetaMinus (fun r => (deriv (fun t => U t r) s).im)) s) :
    modulationRow (fun r => (deriv (fun t => U t r) s).re)
      (fun r => (deriv (fun t => U t r) s).im) = (0, 0) := by
  apply Prod.ext
  · apply hp.unique
    apply (hasDerivAt_const s (moment normalizedZetaPlus bubble)).congr_of_eventuallyEq
    filter_upwards [hfixed] with t ht using congrArg Prod.fst ht
  · apply hm.unique
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hfixed] with t ht using congrArg Prod.snd ht

/-- A source estimate for the single signed projected defect on the same
Hartree orbit bounds the actual mu derivative. No bound on b_s, and no
terminal value of mu, is inserted. -/
theorem hartree_projected_defect_controls_clock_drift
    (U : ℝ → ℝ → ℂ) (q b ω : ℝ → ℝ) (s N' D' B d : ℝ)
    (hPDE : ∀ᶠ t in 𝓝 s, ∀ r, 0 < r →
      complexRadialRenormalizedResidual U (b t) (ω t) t r = 0)
    (hI : ∀ᶠ t in 𝓝 s,
      ModulationMomentIntegrable (U t) (fun r => deriv (fun x => U x r) t))
    (hOrth : ∀ᶠ t in 𝓝 s, modulationRow (fun r => (deriv (fun x => U x r) t).re)
      (fun r => (deriv (fun x => U x r) t).im) = (0, 0))
    (hd : 0 < d) (hgap : d ≤ |selectedJacobian (U s)|)
    (hN' : HasDerivAt (fun t => q t * selectedNumerator (U t)) N' s)
    (hD' : HasDerivAt (fun t => selectedJacobian (U t)) D' s)
    (hB : |N' - q s * b s * D'| ≤ B) :
    |deriv (fun t => (2 * b t * q t - 1)/4) s| ≤ B / (2*d) := by
  have hproj : ∀ᶠ t in 𝓝 s, selectedNumerator (U t) = b t * selectedJacobian (U t) := by
    filter_upwards [hPDE, hI, hOrth] with t h1 h2 h3
    exact physical_hartree_scale_projection U (b t) (ω t) t h1 h2 h3
  have hn := abs_pos.mp (hd.trans_le hgap)
  rw [(projected_clock_mu_derivative U q b s N' D' hproj hn hN' hD').deriv,
    abs_div, abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div₀ ((abs_nonneg _).trans hB) hB (by positivity) (by linarith)

#print axioms modulation_tangent_of_fixed_moments
#print axioms physical_hartree_scale_projection
#print axioms projected_clock_mu_derivative
#print axioms hartree_projected_defect_controls_clock_drift
end HBL.TypeIIDynamicSelection
