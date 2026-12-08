import HBL.TypeIIDynamicSelection.WeakTestHessianDrift
import HBL.MonopoleComplexResidual

/-! Test the zero-phase imaginary radial equation against a fixed real function.
The short name `E` in the scalar obstruction is here instantiated by the
imaginary spatial Hartree operator minus the full renormalized residual. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection
open HBL.Modulation.Monopole

/-- Positive-radius pairing; the common angular factor is omitted. -/
def hartreeDriftPair (φ f : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), (r ^ 2 * φ r) * f r

def hartreeDriftTime (U : ℝ → ℝ → ℂ) (s r : ℝ) : ℝ :=
  (deriv (fun t => U t r) s).re

def hartreeDriftDilation (U : ℝ → ℝ → ℂ) (s r : ℝ) : ℝ :=
  (complexRadialDilation (U s) r).re

/-- The spatial field in the imaginary balance, with the genuine residual
subtracted. This definition applies to approximate and exact profiles. -/
def hartreeDriftSpatialError (U : ℝ → ℝ → ℂ) (b : ℝ → ℝ) (s r : ℝ) : ℝ :=
  (complexRadialLaplacian (U s) r + complexRadialHartreeNonlinearity (U s) r).im -
    (complexRadialRenormalizedResidual U (b s) 0 s r).im

/-- The exact pointwise imaginary balance for the same nonlocal field. -/
theorem hartree_drift_pointwise_balance
    (U : ℝ → ℝ → ℂ) (b : ℝ → ℝ) (s r : ℝ) :
    hartreeDriftTime U s r + b s * hartreeDriftDilation U s r +
      hartreeDriftSpatialError U b s r = 0 := by
  simp [hartreeDriftTime, hartreeDriftDilation, hartreeDriftSpatialError,
    complexRadialRenormalizedResidual, Complex.mul_im, Complex.mul_re]
  ring

/-- Integrate the exact identity using only the integrability of the two
tested transport terms; integrability of the third follows from their sum. -/
theorem hartree_drift_pair_balance
    (φ : ℝ → ℝ) (U : ℝ → ℝ → ℂ) (b : ℝ → ℝ) (s : ℝ)
    (hT : IntegrableOn (fun r => (r ^ 2 * φ r) * hartreeDriftTime U s r) (Ioi 0))
    (hD : IntegrableOn (fun r => (r ^ 2 * φ r) * hartreeDriftDilation U s r) (Ioi 0)) :
    hartreeDriftPair φ (hartreeDriftTime U s) +
      b s * hartreeDriftPair φ (hartreeDriftDilation U s) +
      hartreeDriftPair φ (hartreeDriftSpatialError U b s) = 0 := by
  have heq (r : ℝ) :
      (r ^ 2 * φ r) * hartreeDriftSpatialError U b s r =
        -((r ^ 2 * φ r) * hartreeDriftTime U s r +
          b s * ((r ^ 2 * φ r) * hartreeDriftDilation U s r)) := by
    have hx := hartree_drift_pointwise_balance U b s r
    linear_combination (r ^ 2 * φ r) * hx
  unfold hartreeDriftPair
  simp_rw [heq]
  rw [integral_neg, integral_add hT (hD.const_mul (b s)), integral_const_mul]
  ring

/-- With two integrable tested channels and a justified differentiation of
the fixed test pairing, the original spatial Hartree error cannot be
`o(1/s)` along a convergent profile with a nonzero dilation test limit. -/
theorem actual_hartree_weak_test_drift_precludes_limit
    (φ : ℝ → ℝ) (U : ℝ → ℝ → ℂ) (b : ℝ → ℝ) {β d : ℝ}
    (hβ : 0 < β) (hd : d ≠ 0)
    (hder : ∀ᶠ s : ℝ in atTop,
      HasDerivAt (fun t => hartreeDriftPair φ (fun r => (U t r).re))
        (hartreeDriftPair φ (hartreeDriftTime U s)) s)
    (hint : ∀ᶠ s : ℝ in atTop,
      IntegrableOn (fun r => (r ^ 2 * φ r) * hartreeDriftTime U s r) (Ioi 0) ∧
      IntegrableOn (fun r => (r ^ 2 * φ r) * hartreeDriftDilation U s r) (Ioi 0))
    (hb : Tendsto (fun s => s * b s) atTop (𝓝 β))
    (hD : Tendsto (fun s => hartreeDriftPair φ (hartreeDriftDilation U s)) atTop (𝓝 d))
    (hE : Tendsto (fun s => s * hartreeDriftPair φ (hartreeDriftSpatialError U b s))
      atTop (𝓝 0)) (L : ℝ) :
    ¬ Tendsto (fun s => hartreeDriftPair φ (fun r => (U s r).re)) atTop (𝓝 L) := by
  apply weak_test_hessian_drift_precludes_limit _ b _ _ hβ hd _ _ hb hD hE L
  · filter_upwards [hder] with s hs using hs.differentiableAt
  · filter_upwards [hder, hint] with s hs hi
    rw [hs.deriv]
    exact hartree_drift_pair_balance φ U b s hi.1 hi.2

end HBL.TypeIIDynamicSelection

#print axioms HBL.TypeIIDynamicSelection.actual_hartree_weak_test_drift_precludes_limit
