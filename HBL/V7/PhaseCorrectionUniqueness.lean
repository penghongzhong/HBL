import HBL.V7.PhaseThreshold
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Uniqueness of regular physical phase corrections, modulo the actual
homogeneous radial ground-state resonance. This uses the previously
verified variation-of-parameters identity, not an assumed inverse.
-/
noncomputable section
open Set
namespace HBL.V7.Phase

theorem regular_forced_difference (F psi₁ psi₂ d₁ d₂ : ℝ → ℝ)
    (hF : ContinuousOn F (Ici 0))
    (hc₁ : ContinuousOn psi₁ (Ici 0)) (hdc₁ : ContinuousOn d₁ (Ici 0))
    (hc₂ : ContinuousOn psi₂ (Ici 0)) (hdc₂ : ContinuousOn d₂ (Ici 0))
    (h₀₁ : psi₁ 0 = 0) (h₀₂ : psi₂ 0 = 0)
    (h₁₁ : ∀ r > 0, HasDerivAt psi₁ (d₁ r) r)
    (h₁₂ : ∀ r > 0, HasDerivAt psi₂ (d₂ r) r)
    (h₂₁ : ∀ r > 0, HasDerivAt d₁ (-pot r * psi₁ r-F r) r)
    (h₂₂ : ∀ r > 0, HasDerivAt d₂ (-pot r * psi₂ r-F r) r)
    (r : ℝ) (hr : 0 ≤ r) :
    psi₁ r-psi₂ r = (d₁ 0-d₂ 0)*phi r := by
  rw [variation_of_parameters F psi₁ d₁ hF hc₁ hdc₁ h₀₁ h₁₁ h₂₁ r hr,
      variation_of_parameters F psi₂ d₂ hF hc₂ hdc₂ h₀₂ h₁₂ h₂₂ r hr]
  ring

/-- The smooth radial physical profiles meet these regularity hypotheses.
Their origin value fixes the free coefficient of the phase resonance. -/
theorem physical_regular_difference (F B₁ B₂ d₁ d₂ : ℝ → ℝ)
    (hF : ContinuousOn F (Ici 0))
    (hB₁ : ContinuousOn B₁ (Ici 0)) (hB₂ : ContinuousOn B₂ (Ici 0))
    (hDiff₁ : DifferentiableAt ℝ B₁ 0) (hDiff₂ : DifferentiableAt ℝ B₂ 0)
    (hdc₁ : ContinuousOn d₁ (Ici 0)) (hdc₂ : ContinuousOn d₂ (Ici 0))
    (h₁₁ : ∀ r ≥ 0, HasDerivAt (fun x => x*B₁ x) (d₁ r) r)
    (h₁₂ : ∀ r ≥ 0, HasDerivAt (fun x => x*B₂ x) (d₂ r) r)
    (h₂₁ : ∀ r > 0, HasDerivAt d₁ (-pot r*(r*B₁ r)-F r) r)
    (h₂₂ : ∀ r > 0, HasDerivAt d₂ (-pot r*(r*B₂ r)-F r) r)
    (r : ℝ) (hr : 0 ≤ r) :
    B₁ r-B₂ r = (B₁ 0-B₂ 0)*(root r)⁻¹ := by
  have hd₀₁ : d₁ 0 = B₁ 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul hDiff₁.hasDerivAt
    have hh : HasDerivAt (fun x : ℝ => x*B₁ x) (B₁ 0) 0 := by
      change HasDerivAt (id * B₁) (B₁ 0) 0
      simpa only [id_eq, one_mul, zero_mul, add_zero] using h
    exact (h₁₁ 0 le_rfl).deriv.symm.trans hh.deriv
  have hd₀₂ : d₂ 0 = B₂ 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul hDiff₂.hasDerivAt
    have hh : HasDerivAt (fun x : ℝ => x*B₂ x) (B₂ 0) 0 := by
      change HasDerivAt (id * B₂) (B₂ 0) 0
      simpa only [id_eq, one_mul, zero_mul, add_zero] using h
    exact (h₁₂ 0 le_rfl).deriv.symm.trans hh.deriv
  rcases hr.eq_or_lt with hzero | hp
  · have h : r = 0 := hzero.symm
    subst r
    simp [root]
  · have h := regular_forced_difference F (fun x => x*B₁ x)
      (fun x => x*B₂ x) d₁ d₂ hF
      (continuous_id.continuousOn.mul hB₁) hdc₁
      (continuous_id.continuousOn.mul hB₂) hdc₂
      (by simp) (by simp)
      (fun x hx => h₁₁ x hx.le) (fun x hx => h₁₂ x hx.le)
      h₂₁ h₂₂ r hr
    rw [hd₀₁,hd₀₂,phi,div_eq_mul_inv] at h
    change r*B₁ r-r*B₂ r = _ at h
    apply mul_left_cancel₀ hp.ne'
    linear_combination h

#print axioms regular_forced_difference
#print axioms physical_regular_difference
end HBL.V7.Phase
