import HBL.TypeIIDynamicSelection.ConformalRadialLift
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The two mode constraints are weighted orthogonality to explicit physical profiles. -/
noncomputable section
open Set Filter MeasureTheory
namespace HBL.TypeIIDynamicSelection.ConformalRadialPairing
open ConformalRadialGap ConformalRadialLift

def W (r : ℝ) := (Real.sqrt (1+r^2))⁻¹
def Z (r : ℝ) := (1-r^2)/(2*Real.sqrt (1+r^2)^3)
def weightedPair (g f : ℝ → ℝ) : ℝ := ∫ r in Ioi (0:ℝ), r^2*W r^4*g r*f r

theorem arctan_image : Real.arctan '' Ioi (0:ℝ) = Ioo 0 edge := by
  ext x
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨Real.arctan_pos.mpr hr,Real.arctan_lt_pi_div_two _⟩
  · intro hx
    obtain ⟨r,hr⟩ : x ∈ Set.range Real.arctan := by
      rw [Real.range_arctan]
      exact ⟨(by linarith [hx.1,Real.pi_pos]),hx.2⟩
    exact ⟨r,Real.arctan_pos.mp (hr.symm ▸ hx.1),hr⟩

theorem arctan_integral (F : ℝ → ℝ) :
    (∫ x in (0:ℝ)..edge, F x) = ∫ r in Ioi (0:ℝ), (1+r^2)⁻¹*F (Real.arctan r) := by
  rw [intervalIntegral.integral_of_le (show 0≤edge by unfold edge; positivity),
    integral_Ioc_eq_integral_Ioo, ← arctan_image]
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun r _ => (Real.hasDerivAt_arctan' r).hasDerivWithinAt) (Real.arctan_mono.monotoneOn _) F

theorem paired_lifts (g f : ℝ → ℝ) : paired (lift g) (lift f) = weightedPair g f := by
  rw [paired,arctan_integral,weightedPair]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  simp only [lift_arctan,W]
  have h : 1+r^2 = Real.sqrt (1+r^2)^2 := (Real.sq_sqrt (by positivity)).symm
  calc _ = (Real.sqrt (1+r^2)^2)⁻¹ * (r * (Real.sqrt (1+r^2))⁻¹ * g r * (r * (Real.sqrt (1+r^2))⁻¹ * f r)) := by rw [← h]
       _ = _ := by rw [← inv_pow]; ring

private theorem wave₂ (r : ℝ) :
    wave 2 (Real.arctan r) = 2 * lift W (Real.arctan r) := by
  rw [wave,Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan,lift_arctan,W]
  ring

private theorem wave₄ (r : ℝ) :
    wave 4 (Real.arctan r) = 8 * lift Z (Real.arctan r) := by
  rw [wave, show 4*Real.arctan r = 2*(2*Real.arctan r) by ring,Real.sin_two_mul,
    Real.sin_two_mul,Real.cos_two_mul',Real.sin_arctan,Real.cos_arctan,lift_arctan,Z]
  have h := Real.sq_sqrt (by positivity : 0 ≤ 1+r^2)
  have hp : 0 < Real.sqrt (1+r^2) := by positivity
  field_simp
  nlinarith [h] 

private theorem paired_wave {a k : ℝ} {g f : ℝ → ℝ}
    (hw : ∀ r, wave k (Real.arctan r) = a*lift f (Real.arctan r)) :
    paired (lift g) (wave k) = a*weightedPair g f := by
  rw [← paired_lifts,paired,paired,arctan_integral,arctan_integral,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp only
  rw [hw]
  ring

theorem physical_mode_constraints (g : ℝ → ℝ) :
    paired (lift g) (wave 2) = 2*weightedPair g W ∧
    paired (lift g) (wave 4) = 8*weightedPair g Z :=
  ⟨paired_wave wave₂,paired_wave wave₄⟩

#print axioms paired_lifts
#print axioms physical_mode_constraints
end HBL.TypeIIDynamicSelection.ConformalRadialPairing
