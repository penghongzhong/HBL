import HBL.TypeIIDynamicSelection.QuadraticSecondCharge
import HBL.TypeIIDynamicSelection.QuadraticPoissonSeed
import HBL.TypeIIDynamicSelection.ActualHartreeRieszMeasurability
import HBL.MonopoleFirstCorrectionCertified
import HBL.RadialHartreeDomination

/-! The second-order forcing is computed on the normalized first
correction already fixed by the true Hartree equation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticSecondSource

open HBL.L2Kernel HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticPoissonSeed
open HBL.TypeIIDynamicSelection.QuadraticSecondCharge
private abbrev W := bubble
private abbrev X := monopoleRadialProfile
private abbrev B := monopoleRadialBoundConstant
private abbrev D := radialHartreeRowBoundConstant

def source (r : ℝ) := W r^2*(
  6*W r*radialHartreePotential (fun y => W y^2*X y^2) r +
  12*X r*radialHartreePotential (fun y => W y^3*X y) r +
  9*W r*X r^2+3*X r)

def sourceBound : ℝ := 18*D*B^2+9*B^2+3*B

private theorem mW : Measurable W := by unfold W bubble; fun_prop
private theorem mX : Measurable X := monopoleProfile_continuous.measurable.div measurable_id
private theorem m₁ : Measurable (fun y => W y^3*X y) := (mW.pow_const _).mul mX
private theorem m₂ : Measurable (fun y => W y^2*X y^2) := (mW.pow_const _).mul (mX.pow_const _)

theorem source_measurable : Measurable source := by
  have m1 := actual_radialHartreePotential_measurable _ m₁
  have m2 := actual_radialHartreePotential_measurable _ m₂
  exact (mW.pow_const 2).mul (((((measurable_const.mul mW).mul m2).add
    ((measurable_const.mul mX).mul m1)).add ((measurable_const.mul mW).mul (mX.pow_const 2))).add
    (measurable_const.mul mX))

theorem sourceBound_nonneg : 0 ≤ sourceBound := by
  have hb : 0 ≤ B := monopoleRadialBoundConstant_pos.le
  have hd : 0 ≤ D := radialHartreeRowBoundConstant_pos.le
  unfold sourceBound
  positivity

/-- The two nonlocal second-order densities give the required r⁻²
source at infinity; no hypothesis on the potentials or X is supplied. -/
theorem source_bound {r : ℝ} (hr : 0 < r) : |source r| ≤ sourceBound/(1+r^2) := by
  have hB : 0 ≤ B := monopoleRadialBoundConstant_pos.le
  have hD : 0 ≤ D := radialHartreeRowBoundConstant_pos.le
  have hw (y : ℝ) : 0 ≤ W y := by unfold W bubble; positivity
  have h1 (y : ℝ) : W y ≤ 1 := (le_abs_self _).trans (bubble_abs_le_one y)
  have h₁ (y : ℝ) (hy : 0 < y) : |W y^3*X y| ≤ B*W y^2 := by
    rw [abs_mul,abs_pow,abs_of_nonneg (hw y)]
    have b := mul_le_mul (h1 y) (monopoleRadialProfile_abs_le hy) (abs_nonneg _) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (W y))]
  have h₂ (y : ℝ) (hy : 0 < y) : |W y^2*X y^2| ≤ B^2*W y^2 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have b := pow_le_pow_left₀ (abs_nonneg _) (monopoleRadialProfile_abs_le hy) 2
    rw [sq_abs] at b
    nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (W y))]
  have hp := (radialHartreePotential_bubble_sq_domination _ m₁ hB h₁ hr).2
  have hq := (radialHartreePotential_bubble_sq_domination _ m₂ (sq_nonneg B) h₂ hr).2
  let p := radialHartreePotential (fun y => W y^3*X y) r
  let q := radialHartreePotential (fun y => W y^2*X y^2) r
  have vp : |X r| *|p| ≤ B*(D*B) :=
    mul_le_mul (monopoleRadialProfile_abs_le hr) hp (abs_nonneg _) hB
  have vq : |W r| *|q| ≤ 1*(D*B^2) :=
    mul_le_mul (bubble_abs_le_one r) hq (abs_nonneg _) zero_le_one
  have vs : |W r| *|X r|^2 ≤ 1*B^2 :=
    mul_le_mul (bubble_abs_le_one r)
      (pow_le_pow_left₀ (abs_nonneg _) (monopoleRadialProfile_abs_le hr) 2) (sq_nonneg _) zero_le_one
  rw [sq_abs] at vs
  have hh := (abs_add_le (6*W r*q+12*X r*p+9*W r*X r^2) (3*X r)).trans
    (add_le_add (abs_add_le (6*W r*q+12*X r*p) (9*W r*X r^2)) (le_refl _))
  have hh' := abs_add_le (6*W r*q) (12*X r*p)
  simp only [abs_mul,abs_pow] at hh hh'
  norm_num at hh hh'
  have hinner : |6*W r*q+12*X r*p+9*W r*X r^2+3*X r| ≤ sourceBound := by
    unfold sourceBound
    nlinarith only [hh,hh',vp,vq,vs,monopoleRadialProfile_abs_le hr]
  change |W r^2*(6*W r*q+12*X r*p+9*W r*X r^2+3*X r)| ≤ _
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ W r^2*sourceBound := mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
    _ = _ := by rw [show W r^2 = (1+r^2)⁻¹ by unfold W bubble; rw [inv_pow,Real.sq_sqrt (by positivity)]]
                ring

theorem weighted_seed_mem :
    MemLp (fun r : ℝ => weightedGreenDecay r*seed source r) 2 halfLineMeasure :=
  seed_weighted_memLp sourceBound_nonneg source_measurable (fun _ hr => source_bound hr)

/-- The fixed first correction gives an actual weighted datum and a
normalized Fredholm solution, without an input existence hypothesis. -/
theorem concrete_second_fredholm :
    let z := weighted_seed_mem.toLp (fun r : ℝ => weightedGreenDecay r*seed source r)
    let k := 2*inner ℝ weightedScaleResonanceL2 (weightedPotentialOperator z)
    (∀ r, 0 < r → |seed source r/r| ≤ sourceBound*Real.log (1+r^2)/2) ∧
    (∀ d : ℝ, inner ℝ weightedScaleResonanceL2
      (weightedPotentialOperator (z+d • affineVector)) = 0 ↔ d=k) ∧
    ∃! x : (1-weightedBirmanSchwingerOperator).kerᗮ,
      (1-weightedBirmanSchwingerOperator) (x : RealL2 halfLineMeasure) =
        weightedFreeGreenOperator (weightedPotentialOperator (z+k • affineVector)) := by
  refine ⟨?_,corrected_seed_fredholm _⟩
  intro r hr
  rw [abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).2
  have hb := seed_log_bound sourceBound_nonneg hr.le source_measurable (fun _ hy => source_bound hy)
  linarith only [hb]

#print axioms concrete_second_fredholm
end HBL.TypeIIDynamicSelection.QuadraticSecondSource
