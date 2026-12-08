import HBL.TypeIIDynamicSelection.QuadraticWeakLimit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Positive-ray compactly supported tests determine the full radial Hilbert coordinate. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.TerminalMassRigidity

/-- Distributional uniqueness and the continuous representatives identify the
primitive pointwise. Nonpositive radii already have identically zero primitive. -/
theorem energyPrimitive_eq_of_testedField {q z : RayL2}
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi 0 → testedField φ q = testedField φ z) :
    energyPrimitive q = energyPrimitive z := by
  let F := fun r => energyPrimitive q r - energyPrimitive z r
  have hF : Continuous F := (continuous_primitive q).sub (continuous_primitive z)
  have hzero : ∀ᵐ x : ℝ, x ∈ Ioi 0 → F x = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hF.locallyIntegrable.locallyIntegrableOn _)
    intro φ hφ hc hs
    have hi (v : RayL2) : Integrable (fun x => energyPrimitive v x * (φ x : ℂ)) := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (continuous_primitive v).mul (Complex.continuous_ofReal.comp hφ.continuous)
      · exact (hc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)).mul_left
    have eqtested := sub_eq_zero.mpr (h φ hφ hc hs)
    unfold testedField at eqtested
    rw [← integral_sub (hi q) (hi z)] at eqtested
    convert eqtested using 1
    congr 1
    ext x
    change (φ x : ℂ) * (energyPrimitive q x - energyPrimitive z x) = _
    ring
  apply Measure.eq_of_ae_eq (μ := (volume : Measure ℝ)) _ (continuous_primitive q) (continuous_primitive z)
  filter_upwards [hzero] with x hx
  by_cases hpos : 0 < x
  · exact sub_eq_zero.mp (hx hpos)
  · simp [energyPrimitive,Ioc_eq_empty_of_le (le_of_not_gt hpos)]

/-- Recover the radial energy coordinate by Lebesgue differentiation on the
positive ray. The zero extension is used only to identify the nonpositive ray. -/
theorem testedField_separates_positive {q z : RayL2}
    (hq : ∀ᵐ x : ℝ, x ≤ 0 → q x = 0)
    (hz : ∀ᵐ x : ℝ, x ≤ 0 → z x = 0)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi 0 → testedField φ q = testedField φ z) : q = z := by
  have he := energyPrimitive_eq_of_testedField h
  have hd (v : RayL2) := LocallyIntegrable.ae_hasDerivAt_integral ((Lp.memLp v).locallyIntegrable (by norm_num))
  apply Lp.ext
  filter_upwards [hq,hz,hd q,hd z] with x hxq hxz hdq hdz
  by_cases hx : 0 < x
  · have hnear : (fun r => ∫ y in (0:ℝ)..r, z y) =ᶠ[𝓝 x] (fun r => ∫ y in (0:ℝ)..r, q y) := by
      filter_upwards [lt_mem_nhds hx] with r hr
      rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
      exact congrFun he.symm r
    exact ((hdq 0).congr_of_eventuallyEq hnear).unique (hdz 0)
  · exact (hxq (le_of_not_gt hx)).trans (hxz (le_of_not_gt hx)).symm

/-- Zero extension to the nonpositive ray survives weak Hilbert convergence. -/
theorem positive_of_weak {q : ℕ → RayL2} {z : RayL2}
    (hq : ∀ n, ∀ᵐ x : ℝ, x ≤ 0 → q n x = 0)
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w, q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ)) :
    ∀ᵐ x : ℝ, x ≤ 0 → z x = 0 := by
  let f := (Iic (0 : ℝ)).indicator (fun x => z x)
  have hf : MemLp f 2 volume := by
    apply (Lp.memLp z).indicator
    have hs : MeasurableSet (Iic (0 : ℝ)) := measurableSet_Iic
    first | exact hs.nullMeasurableSet | exact hs
  let w : RayL2 := hf.toLp f
  have hrep : (fun x => w x) =ᵐ[volume] f := hf.coeFn_toLp
  have hn (n : ℕ) : ⟪w,q n⟫_ℂ = 0 := by
    rw [L2.inner_def, ← integral_zero ℝ ℂ]
    apply integral_congr_ae
    filter_upwards [hrep,hq n] with x hx hz
    by_cases h : x ≤ 0
    · simp [hz h]
    · simp [hx,f,h]
  have hzw : ⟪w,z⟫_ℂ = ⟪w,w⟫_ℂ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hrep] with x hx
    by_cases h : x ≤ 0 <;> simp [hx,f,h]
  have zero : w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).1
    rw [← hzw]
    exact tendsto_nhds_unique (hw w) (by simp only [hn]; exact tendsto_const_nhds)
  rw [zero] at hrep
  filter_upwards [hrep, (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)))] with x hx hz
  intro h
  simpa [hz,f,Set.indicator,h] using hx.symm

#print axioms positive_of_weak
#print axioms energyPrimitive_eq_of_testedField
#print axioms testedField_separates_positive
end HBL.TypeIIDynamicSelection.QuadraticWeakLimit
