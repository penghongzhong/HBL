import HBL.V7.ComplexKernel
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
Pointwise identification of the complex radial Hartree kernel.
The proof tests the genuine Riesz operator against indicators of arbitrary
finite-measure sets and applies Fubini; no extra integrability or spectral
assumptions on the input function are imposed.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ComplexConjugate
namespace HBL.V7.ComplexKernel
open HBL.Modulation.AffineTail

abbrev hcMeasure := halfLineMeasure

theorem hartreeComplexK_memLp :
    MemLp (fun p : ℝ × ℝ => (hartreeKernel p.1 p.2 : ℂ))
      2 (hcMeasure.prod hcMeasure) :=
  (Lp.memLp hartreeComplexK).ae_eq hartreeComplexK_ae

theorem hartree_test_integrable (f g : L2C hcMeasure) :
    Integrable (fun p : ℝ × ℝ => (hartreeKernel p.1 p.2 : ℂ) *
      (conj (g p.1) * f p.2)) (hcMeasure.prod hcMeasure) := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have h0 : MemLp (fun p : ℝ × ℝ => C ((tensor g f : K2C hcMeasure) p))
      2 (hcMeasure.prod hcMeasure) := C.comp_memLp (tensor g f)
  have h1 : MemLp (fun p : ℝ × ℝ => conj (g p.1) * f p.2)
      2 (hcMeasure.prod hcMeasure) := by
    apply h0.ae_eq
    filter_upwards [tensor_ae g f] with p hp
    rw [hp]
    simp [C, map_mul]
  exact hartreeComplexK_memLp.integrable_mul h1

theorem hartree_complex_pointwise (f : L2C hcMeasure) :
    (hartreeComplexOperator f : ℝ → ℂ) =ᵐ[hcMeasure]
      fun r => ∫ rho, (hartreeKernel r rho : ℂ) * f rho ∂hcMeasure := by
  let out := hartreeComplexOperator f
  let h : ℝ → ℂ := fun r => ∫ rho, (hartreeKernel r rho : ℂ) * f rho ∂hcMeasure
  have houtLocal : ∀ s : Set ℝ, MeasurableSet s → hcMeasure s < ∞ →
      IntegrableOn (out : ℝ → ℂ) s hcMeasure := by
    intro s hs hμs
    rw [IntegrableOn]
    letI : IsFiniteMeasure (hcMeasure.restrict s) :=
      isFiniteMeasure_restrict.2 hμs.ne
    exact ((Lp.memLp out).mono_measure Measure.restrict_le_self).integrable
      (by norm_num)
  have aux (s : Set ℝ) (hs : MeasurableSet s) (hμs : hcMeasure s < ∞) :
      ∃ g : L2C hcMeasure,
        (∫ r in s, (out : ℝ → ℂ) r ∂hcMeasure) = inner ℂ g out ∧
        (fun r : ℝ => ∫ rho : ℝ,
          (hartreeKernel r rho : ℂ) * (conj (g r) * f rho) ∂hcMeasure)
          =ᵐ[hcMeasure] s.indicator h := by
    let g : L2C hcMeasure := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
    refine ⟨g, (L2.inner_indicatorConstLp_one hs hμs.ne out).symm, ?_⟩
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
        (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))] with r hr
    calc
      (∫ rho : ℝ, (hartreeKernel r rho : ℂ) *
          (conj (g r) * f rho) ∂hcMeasure) =
          conj (g r) * ∫ rho : ℝ, (hartreeKernel r rho : ℂ) * f rho ∂hcMeasure := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with rho
        ring
      _ = s.indicator h r := by
        rw [hr]
        by_cases hrs : r ∈ s <;> simp [Set.indicator, hrs, h]
  have hhLocal : ∀ s : Set ℝ, MeasurableSet s → hcMeasure s < ∞ →
      IntegrableOn h s hcMeasure := by
    intro s hs hμs
    obtain ⟨g, _, hg⟩ := aux s hs hμs
    have hi : Integrable (fun r : ℝ => ∫ rho : ℝ,
        (hartreeKernel r rho : ℂ) * (conj (g r) * f rho) ∂hcMeasure)
        hcMeasure := (hartree_test_integrable f g).integral_prod_left
    exact (integrable_indicator_iff hs).mp (hi.congr hg)
  have hsetIntegral : ∀ s : Set ℝ, MeasurableSet s → hcMeasure s < ∞ →
      (∫ r in s, (out : ℝ → ℂ) r ∂hcMeasure) = ∫ r in s, h r ∂hcMeasure := by
    intro s hs hμs
    obtain ⟨g, hinner, hg⟩ := aux s hs hμs
    calc
      _ = inner ℂ g out := hinner
      _ = ∫ p : ℝ × ℝ, (hartreeKernel p.1 p.2 : ℂ) *
          (conj (g p.1) * f p.2) ∂(hcMeasure.prod hcMeasure) :=
        hartree_complex_weak_apply f g
      _ = ∫ r : ℝ, ∫ rho : ℝ, (hartreeKernel r rho : ℂ) *
          (conj (g r) * f rho) ∂hcMeasure ∂hcMeasure :=
        integral_prod _ (hartree_test_integrable f g)
      _ = _ := by
        rw [← integral_indicator hs]
        exact integral_congr_ae hg
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    houtLocal hhLocal hsetIntegral

#print axioms hartreeComplexK_memLp
#print axioms hartree_test_integrable
#print axioms hartree_complex_pointwise
end HBL.V7.ComplexKernel
