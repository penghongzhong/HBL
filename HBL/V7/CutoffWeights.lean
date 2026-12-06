import HBL.V7.CutoffMultipole
import Mathlib.Tactic

/-!
Actual separated majorant vectors for the v7 cutoff remainder.
Their L2 membership is derived from the original physical bubble.
-/
noncomputable section
open Set MeasureTheory
namespace HBL.V7.CutoffWeights
open HBL.V7.CutoffMultipole HBL.V7.BubbleEuler HBL.V7.KernelEuler
open HBL.Modulation HBL.Modulation.AffineTail

def outerWeight (R : ℝ) (m : ℕ) : ℝ → ℝ :=
  (Ici (2*R)).indicator (fun r => (r⁻¹)^m*w r)

def innerWeight (R : ℝ) (m : ℕ) : ℝ → ℝ :=
  (Icc 0 R).indicator (fun r => r^m*w r)

theorem w_eq_bubble (r : ℝ) : w r = bubble r ^ 3 := by
  rw [w_eq_bracket,bubble_pow_three_eq_bracket]

theorem w_sq_eq (r : ℝ) : w r ^ 2 = kernelSquareWeight r := by
  rw [w_eq_bubble,kernelSquareWeight]
  ring

theorem w_measurable : Measurable w := by
  rw [show w = fun r => bubble r ^ 3 from funext w_eq_bubble]
  exact (bubble_contDiff_infty.continuous.pow 3).measurable

theorem outerWeight_measurable (R : ℝ) (m : ℕ) :
    Measurable (outerWeight R m) := by
  unfold outerWeight
  exact ((measurable_id.inv.pow_const m).mul w_measurable).indicator measurableSet_Ici

theorem innerWeight_measurable (R : ℝ) (m : ℕ) :
    Measurable (innerWeight R m) := by
  unfold innerWeight
  exact ((measurable_id.pow_const m).mul w_measurable).indicator measurableSet_Icc

theorem outerWeight_bound (R : ℝ) (m : ℕ) (hR : 0 < R) (r : ℝ) :
    |outerWeight R m r| ≤ ((2*R)⁻¹)^m*w r := by
  by_cases hr : r ∈ Ici (2*R)
  · rw [outerWeight,indicator_of_mem hr]
    have hR2 : 0 < 2*R := by positivity
    have hrpos : 0 < r := hR2.trans_le hr
    have hi : r⁻¹ ≤ (2*R)⁻¹ := (inv_le_inv₀ hrpos hR2).2 hr
    have hp := pow_le_pow_left₀ (inv_nonneg.mpr hrpos.le) hi m
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hrpos.le) _) (w_nonneg r))]
    exact mul_le_mul_of_nonneg_right hp (w_nonneg r)
  · rw [outerWeight,indicator_of_notMem hr,abs_zero]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 2*R)) _) (w_nonneg r)

theorem innerWeight_bound (R : ℝ) (m : ℕ) (hR : 0 < R) (r : ℝ) :
    |innerWeight R m r| ≤ R^m*w r := by
  by_cases hr : r ∈ Icc (0:ℝ) R
  · rw [innerWeight,indicator_of_mem hr,abs_of_nonneg
        (mul_nonneg (pow_nonneg hr.1 _) (w_nonneg r))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1 hr.2 m) (w_nonneg r)
  · rw [innerWeight,indicator_of_notMem hr,abs_zero]
    exact mul_nonneg (pow_nonneg hR.le _) (w_nonneg r)

theorem weight_memLp_of_bound (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ r, |f r| ≤ C*w r) :
    MemLp f 2 (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  refine (kernelSquareWeight_integrable.const_mul (C^2)).mono'
    (hf.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    f r ^ 2 = |f r| ^ 2 := (sq_abs _).symm
    _ ≤ (C*w r)^2 := pow_le_pow_left₀ (abs_nonneg _) (hbound r) 2
    _ = C^2*kernelSquareWeight r := by rw [mul_pow,w_sq_eq]

theorem outerWeight_memLp (R : ℝ) (m : ℕ) (hR : 0 < R) :
    MemLp (outerWeight R m) 2 halfLineMeasure :=
  (weight_memLp_of_bound _ (outerWeight_measurable R m) _
    (outerWeight_bound R m hR)).mono_measure Measure.restrict_le_self

theorem innerWeight_memLp (R : ℝ) (m : ℕ) (hR : 0 < R) :
    MemLp (innerWeight R m) 2 halfLineMeasure :=
  (weight_memLp_of_bound _ (innerWeight_measurable R m) _
    (innerWeight_bound R m hR)).mono_measure Measure.restrict_le_self

theorem actual_cutoff_majorant (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (outer inner : ℝ → ℝ),
      0 < R →
      (∀ r, r < 2*R → outer r = 0) →
      (∀ ρ, R < ρ → inner ρ = 0) →
      (∀ r, |outer r| ≤ 1) → (∀ ρ, |inner ρ| ≤ 1) →
      ∀ r ρ : ℝ, 0 ≤ r → 0 ≤ ρ →
      |cutoffRemainder outer inner N r ρ| ≤
        C * |outerWeight R (2*N+3) r| * |innerWeight R (2*N+3) ρ| := by
  obtain ⟨C,hC,h⟩ := cutoff_tensor_bound N
  refine ⟨C,hC,?_⟩
  intro R outer inner hR ho hi hob hib r ρ hr hρ
  by_cases hro : r ∈ Ici (2*R)
  · by_cases hri : ρ ∈ Icc (0:ℝ) R
    · rw [outerWeight,indicator_of_mem hro,innerWeight,indicator_of_mem hri,
          abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hr) _) (w_nonneg r)),
          abs_of_nonneg (mul_nonneg (pow_nonneg hρ _) (w_nonneg ρ))]
      exact h R outer inner hR ho hi hob hib r ρ hr hρ
    · have hlt : R < ρ := lt_of_not_ge (fun hh => hri ⟨hρ,hh⟩)
      simp [cutoffRemainder,hi ρ hlt,innerWeight,indicator_of_notMem hri]
  · have hlt : r < 2*R := lt_of_not_ge hro
    simp [cutoffRemainder,ho r hlt,outerWeight,indicator_of_notMem hro]

#print axioms outerWeight_memLp
#print axioms innerWeight_memLp
#print axioms actual_cutoff_majorant
#print axioms w_sq_eq
end HBL.V7.CutoffWeights
