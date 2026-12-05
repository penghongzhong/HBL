import HBL.HartreeKernelShortRange
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
v7 environment 7, standard Hilbert-basis criterion on the real radial
half-line, and environment 3, separated bound for the explicit logarithmic
angular row. The spherical surface-measure bridge and complexification
are kept distinct from these results.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace HBL.V7
open HBL.Modulation.AffineTail

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

theorem tensor_basis_orthonormal (b : HilbertBasis ι ℝ (HBL.L2Kernel.RealL2 μ)) :
    Orthonormal ℝ (fun p : ι × ι => HBL.L2Kernel.tensor (b p.2) (b p.1)) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro p q
  rw [HBL.L2Kernel.tensor_inner_tensor]
  have hb := orthonormal_iff_ite.mp b.orthonormal
  rw [hb, hb]
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

theorem real_kernel_HS
    (K : HBL.L2Kernel.RealKernelL2 μ)
    (b : HilbertBasis ι ℝ (HBL.L2Kernel.RealL2 μ)) :
    Summable (fun i => ‖HBL.L2Kernel.operator K (b i)‖ ^ 2) ∧
      (∑' i, ‖HBL.L2Kernel.operator K (b i)‖ ^ 2) ≤ ‖K‖ ^ 2 := by
  let v : ι × ι → HBL.L2Kernel.RealKernelL2 μ :=
    fun p => HBL.L2Kernel.tensor (b p.2) (b p.1)
  have hv : Orthonormal ℝ v := tensor_basis_orthonormal b
  let F : ι × ι → ℝ := fun p => ‖inner ℝ (v p) K‖ ^ 2
  have hF : Summable F := hv.inner_products_summable K
  have hbound : (∑' p, F p) ≤ ‖K‖ ^ 2 := hv.tsum_inner_products_le K
  have hrow (i : ι) :
      (∑' j, F (i, j)) = ‖HBL.L2Kernel.operator K (b i)‖ ^ 2 := by
    have he (j : ι) :
        F (i, j) =
          inner ℝ (HBL.L2Kernel.operator K (b i)) (b j) *
          inner ℝ (b j) (HBL.L2Kernel.operator K (b i)) := by
      dsimp [F, v]
      have hcomm : inner ℝ (HBL.L2Kernel.tensor (b j) (b i)) K =
          inner ℝ K (HBL.L2Kernel.tensor (b j) (b i)) := real_inner_comm _ _
      have hcomm' : inner ℝ (b j) (HBL.L2Kernel.operator K (b i)) =
          inner ℝ (HBL.L2Kernel.operator K (b i)) (b j) := real_inner_comm _ _
      rw [hcomm, ← HBL.L2Kernel.inner_operator, hcomm', Real.norm_eq_abs, sq_abs, pow_two]
    simp_rw [he]
    rw [b.tsum_inner_mul_inner, real_inner_self_eq_norm_sq]
  have hs := hF.prod
  have htotal := hF.tsum_prod
  simp_rw [hrow] at hs htotal
  exact ⟨hs, htotal ▸ hbound⟩

/-- Standard series characterization, not merely an integral-kernel
certificate, for the actual radial Hartree operator. -/
theorem hartree_real_HS
    (b : HilbertBasis ι ℝ (HBL.L2Kernel.RealL2 halfLineMeasure)) :
    Summable (fun i => ‖hartreeKernelOperator (b i)‖ ^ 2) ∧
      (∑' i, ‖hartreeKernelOperator (b i)‖ ^ 2) ≤ ‖hartreeKernelL2‖ ^ 2 :=
  real_kernel_HS hartreeKernelL2 b

def angularRow (r ρ : ℝ) : ℝ :=
  (2 * Real.pi / (r * ρ)) * hartreeRadialLog r ρ

theorem angularRow_symm (r ρ : ℝ) :
    angularRow r ρ = angularRow ρ r := by
  unfold angularRow hartreeRadialLog
  rw [mul_comm r ρ, add_comm r ρ, abs_sub_comm r ρ]

theorem angularRow_separated_ordered (r ρ : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hsep : 2 * ρ ≤ r) :
    angularRow r ρ ≤ 8 * Real.pi * r⁻¹ ^ 2 := by
  have hlog := hartreeRadialLog_separated_ordered r ρ hr hρ hsep
  have hcoef : 0 ≤ 2 * Real.pi / (r * ρ) := by positivity
  calc
    angularRow r ρ ≤ (2 * Real.pi / (r * ρ)) * (4 * ρ / r) :=
      mul_le_mul_of_nonneg_left hlog hcoef
    _ = 8 * Real.pi * r⁻¹ ^ 2 := by
      field_simp [hr.ne', hρ.ne'] <;> norm_num

theorem angularRow_separated (r ρ : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hsep : 2 * min r ρ ≤ max r ρ) :
    angularRow r ρ ≤ 8 * Real.pi * (max r ρ)⁻¹ ^ 2 := by
  rcases le_total ρ r with h | h
  · rw [min_eq_right h, max_eq_left h] at hsep
    rw [max_eq_left h]
    exact angularRow_separated_ordered r ρ hr hρ hsep
  · rw [min_eq_left h, max_eq_right h] at hsep
    rw [max_eq_right h, angularRow_symm]
    exact angularRow_separated_ordered ρ r hρ hr hsep

/-- The two inequalities in v7 Lemma 2.2, on the explicit radial row.
A common constant is exhibited. -/
theorem separated_logarithmic_rows :
    ∃ C : ℝ, 0 < C ∧
      ∀ r ρ : ℝ, 0 < r → 0 < ρ → 2 * min r ρ ≤ max r ρ →
      angularRow r ρ ≤ C * (max r ρ)⁻¹ ^ 2 ∧
      |hartreeKernel r ρ| ≤ C * (max r ρ)⁻¹ ^ 4 * min r ρ *
        (kernelBracket (min r ρ))⁻¹ ^ 3 := by
  let C : ℝ := 8 * Real.pi + 4 * |8 * Real.pi * hartreeKappa|
  have hπ : 0 < 8 * Real.pi := by positivity
  have hK : 0 ≤ 4 * |8 * Real.pi * hartreeKappa| := by positivity
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro r ρ hr hρ hs
  have hm : 0 < min r ρ := lt_min hr hρ
  have hM : 0 < max r ρ := lt_max_of_lt_left hr
  have hC₁ : 8 * Real.pi ≤ C := by dsimp [C]; linarith
  have hC₂ : 4 * |8 * Real.pi * hartreeKappa| ≤ C := by dsimp [C]; linarith
  constructor
  · exact (angularRow_separated r ρ hr hρ hs).trans
      (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _))
  · have hpow : 0 ≤ (max r ρ)⁻¹ ^ 4 := by positivity
    have hbr : 0 ≤ (kernelBracket (min r ρ))⁻¹ ^ 3 := by
      exact pow_nonneg (inv_nonneg.mpr (kernelBracket_pos _).le) _
    exact (hartreeKernel_separated r ρ hr hρ hs).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₂ hpow) hm.le) hbr)

#print axioms tensor_basis_orthonormal
#print axioms real_kernel_HS
#print axioms hartree_real_HS
#print axioms angularRow_symm
#print axioms angularRow_separated
#print axioms separated_logarithmic_rows

end HBL.V7
