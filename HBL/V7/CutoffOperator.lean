import HBL.V7.KernelAudit
import HBL.L2KernelPointwise
import HBL.L2KernelAdjoint
import Mathlib.Tactic

/-!
Real Hilbert-space bridge for the separated-cutoff expansion.
The input kernel majorant is separated into actual L2 product vectors.
The remaining physical-cutoff task is to produce these vectors and the
pointwise bound from the v7 multipole coefficients.
-/
noncomputable section
open MeasureTheory
namespace HBL.V7.CutoffOperator
open HBL.L2Kernel
variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

theorem finite_tensor_operator (s : Finset ι) (a b : ι → RealL2 μ)
    (E : RealKernelL2 μ) :
    operator ((∑ i ∈ s, tensor (a i) (b i)) + E) =
      (∑ i ∈ s, InnerProductSpace.rankOne ℝ (a i) (b i)) + operator E := by
  rw [operator_add]
  congr 1
  change (kernelToOperator (μ := μ)) (∑ i ∈ s, tensor (a i) (b i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact operator_tensor (a i) (b i)

omit [SigmaFinite μ] in
theorem square_integrable_norm (k : α × α → ℝ)
    (hk : MemLp k 2 (μ.prod μ)) :
    ‖hk.toLp k‖ ^ 2 = ∫ p, k p ^ 2 ∂(μ.prod μ) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.coeFn_toLp] with p hp
  rw [hp,Real.inner_apply]
  ring

omit [SigmaFinite μ] in
theorem real_L2_square_integral (a : RealL2 μ) :
    (∫ x, (a x)^2 ∂μ) = ‖a‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.inner_apply]
  ring

theorem dominated_kernel_memLp (k : α × α → ℝ)
    (hk : AEStronglyMeasurable k (μ.prod μ))
    (a b : RealL2 μ) (C : ℝ) (_hC : 0 ≤ C)
    (hbound : ∀ᵐ p ∂(μ.prod μ), |k p| ≤ C * |a p.1| * |b p.2|) :
    MemLp k 2 (μ.prod μ) := by
  have ha : Integrable (fun x : α => (a x)^2) μ := (Lp.memLp a).integrable_sq
  have hb : Integrable (fun x : α => (b x)^2) μ := (Lp.memLp b).integrable_sq
  have hprod := (ha.mul_prod hb).const_mul (C^2)
  apply (memLp_two_iff_integrable_sq hk).2
  refine hprod.mono' (hk.pow 2) ?_
  filter_upwards [hbound] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hs := pow_le_pow_left₀ (abs_nonneg (k p)) hp 2
  calc
    k p ^ 2 = |k p| ^ 2 := (sq_abs _).symm
    _ ≤ (C * |a p.1| * |b p.2|)^2 := hs
    _ = C^2 * ((a p.1)^2 * (b p.2)^2) := by rw [mul_pow,mul_pow,sq_abs,sq_abs]; ring

theorem dominated_kernel_norm_sq (k : α × α → ℝ)
    (hk : AEStronglyMeasurable k (μ.prod μ))
    (a b : RealL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ p ∂(μ.prod μ), |k p| ≤ C * |a p.1| * |b p.2|) :
    ‖(dominated_kernel_memLp k hk a b C hC hbound).toLp k‖^2 ≤
      C^2*‖a‖^2*‖b‖^2 := by
  let hK := dominated_kernel_memLp k hk a b C hC hbound
  change ‖hK.toLp k‖^2 ≤ _
  rw [square_integrable_norm k hK]
  have ha : Integrable (fun x : α => (a x)^2) μ := (Lp.memLp a).integrable_sq
  have hb : Integrable (fun x : α => (b x)^2) μ := (Lp.memLp b).integrable_sq
  have hp := (ha.mul_prod hb).const_mul (C^2)
  calc
    _ ≤ ∫ p : α × α, C^2*((a p.1)^2*(b p.2)^2) ∂(μ.prod μ) := by
      apply integral_mono_ae hK.integrable_sq hp
      filter_upwards [hbound] with p hp'
      have hs := pow_le_pow_left₀ (abs_nonneg (k p)) hp' 2
      calc
        k p ^ 2 = |k p| ^ 2 := (sq_abs _).symm
        _ ≤ (C * |a p.1| * |b p.2|)^2 := hs
        _ = C^2 * ((a p.1)^2 * (b p.2)^2) := by rw [mul_pow,mul_pow,sq_abs,sq_abs]; ring
    _ = _ := by
      rw [integral_const_mul]
      have hprod : (∫ p : α × α, (a p.1)^2 * (b p.2)^2 ∂(μ.prod μ)) =
          (∫ x, (a x)^2 ∂μ) * (∫ x, (b x)^2 ∂μ) :=
        MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
          (fun x : α => (a x)^2) (fun x : α => (b x)^2)
      rw [hprod,real_L2_square_integral,real_L2_square_integral]
      ring

theorem dominated_kernel_HS (k : α × α → ℝ)
    (hk : AEStronglyMeasurable k (μ.prod μ))
    (a b : RealL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ p ∂(μ.prod μ), |k p| ≤ C * |a p.1| * |b p.2|)
    (basis : HilbertBasis ι ℝ (RealL2 μ)) :
    let K := (dominated_kernel_memLp k hk a b C hC hbound).toLp k
    Summable (fun i => ‖operator K (basis i)‖^2) ∧
      (∑' i, ‖operator K (basis i)‖^2) ≤ C^2*‖a‖^2*‖b‖^2 := by
  dsimp
  let K := (dominated_kernel_memLp k hk a b C hC hbound).toLp k
  obtain ⟨hs,hbound'⟩ := HBL.V7.real_kernel_HS K basis
  exact ⟨hs,hbound'.trans (dominated_kernel_norm_sq k hk a b C hC hbound)⟩

theorem real_cutoff_adjoint (k : α → α → ℝ)
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) :
    ContinuousLinearMap.adjoint (operator (hk.toLp (Function.uncurry k))) =
      operator ((kernel_transpose_memLp k hk).toLp
        (Function.uncurry (fun x y => k y x))) :=
  operator_toLp_adjoint_eq_transpose k hk

#print axioms finite_tensor_operator
#print axioms square_integrable_norm
#print axioms real_L2_square_integral
#print axioms dominated_kernel_memLp
#print axioms dominated_kernel_norm_sq
#print axioms dominated_kernel_HS
#print axioms real_cutoff_adjoint
end HBL.V7.CutoffOperator
