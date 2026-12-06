import HBL.V7.CutoffTerminal
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators
namespace HBL.V7.CutoffAdjoint
open HBL.V7.CutoffTerminal HBL.V7.CutoffComplexBridge HBL.V7.ComplexKernel
open HBL.V7.CutoffMultipole HBL.Modulation.AffineTail

theorem actual_complex_left_pairing (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2 (halfLineMeasure.prod halfLineMeasure))
    (f g : L2C halfLineMeasure) :
    inner ℂ (operator (liftReal (hk.toLp (Function.uncurry k))) f) g =
      ∫ p : ℝ × ℝ, (k p.1 p.2 : ℂ) *
        (g p.1*conj (f p.2)) ∂(halfLineMeasure.prod halfLineMeasure) := by
  rw [inner_operator,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [liftReal_ae (hk.toLp (Function.uncurry k)),
    hk.coeFn_toLp,tensor_ae g f] with p h0 h1 ht
  change (hk.toLp (Function.uncurry k)) p = k p.1 p.2 at h1
  rw [h0,h1,ht]
  simp [RCLike.inner_apply,mul_comm]

theorem actual_complex_adjoint (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2 (halfLineMeasure.prod halfLineMeasure)) :
    ContinuousLinearMap.adjoint (operator (liftReal (hk.toLp (Function.uncurry k)))) =
      operator (liftReal ((HBL.L2Kernel.kernel_transpose_memLp k hk).toLp
        (Function.uncurry (fun x y => k y x)))) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  rw [actual_complex_left_pairing,actual_complex_weak_apply]
  calc
    (∫ p : ℝ × ℝ, (k p.2 p.1 : ℂ) * (g p.1 * conj (f p.2))
      ∂(halfLineMeasure.prod halfLineMeasure)) =
      ∫ p : ℝ × ℝ, (fun q : ℝ × ℝ =>
        (k q.1 q.2 : ℂ) * (conj (f q.1) * g q.2)) p.swap
        ∂(halfLineMeasure.prod halfLineMeasure) := by
          apply integral_congr_ae
          filter_upwards with p
          change (k p.2 p.1 : ℂ) * (g p.1 * conj (f p.2)) =
            (k p.2 p.1 : ℂ) * (conj (f p.2) * g p.1)
          ring
    _ = _ := MeasureTheory.integral_prod_swap
      (μ := halfLineMeasure) (ν := halfLineMeasure)
      (fun q : ℝ × ℝ => (k q.1 q.2 : ℂ) * (conj (f q.1)*g q.2))

theorem reversed_cutoff_kernel (outer inside : ℝ → ℝ) (r ρ : ℝ) :
    cutoffKernel outer inside ρ r = cutoffKernel inside outer r ρ := by
  unfold cutoffKernel
  rw [hartreeKernel_symm ρ r]
  ring

theorem reversed_cutoff_adjoint (outer inside : ℝ → ℝ)
    (hk : MemLp (Function.uncurry (cutoffKernel outer inside))
      2 (halfLineMeasure.prod halfLineMeasure)) :
    ∃ hr : MemLp (Function.uncurry (cutoffKernel inside outer))
        2 (halfLineMeasure.prod halfLineMeasure),
      ContinuousLinearMap.adjoint (operator (liftReal (hk.toLp _))) =
        operator (liftReal (hr.toLp _)) := by
  have hfun : Function.uncurry (fun x y => cutoffKernel outer inside y x) =
      Function.uncurry (cutoffKernel inside outer) := by
    funext p
    exact reversed_cutoff_kernel outer inside p.1 p.2
  have ht := HBL.L2Kernel.kernel_transpose_memLp (cutoffKernel outer inside) hk
  have hr : MemLp (Function.uncurry (cutoffKernel inside outer))
      2 (halfLineMeasure.prod halfLineMeasure) := hfun ▸ ht
  refine ⟨hr,?_⟩
  rw [actual_complex_adjoint]
  congr 2
  apply Lp.ext (μ := halfLineMeasure.prod halfLineMeasure)
  have hleft := ht.coeFn_toLp
  filter_upwards [hleft,hr.coeFn_toLp] with p hp hq
  rw [hp,hq]
  exact congrFun hfun p

theorem adjoint_rank_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (a b : E) :
    ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ a b) =
      InnerProductSpace.rankOne ℂ b a := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [InnerProductSpace.rankOne_apply,inner_smul_left,inner_smul_right,
    inner_conj_symm]
  ring

#print axioms actual_complex_left_pairing
#print axioms actual_complex_adjoint
#print axioms reversed_cutoff_kernel
#print axioms reversed_cutoff_adjoint
#print axioms adjoint_rank_one
end HBL.V7.CutoffAdjoint
