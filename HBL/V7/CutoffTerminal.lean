import HBL.V7.CutoffFiniteRank
import HBL.V7.CutoffComplexBridge
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators
namespace HBL.V7.CutoffTerminal
open HBL.V7.CutoffFiniteRank HBL.V7.CutoffComplexBridge
open HBL.V7.CutoffMultipole HBL.V7.CutoffWeights HBL.V7.CutoffRemainderHS
open HBL.V7.KernelEuler HBL.V7.ComplexKernel HBL.Modulation.AffineTail

theorem physical_complex_kernel_expansion (R : ℝ) (N : ℕ) (outer inside : ℝ → ℝ)
    (hR : 0 < R) (hmo : Measurable outer) (hmi : Measurable inside)
    (ho : ∀ r, r < 2*R → outer r = 0) (hi : ∀ r, R < r → inside r = 0)
    (hob : ∀ r, |outer r| ≤ 1) (hib : ∀ r, |inside r| ≤ 1) :
    ∃ (hk : MemLp (Function.uncurry (cutoffKernel outer inside))
      2 (halfLineMeasure.prod halfLineMeasure))
      (he : MemLp (Function.uncurry (cutoffRemainder outer inside N))
      2 (halfLineMeasure.prod halfLineMeasure)),
      let a : ℕ → HBL.L2Kernel.RealL2 halfLineMeasure := fun n =>
        (outer_factor_memLp R n outer hR hmo ho hob).toLp _
      let b : ℕ → HBL.L2Kernel.RealL2 halfLineMeasure := fun n =>
        (inner_factor_memLp R n inside hR hmi hi hib).toLp _
      operator (liftReal (hk.toLp _)) =
        (∑ n ∈ Finset.range (N+1), InnerProductSpace.rankOne ℂ (liftReal (a n)) (liftReal (b n))) +
        operator (liftReal (he.toLp _)) := by
  obtain ⟨hk,he,_⟩ := actual_finite_rank_expansion R N outer inside hR hmo hmi ho hi hob hib
  let a : ℕ → HBL.L2Kernel.RealL2 halfLineMeasure := fun n =>
    (outer_factor_memLp R n outer hR hmo ho hob).toLp _
  let b : ℕ → HBL.L2Kernel.RealL2 halfLineMeasure := fun n =>
    (inner_factor_memLp R n inside hR hmi hi hib).toLp _
  let E := he.toLp (Function.uncurry (cutoffRemainder outer inside N))
  let S : HBL.L2Kernel.RealKernelL2 halfLineMeasure :=
    ∑ n ∈ Finset.range (N+1), HBL.L2Kernel.tensor (a n) (b n)
  have hS : (S : ℝ × ℝ → ℝ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      fun p => ∑ n ∈ Finset.range (N+1), cutoffTerm outer inside n p.1 p.2 :=
    finite_tensor_ae (Finset.range (N+1)) a b outer inside
      (fun n => (outer_factor_memLp R n outer hR hmo ho hob).coeFn_toLp)
      (fun n => (inner_factor_memLp R n inside hR hmi hi hib).coeFn_toLp)
  have hK : ((S + E : HBL.L2Kernel.RealKernelL2 halfLineMeasure) : ℝ × ℝ → ℝ)
      =ᵐ[halfLineMeasure.prod halfLineMeasure] Function.uncurry (cutoffKernel outer inside) := by
    filter_upwards [Lp.coeFn_add S E,hS,he.coeFn_toLp] with p hp hs hE
    change E p = cutoffRemainder outer inside N p.1 p.2 at hE
    rw [hp,Pi.add_apply,hs,hE]
    exact (cutoff_split outer inside N p.1 p.2).symm
  have hEq : hk.toLp (Function.uncurry (cutoffKernel outer inside)) = S+E := by
    apply Lp.ext (μ := halfLineMeasure.prod halfLineMeasure)
    exact hk.coeFn_toLp.trans hK.symm
  refine ⟨hk,he,?_⟩
  change operator (liftReal (hk.toLp _)) = _ + operator (liftReal E)
  rw [hEq]
  exact complexify_finite_rank (Finset.range (N+1)) a b E

theorem actual_complex_weak_apply (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2 (halfLineMeasure.prod halfLineMeasure))
    (f g : L2C halfLineMeasure) :
    inner ℂ g (operator (liftReal (hk.toLp (Function.uncurry k))) f) =
      ∫ p : ℝ × ℝ, (k p.1 p.2 : ℂ) *
        (conj (g p.1)*f p.2) ∂(halfLineMeasure.prod halfLineMeasure) := by
  rw [inner_operator_rev,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [liftReal_ae (hk.toLp (Function.uncurry k)),
    hk.coeFn_toLp,tensor_ae g f] with p h0 h1 ht
  change (hk.toLp (Function.uncurry k)) p = k p.1 p.2 at h1
  rw [h0,h1,ht]
  simp [RCLike.inner_apply,map_mul,mul_comm]

theorem complex_rankOne_at_most_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (a b : E) :
    (InnerProductSpace.rankOne ℂ a b).rank ≤ 1 := by
  by_cases ha : a = 0
  · subst a
    have hz : InnerProductSpace.rankOne ℂ (0:E) b = 0 := by
      ext x
      simp
    rw [hz]
    simp
  · by_cases hb : b = 0
    · subst b
      have hz : InnerProductSpace.rankOne ℂ a (0:E) = 0 := by
        ext x
        simp
      rw [hz]
      simp
    · rw [InnerProductSpace.rank_rankOne ha hb]

theorem complex_rankOne_exact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) :
    (InnerProductSpace.rankOne ℂ a b).rank = 1 :=
  InnerProductSpace.rank_rankOne ha hb

#print axioms physical_complex_kernel_expansion
#print axioms actual_complex_weak_apply
#print axioms complex_rankOne_at_most_one
#print axioms complex_rankOne_exact
end HBL.V7.CutoffTerminal
