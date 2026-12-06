import HBL.V7.CutoffAdjoint
import Mathlib.Tactic

noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators
namespace HBL.V7.CutoffCombined
open HBL.V7.CutoffTerminal HBL.V7.CutoffComplexBridge HBL.V7.ComplexKernel
open HBL.V7.CutoffAdjoint HBL.V7.CutoffFiniteRank HBL.V7.CutoffWeights
open HBL.V7.CutoffMultipole HBL.V7.KernelEuler HBL.V7.Multipole HBL.Modulation.AffineTail

theorem actual_rank_one_apply (outer inside : ℝ → ℝ) (n : ℕ)
    (ha : MemLp (fun r => outer r * A n r) 2 halfLineMeasure)
    (hb : MemLp (fun r => B n r * inside r) 2 halfLineMeasure)
    (f : L2C halfLineMeasure) :
    (InnerProductSpace.rankOne ℂ (liftReal (ha.toLp _)) (liftReal (hb.toLp _)) f :
        ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun r => (outer r * A n r : ℝ) *
        (∫ ρ, (B n ρ * inside ρ : ℝ) * f ρ ∂halfLineMeasure) := by
  let a := liftReal (ha.toLp (fun r => outer r * A n r))
  let b := liftReal (hb.toLp (fun r => B n r * inside r))
  have hA : (a : ℝ → ℂ) =ᵐ[halfLineMeasure] fun r => (outer r * A n r : ℝ) := by
    filter_upwards [liftReal_ae (ha.toLp _),ha.coeFn_toLp] with r h1 h2
    change a r = _
    rw [h1,h2]
  have hB : (b : ℝ → ℂ) =ᵐ[halfLineMeasure] fun r => (B n r * inside r : ℝ) := by
    filter_upwards [liftReal_ae (hb.toLp _),hb.coeFn_toLp] with r h1 h2
    change b r = _
    rw [h1,h2]
  have hinner : inner ℂ b f =
      ∫ ρ, (B n ρ * inside ρ : ℝ) * f ρ ∂halfLineMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hB] with r hr
    rw [hr]
    simp [RCLike.inner_apply, mul_comm]
  change ((InnerProductSpace.rankOne ℂ a b f : L2C halfLineMeasure) : ℝ → ℂ) =ᵐ[_] _
  rw [InnerProductSpace.rankOne_apply,hinner]
  filter_upwards [Lp.coeFn_smul
    (∫ ρ, (B n ρ * inside ρ : ℝ) * f ρ ∂halfLineMeasure) a,hA] with r hr ha'
  rw [hr,Pi.smul_apply,ha',smul_eq_mul,mul_comm]

theorem normalized_cutoff_combined {ι : Type*} (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (outer inside : ℝ → ℝ)
      (hR : 0 < R) (hmo : Measurable outer) (hmi : Measurable inside)
      (ho : ∀ r, r < 2*R → outer r = 0) (hi : ∀ r, R < r → inside r = 0)
      (hob : ∀ r, |outer r| ≤ 1) (hib : ∀ r, |inside r| ≤ 1),
      ∃ (hk : MemLp (Function.uncurry (cutoffKernel outer inside)) 2
          (halfLineMeasure.prod halfLineMeasure))
        (he : MemLp (Function.uncurry (cutoffRemainder outer inside N)) 2
          (halfLineMeasure.prod halfLineMeasure))
        (hr : MemLp (Function.uncurry (cutoffKernel inside outer)) 2
          (halfLineMeasure.prod halfLineMeasure)),
        let a : ℕ → HBL.L2Kernel.RealL2 halfLineMeasure := fun n =>
          (outer_factor_memLp R n outer hR hmo ho hob).toLp _
        let b : ℕ → HBL.L2Kernel.RealL2 halfLineMeasure := fun n =>
          (inner_factor_memLp R n inside hR hmi hi hib).toLp _
        let T := operator (liftReal (hk.toLp _))
        let E := operator (liftReal (he.toLp _))
        (T = (∑ n ∈ Finset.range (N+1),
          InnerProductSpace.rankOne ℂ (liftReal (a n)) (liftReal (b n))) + E) ∧
        (∀ n, (InnerProductSpace.rankOne ℂ (liftReal (a n)) (liftReal (b n))).rank ≤ 1) ∧
        (ContinuousLinearMap.adjoint T = operator (liftReal (hr.toLp _))) ∧
        (∀ basis : HilbertBasis ι ℂ (L2C halfLineMeasure),
          Summable (fun i => ‖E (basis i)‖^2) ∧
          (∑' i, ‖E (basis i)‖^2) ≤
            C^2 * (∫ r, (outerWeight R (2*N+3) r)^2 ∂halfLineMeasure) *
              (∫ r, (innerWeight R (2*N+3) r)^2 ∂halfLineMeasure)) := by
  obtain ⟨C,hC,hHS⟩ := actual_complex_cutoff_HS_sq (ι := ι) N
  refine ⟨C,hC,?_⟩
  intro R outer inside hR hmo hmi ho hi hob hib
  obtain ⟨hk,he,hE⟩ := physical_complex_kernel_expansion R N outer inside
    hR hmo hmi ho hi hob hib
  obtain ⟨hr,hrev⟩ := reversed_cutoff_adjoint outer inside hk
  obtain ⟨_,hs⟩ := hHS R outer inside hR hmo hmi ho hi hob hib
  refine ⟨hk,he,hr, hE, ?_, hrev, ?_⟩
  · intro n
    exact complex_rankOne_at_most_one _ _
  · exact hs

theorem zero_outer_rank {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : E) : (InnerProductSpace.rankOne ℂ (0:E) b).rank = 0 := by
  have h : InnerProductSpace.rankOne ℂ (0:E) b = 0 := by
    ext x
    simp
  rw [h]
  simp

#print axioms actual_rank_one_apply
#print axioms normalized_cutoff_combined
#print axioms zero_outer_rank
end HBL.V7.CutoffCombined
