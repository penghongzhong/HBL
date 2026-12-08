import HBL.V7.DotItem19.Item19TwoChannelReverse
import HBL.V7.DotItem19.Item19ResonanceGauge
import HBL.WeightedHartreeSquareIdentity
import HBL.WeightedPhaseZeroModeBridge

noncomputable section
open Filter MeasureTheory
open scoped RealInnerProductSpace
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

def dressedTest (ζ : ℝ → ℝ) (r : ℝ) := (1+r^2)*ζ r

theorem dressedTest_memLp (ζ : ℝ → ℝ) (hc : Continuous ζ) (hs : HasCompactSupport ζ) :
    MemLp (dressedTest ζ) 2 halfLineMeasure := by
  have hP : Continuous fun r : ℝ => 1+r^2 := by fun_prop
  exact (hP.mul hc).memLp_of_hasCompactSupport hs.mul_left

def physicalTestFunctional (ζ : ℝ → ℝ) (hc : Continuous ζ) (hs : HasCompactSupport ζ) :
    RealL2 halfLineMeasure →ₗ[ℝ] ℝ :=
  (innerSL ℝ ((dressedTest_memLp ζ hc hs).toLp (dressedTest ζ))).toLinearMap

theorem physicalTestFunctional_eval
    (ζ : ℝ → ℝ) (hc : Continuous ζ) (hs : HasCompactSupport ζ)
    (x : RealL2 halfLineMeasure) (h : ℝ → ℝ)
    (hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] dress h) :
    physicalTestFunctional ζ hc hs x = ∫ r, ζ r*h r ∂halfLineMeasure := by
  change inner ℝ ((dressedTest_memLp ζ hc hs).toLp (dressedTest ζ)) x = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(dressedTest_memLp ζ hc hs).coeFn_toLp,hx] with r hζ hr
  rw [hζ,hr,Real.inner_apply,dressedTest,dress]
  field_simp

theorem plus_weighted_exact_test_unique
    (σ : ℝ) (hσ : 1 < σ) (F ζ : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (hcharge : channelPairing HartreeChannel.plus F = 0)
    (hc : Continuous ζ) (hs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonancePlus r ∂halfLineMeasure) ≠ 0) :
    ∃! x : RealL2 halfLineMeasure,
      (1-weightedBirmanSchwingerOperator) x =
        weightedSourceFredholmRightHandSide σ hσ F hF ∧
      physicalTestFunctional ζ hc hs x = 0 := by
  let A := (1-weightedBirmanSchwingerOperator).toLinearMap
  let ψ := weightedScaleResonanceL2
  have hψ : A ψ = 0 := by
    change ψ-weightedBirmanSchwingerOperator ψ = 0
    rw [weightedBirmanSchwinger_scale_fixed,sub_self]
  have hrepr : (ψ : ℝ → ℝ) =ᵐ[halfLineMeasure] dress resonancePlus :=
    weightedScaleResonanceL2_ae.trans (Eventually.of_forall weightedScaleResonance_closed)
  have hζ' : physicalTestFunctional ζ hc hs ψ ≠ 0 := by
    rwa [physicalTestFunctional_eval ζ hc hs ψ resonancePlus hrepr]
  refine normalized_solution_of_resonant_kernel A (physicalTestFunctional ζ hc hs) ψ
    (weightedSourceFredholmSolution σ hσ F hF hcharge)
    (weightedSourceFredholmRightHandSide σ hσ F hF) hψ hζ'
    (weightedSourceFredholmSolution_equation σ hσ F hF hcharge) ?_
  intro x hx
  change x-weightedBirmanSchwingerOperator x = 0 at hx
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (weightedBirmanSchwinger_fixed_mem_span x (sub_eq_zero.mp hx).symm)
  exact ⟨a,ha.symm⟩

theorem minus_weighted_exact_test_unique
    (σ : ℝ) (hσ : 1 < σ) (F ζ : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (hcharge : channelPairing HartreeChannel.minus F = 0)
    (hc : Continuous ζ) (hs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonanceMinus r ∂halfLineMeasure) ≠ 0) :
    ∃! x : RealL2 halfLineMeasure,
      (1-weightedPhaseBirman) x =
        weightedSourceFredholmRightHandSide σ hσ F hF ∧
      physicalTestFunctional ζ hc hs x = 0 := by
  let A := (1-weightedPhaseBirman).toLinearMap
  let ψ := weightedPhaseResonanceL2
  have hψ : A ψ = 0 := by
    change ψ-weightedPhaseBirman ψ = 0
    unfold ψ weightedPhaseResonanceL2
    rw [map_smul,weightedPhaseBirman_sine_one_fixed,sub_self]
  have hrepr : (ψ : ℝ → ℝ) =ᵐ[halfLineMeasure] dress resonanceMinus := by
    refine weightedPhaseResonanceL2_ae.trans (Eventually.of_forall fun r => ?_)
    unfold weightedPhaseResonance dress
    rw [affineJapaneseDecay_two,mul_comm]
  have hζ' : physicalTestFunctional ζ hc hs ψ ≠ 0 := by
    rwa [physicalTestFunctional_eval ζ hc hs ψ resonanceMinus hrepr]
  obtain ⟨u,hu,_⟩ := existsUnique_phaseWeightedSourceFredholmSolve σ hσ F hF hcharge
  refine normalized_solution_of_resonant_kernel A (physicalTestFunctional ζ hc hs) ψ u
    (weightedSourceFredholmRightHandSide σ hσ F hF) hψ hζ' hu ?_
  intro x hx
  have hxx : x ∈ (1-weightedPhaseBirman).ker := hx
  rw [weightedPhaseFredholm_kernel_eq_sine_span] at hxx
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hxx
  refine ⟨2*a,?_⟩
  unfold ψ weightedPhaseResonanceL2
  rw [smul_smul,show 2*a*(1/2:ℝ)=a by ring]
  exact ha.symm

#print axioms physicalTestFunctional_eval
#print axioms plus_weighted_exact_test_unique
#print axioms minus_weighted_exact_test_unique
end HBL.V7.Item19
