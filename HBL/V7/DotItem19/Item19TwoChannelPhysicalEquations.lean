import HBL.V7.DotItem19.Item19PhysicalPotential
import HBL.V7.DotItem19.Item19PhasePhysicalLift
import HBL.V7.DotItem19.Item19GreenSecondDerivative

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

theorem physicalGreen_original_boundary (σ : ℝ) (hσ : 3/2 < σ)
    (g : ℝ → ℝ) (hg : InWeightedL2 σ g) :
    physicalGreen g 0 = 0 ∧
      Tendsto (deriv (physicalGreen g)) atTop (𝓝 0) ∧
      InWeightedL2 (-σ) (physicalGreen g) := by
  obtain ⟨hi,hm⟩ := physical_source_integrable_and_first_moment σ hσ g hg
  exact ⟨physicalGreen_zero g, physicalGreen_zero_slope g hi,
    physicalGreen_mem_weighted g hi hm σ (by linarith)⟩

theorem plus_Fredholm_original_equation
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (hcharge : channelPairing HartreeChannel.plus F = 0) :
    let x := (weightedSourceFredholmSolution σ (by linarith) F hF hcharge :
      RealL2 halfLineMeasure)
    let h := physicalGreen (undress (weightedPotentialOperator x) + F)
    (hPlusApply h =ᵐ[halfLineMeasure] F) ∧
    h 0 = 0 ∧ Tendsto (deriv h) atTop (𝓝 0) ∧ InWeightedL2 (-σ) h := by
  dsimp only
  let x := (weightedSourceFredholmSolution σ (by linarith) F hF hcharge :
    RealL2 halfLineMeasure)
  let g := undress (weightedPotentialOperator x) + F
  let h := physicalGreen g
  change (hPlusApply h =ᵐ[halfLineMeasure] F) ∧
    h 0 = 0 ∧ Tendsto (deriv h) atTop (𝓝 0) ∧ InWeightedL2 (-σ) h
  obtain ⟨hg,hx⟩ := plus_Fredholm_continuous_physical_representative σ hσlo hσhi F hF hcharge
  refine ⟨?_,physicalGreen_original_boundary σ hσlo g hg⟩
  have hi := (physical_source_integrable_and_first_moment σ hσlo g hg).1
  filter_upwards [physicalGreen_second_deriv g hi,actual_plus_undress x h hx] with r hd hp
  have hd' : deriv (deriv h) r = -g r := hd.deriv
  unfold hPlusApply
  rw [hd',neg_neg,show g r = undress (weightedPotentialOperator x) r + F r from rfl,
    hp,physicalHartree_eq_nonlocalApply,potential]
  ring

theorem minus_Fredholm_original_equation
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F : ℝ → ℝ) (hF : InWeightedL2 σ F) (x : RealL2 halfLineMeasure)
    (hx : (1 - weightedPhaseBirman) x =
      weightedSourceFredholmRightHandSide σ (by linarith) F hF) :
    let h := physicalGreen (undress ((3 : ℝ) • x) + F)
    (hMinusApply h =ᵐ[halfLineMeasure] F) ∧
    h 0 = 0 ∧ Tendsto (deriv h) atTop (𝓝 0) ∧ InWeightedL2 (-σ) h := by
  dsimp only
  let g := undress ((3 : ℝ) • x) + F
  let h := physicalGreen g
  change (hMinusApply h =ᵐ[halfLineMeasure] F) ∧
    h 0 = 0 ∧ Tendsto (deriv h) atTop (𝓝 0) ∧ InWeightedL2 (-σ) h
  obtain ⟨hg,hw⟩ := phase_Fredholm_physical_representative σ hσlo hσhi F hF x hx
  refine ⟨?_,physicalGreen_original_boundary σ hσlo g hg⟩
  have hi := (physical_source_integrable_and_first_moment σ hσlo g hg).1
  filter_upwards [physicalGreen_second_deriv g hi,actual_minus_undress x h hw] with r hd hp
  have hd' : deriv (deriv h) r = -g r := hd.deriv
  unfold hMinusApply
  rw [hd',neg_neg,show g r = undress ((3 : ℝ) • x) r + F r from rfl,hp]
  ring

#print axioms physicalGreen_original_boundary
#print axioms plus_Fredholm_original_equation
#print axioms minus_Fredholm_original_equation
end HBL.V7.Item19
