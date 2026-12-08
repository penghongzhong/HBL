import HBL.V7.DotItem19.Item19OriginalNormalizedUniqueness
import HBL.V7.DotItem19.Item19TwoChannelPhysicalEquations

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

theorem plus_Fredholm_any_physical_representative
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (x : RealL2 halfLineMeasure)
    (hx : (1-weightedBirmanSchwingerOperator) x =
      weightedSourceFredholmRightHandSide σ (by linarith) F hF) :
    let g := undress (weightedPotentialOperator x) + F
    InWeightedL2 σ g ∧
    (x : ℝ → ℝ) =ᵐ[halfLineMeasure] (fun r => (1+r^2)⁻¹ * physicalGreen g r) := by
  let P := undress (weightedPotentialOperator x)
  have hP : InWeightedL2 σ P := undress_weighted _ _ hσhi
  have hg : InWeightedL2 σ (P+F) := by
    unfold InWeightedL2
    convert hP.add hF using 1
    funext t
    simp only [Pi.add_apply,mul_add]
  have hi := (physical_source_integrable_and_first_moment σ hσlo P hP).1
  have hj := (physical_source_integrable_and_first_moment σ hσlo F hF).1
  have hmerge (r : ℝ) (hr : 0 ≤ r) :
      physicalGreen (P+F) r = physicalGreen P r + physicalGreen F r := by
    have row (u : ℝ → ℝ) (hu : Integrable u halfLineMeasure) :
        Integrable (fun t => min r t*u t) halfLineMeasure := by
      apply (hu.norm.const_mul r).mono'
        ((continuous_const.min continuous_id).aestronglyMeasurable.mul hu.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      change ‖min r t * u t‖ ≤ r*‖u t‖
      rw [norm_mul,Real.norm_of_nonneg (le_min hr ht'.le)]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    unfold physicalGreen
    simp only [Pi.add_apply,mul_add]
    exact integral_add (row P hi) (row F hj)
  dsimp only
  refine ⟨hg,?_⟩
  have hEq : x = weightedFreeGreenOperator (weightedPotentialOperator x) +
      weightedSourceFredholmRightHandSide σ (by linarith) F hF :=
    by
      change x - weightedFreeGreenOperator (weightedPotentialOperator x) = _ at hx
      exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)
  change (x : ℝ → ℝ) =ᵐ[halfLineMeasure] (fun r => (1+r^2)⁻¹ * physicalGreen (P+F) r)
  calc
    _ =ᵐ[halfLineMeasure]
      (weightedFreeGreenOperator (weightedPotentialOperator x) : ℝ → ℝ) +
        (weightedSourceFredholmRightHandSide σ (by linarith) F hF : ℝ → ℝ) :=
        hEq ▸ Lp.coeFn_add _ _
    _ =ᵐ[halfLineMeasure] _ := by
      filter_upwards [actual_free_Green_representative (weightedPotentialOperator x),
        actual_source_Green_representative σ (by linarith) F hF,
        ae_restrict_mem (μ := volume) measurableSet_Ioi] with r h1 h2 hr
      have hr' : 0 < r := hr
      rw [Pi.add_apply,h1,h2,hmerge r hr'.le,mul_add]
      rfl

theorem plus_Fredholm_any_original_equation
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (x : RealL2 halfLineMeasure)
    (he : (1-weightedBirmanSchwingerOperator) x =
      weightedSourceFredholmRightHandSide σ (by linarith) F hF) :
    let h := physicalGreen (undress (weightedPotentialOperator x) + F)
    (hPlusApply h =ᵐ[halfLineMeasure] F) ∧
    h 0 = 0 ∧ Tendsto (deriv h) atTop (𝓝 0) ∧ InWeightedL2 (-σ) h := by
  dsimp only
  let g := undress (weightedPotentialOperator x) + F
  let h := physicalGreen g
  change (hPlusApply h =ᵐ[halfLineMeasure] F) ∧
    h 0 = 0 ∧ Tendsto (deriv h) atTop (𝓝 0) ∧ InWeightedL2 (-σ) h
  obtain ⟨hg,hx⟩ := plus_Fredholm_any_physical_representative σ hσlo hσhi F hF x he
  refine ⟨?_,physicalGreen_original_boundary σ hσlo g hg⟩
  have hi := (physical_source_integrable_and_first_moment σ hσlo g hg).1
  filter_upwards [physicalGreen_second_deriv g hi,actual_plus_undress x h hx] with r hd hp
  have hd' : deriv (deriv h) r = -g r := hd.deriv
  unfold hPlusApply
  rw [hd',neg_neg,show g r = undress (weightedPotentialOperator x) r + F r from rfl,
    hp,physicalHartree_eq_nonlocalApply,potential]
  ring

#print axioms plus_Fredholm_any_physical_representative
#print axioms plus_Fredholm_any_original_equation
end HBL.V7.Item19
