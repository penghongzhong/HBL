import HBL.V7.DotItem19.Item19ActualWeightedGreenRepresentative

noncomputable section
open Filter MeasureTheory
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

def undress (f : RealL2 halfLineMeasure) (t : ℝ) := (1+t^2)⁻¹*f t

theorem undress_weighted (f : RealL2 halfLineMeasure) (σ : ℝ) (hσ : σ ≤ 2) :
    InWeightedL2 σ (undress f) := by
  have hc : Continuous (fun t : ℝ => 1+t^2) := by fun_prop
  have hw : Continuous (affineJapaneseWeight σ) := by
    unfold affineJapaneseWeight
    exact hc.rpow_const fun t => Or.inl (by positivity)
  have hd : Continuous (fun t : ℝ => (1+t^2)⁻¹) := by
    exact hc.inv₀ (by intro; positivity)
  unfold InWeightedL2
  refine (Lp.memLp f).of_le_mul (c := 1)
    (hw.aestronglyMeasurable.mul (hd.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))) ?_
  filter_upwards with t
  unfold undress
  have hP : 0 < 1+t^2 := by positivity
  have hW : 0 ≤ affineJapaneseWeight σ t := by unfold affineJapaneseWeight; positivity
  have hb : affineJapaneseWeight σ t ≤ 1+t^2 := by
    unfold affineJapaneseWeight
    nth_rw 2 [← Real.rpow_one (1+t^2)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t]) (by linarith)
  rw [norm_mul,norm_mul, Real.norm_of_nonneg hW,Real.norm_of_nonneg (inv_nonneg.mpr hP.le),
    ← mul_assoc,one_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rwa [← div_eq_mul_inv,div_le_one hP]

theorem plus_Fredholm_continuous_physical_representative
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (hcharge : channelPairing HartreeChannel.plus F = 0) :
    let x := (weightedSourceFredholmSolution σ (by linarith) F hF hcharge :
      RealL2 halfLineMeasure)
    let g := undress (weightedPotentialOperator x) + F
    InWeightedL2 σ g ∧
    (x : ℝ → ℝ) =ᵐ[halfLineMeasure] (fun r => (1+r^2)⁻¹ * physicalGreen g r) := by
  let x := (weightedSourceFredholmSolution σ (by linarith) F hF hcharge :
    RealL2 halfLineMeasure)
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
    weightedSourceFredholmSolution_green_equation σ (by linarith) F hF hcharge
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

#print axioms plus_Fredholm_continuous_physical_representative
end HBL.V7.Item19
