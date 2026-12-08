import HBL.V7.DotItem19.Item19PhysicalNormalizedExistence
import HBL.V7.DotItem19.Item19OriginalGreenTailBounds

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

def ExactPhysicalTails (σ : ℝ) (h g : ℝ → ℝ) : Prop :=
  InWeightedL2 σ g ∧
  (∀ r, 0 ≤ r → h r = (∫ t in Iic r, t*g t ∂halfLineMeasure) +
    r*(∫ t in Ioi r, g t ∂halfLineMeasure)) ∧
  (∀ r, deriv h r = ∫ t in Ioi r, g t ∂halfLineMeasure) ∧
  Tendsto h atTop (𝓝 (∫ t, t*g t ∂halfLineMeasure)) ∧
  (∀ r, 0 < r → |deriv h r| ≤
    (r^(1/2-σ) / Real.sqrt (2*σ-1))*sourceTailNorm σ g r) ∧
  (∀ r, 0 < r → |h r - (∫ t, t*g t ∂halfLineMeasure)| ≤
    (r^(3/2-σ) / Real.sqrt (2*σ-3))*sourceTailNorm σ g r)

theorem physicalGreen_has_exact_tails (σ : ℝ) (hσ : 3/2 < σ)
    (g : ℝ → ℝ) (hg : InWeightedL2 σ g) :
    ExactPhysicalTails σ (physicalGreen g) g := by
  obtain ⟨hi,hm⟩ := physical_source_integrable_and_first_moment σ hσ g hg
  exact ⟨hg, physicalGreen_split g hi, fun r => (physicalGreen_hasDerivAt g hi r).deriv,
    physicalGreen_tendsto_moment g hi hm,
    fun r hr => physicalGreen_derivative_sharp_bound σ hσ g hg hr,
    fun r hr => physicalGreen_moment_sharp_bound σ hσ g hg hr⟩

theorem physicalGreen_congr_source (g k : ℝ → ℝ)
    (he : g =ᵐ[halfLineMeasure] k) : physicalGreen g = physicalGreen k := by
  funext r
  unfold physicalGreen
  apply integral_congr_ae
  filter_upwards [he] with t ht using congrArg (min r t * ·) ht

theorem plus_original_normalized_with_exact_tails
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F ζ : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (hcharge : channelPairing HartreeChannel.plus F = 0)
    (hc : Continuous ζ) (hs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonancePlus r ∂halfLineMeasure) ≠ 0) :
    ∃ h : ℝ → ℝ, ZeroSlopeDirichlet h ∧ InWeightedL2 (-σ) h ∧
      (hPlusApply h =ᵐ[halfLineMeasure] F) ∧
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
      ExactPhysicalTails σ h (fun r => (9 / (1+r^2)^2) * h r + nonlocalApply h r + F r) ∧
      ∀ k : ℝ → ℝ, ZeroSlopeDirichlet k → InWeightedL2 (-σ) k →
        (hPlusApply k =ᵐ[halfLineMeasure] F) →
        (∫ r, ζ r*k r ∂halfLineMeasure) = 0 → h =ᵐ[halfLineMeasure] k := by
  obtain ⟨u,⟨he,hz⟩,_⟩ := plus_weighted_exact_test_unique σ (by linarith) F ζ hF hcharge hc hs hζ
  let g := undress (weightedPotentialOperator u) + F
  let h := physicalGreen g
  obtain ⟨hg,hu⟩ := plus_Fredholm_any_physical_representative σ hσlo hσhi F hF u he
  obtain ⟨hode,_,_,hw⟩ := plus_Fredholm_any_original_equation σ hσlo hσhi F hF u he
  have hi := (physical_source_integrable_and_first_moment σ hσlo g hg).1
  have hb : ZeroSlopeDirichlet h := physicalGreen_zeroSlopeDirichlet g hi
  have hn : (∫ r, ζ r*h r ∂halfLineMeasure) = 0 :=
    (physicalTestFunctional_eval ζ hc hs u h hu).symm.trans hz
  let q : ℝ → ℝ := fun r => (9 / (1+r^2)^2) * h r + nonlocalApply h r + F r
  have hq : g =ᵐ[halfLineMeasure] q := by
    filter_upwards [actual_plus_undress u h hu] with r hr
    rw [physicalHartree_eq_nonlocalApply] at hr
    exact congrArg (· + F r) hr
  have hqw : InWeightedL2 σ q := by
    change MemLp (fun r => affineJapaneseWeight σ r * q r) 2 halfLineMeasure
    change MemLp (fun r => affineJapaneseWeight σ r * g r) 2 halfLineMeasure at hg
    refine MemLp.ae_eq ?_ hg
    filter_upwards [hq] with r hr using congrArg (affineJapaneseWeight σ r * ·) hr
  have ht : ExactPhysicalTails σ h q := by
    change ExactPhysicalTails σ (physicalGreen g) q
    rw [physicalGreen_congr_source g q hq]
    exact physicalGreen_has_exact_tails σ hσlo q hqw
  refine ⟨h,hb,hw,hode,hn,ht,?_⟩
  intro k hbk hwk hok hnk
  exact plus_original_normalized_uniqueness σ hσlo hσhi F ζ h k hF hcharge hc hs hζ
    hw hwk hb hbk hode hok hn hnk

theorem minus_original_normalized_with_exact_tails
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F ζ : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (hcharge : channelPairing HartreeChannel.minus F = 0)
    (hc : Continuous ζ) (hs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonanceMinus r ∂halfLineMeasure) ≠ 0) :
    ∃ h : ℝ → ℝ, ZeroSlopeDirichlet h ∧ InWeightedL2 (-σ) h ∧
      (hMinusApply h =ᵐ[halfLineMeasure] F) ∧
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
      ExactPhysicalTails σ h (fun r => potential r * h r + F r) ∧
      ∀ k : ℝ → ℝ, ZeroSlopeDirichlet k → InWeightedL2 (-σ) k →
        (hMinusApply k =ᵐ[halfLineMeasure] F) →
        (∫ r, ζ r*k r ∂halfLineMeasure) = 0 → h =ᵐ[halfLineMeasure] k := by
  obtain ⟨u,⟨he,hz⟩,_⟩ := minus_weighted_exact_test_unique σ (by linarith) F ζ hF hcharge hc hs hζ
  let g := undress (((3 : ℝ) • u)) + F
  let h := physicalGreen g
  obtain ⟨hg,hu⟩ := phase_Fredholm_physical_representative σ hσlo hσhi F hF u he
  obtain ⟨hode,_,_,hw⟩ := minus_Fredholm_original_equation σ hσlo hσhi F hF u he
  have hi := (physical_source_integrable_and_first_moment σ hσlo g hg).1
  have hb : ZeroSlopeDirichlet h := physicalGreen_zeroSlopeDirichlet g hi
  have hn : (∫ r, ζ r*h r ∂halfLineMeasure) = 0 :=
    (physicalTestFunctional_eval ζ hc hs u h hu).symm.trans hz
  let q : ℝ → ℝ := fun r => potential r * h r + F r
  have hq : g =ᵐ[halfLineMeasure] q := by
    filter_upwards [actual_minus_undress u h hu] with r hr
    exact congrArg (· + F r) hr
  have hqw : InWeightedL2 σ q := by
    change MemLp (fun r => affineJapaneseWeight σ r * q r) 2 halfLineMeasure
    change MemLp (fun r => affineJapaneseWeight σ r * g r) 2 halfLineMeasure at hg
    refine MemLp.ae_eq ?_ hg
    filter_upwards [hq] with r hr using congrArg (affineJapaneseWeight σ r * ·) hr
  have ht : ExactPhysicalTails σ h q := by
    change ExactPhysicalTails σ (physicalGreen g) q
    rw [physicalGreen_congr_source g q hq]
    exact physicalGreen_has_exact_tails σ hσlo q hqw
  refine ⟨h,hb,hw,hode,hn,ht,?_⟩
  intro k hbk hwk hok hnk
  exact minus_original_normalized_uniqueness σ hσlo hσhi F ζ h k hF hcharge hc hs hζ
    hw hwk hb hbk hode hok hn hnk

#print axioms plus_original_normalized_with_exact_tails
#print axioms minus_original_normalized_with_exact_tails
end HBL.V7.Item19
