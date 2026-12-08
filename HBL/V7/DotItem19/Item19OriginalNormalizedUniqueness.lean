import HBL.V7.DotItem19.Item19OriginalTestNormalization

noncomputable section
open Filter MeasureTheory
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

theorem dress_injective_ae (σ : ℝ) (hσhi : σ ≤ 2)
    (h k : ℝ → ℝ) (hh : InWeightedL2 (-σ) h) (hk : InWeightedL2 (-σ) k)
    (he : (dress_memLp σ hσhi h hh).toLp (dress h) =
      (dress_memLp σ hσhi k hk).toLp (dress k)) :
    h =ᵐ[halfLineMeasure] k := by
  have hhk := ((dress_memLp σ hσhi h hh).coeFn_toLp).symm.trans
    (he ▸ (dress_memLp σ hσhi k hk).coeFn_toLp)
  filter_upwards [hhk] with r hr
  unfold dress at hr
  exact mul_left_cancel₀ (by positivity : (1+r^2)⁻¹ ≠ 0) hr

theorem plus_original_normalized_uniqueness
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F ζ h k : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (hcharge : channelPairing HartreeChannel.plus F = 0)
    (hc : Continuous ζ) (hs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonancePlus r ∂halfLineMeasure) ≠ 0)
    (hh : InWeightedL2 (-σ) h) (hk : InWeightedL2 (-σ) k)
    (hbh : ZeroSlopeDirichlet h) (hbk : ZeroSlopeDirichlet k)
    (heh : hPlusApply h =ᵐ[halfLineMeasure] F) (hek : hPlusApply k =ᵐ[halfLineMeasure] F)
    (hzh : (∫ r, ζ r*h r ∂halfLineMeasure) = 0)
    (hzk : (∫ r, ζ r*k r ∂halfLineMeasure) = 0) :
    h =ᵐ[halfLineMeasure] k := by
  obtain ⟨u,_,hu⟩ := plus_weighted_exact_test_unique σ (by linarith) F ζ hF hcharge hc hs hζ
  have hN (v : ℝ → ℝ) (hv : InWeightedL2 (-σ) v)
      (hb : ZeroSlopeDirichlet v) (he : hPlusApply v =ᵐ[halfLineMeasure] F)
      (hz : (∫ r, ζ r*v r ∂halfLineMeasure) = 0) :
      (dress_memLp σ hσhi v hv).toLp (dress v) = u :=
    hu _ ⟨plus_reverse_original_equation σ hσlo hσhi F v hF hv hb he,
      (physicalTestFunctional_eval ζ hc hs _ v
        (dress_memLp σ hσhi v hv).coeFn_toLp).trans hz⟩
  exact dress_injective_ae σ hσhi h k hh hk ((hN h hh hbh heh hzh).trans (hN k hk hbk hek hzk).symm)

theorem minus_original_normalized_uniqueness
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F ζ h k : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (hcharge : channelPairing HartreeChannel.minus F = 0)
    (hc : Continuous ζ) (hs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonanceMinus r ∂halfLineMeasure) ≠ 0)
    (hh : InWeightedL2 (-σ) h) (hk : InWeightedL2 (-σ) k)
    (hbh : ZeroSlopeDirichlet h) (hbk : ZeroSlopeDirichlet k)
    (heh : hMinusApply h =ᵐ[halfLineMeasure] F) (hek : hMinusApply k =ᵐ[halfLineMeasure] F)
    (hzh : (∫ r, ζ r*h r ∂halfLineMeasure) = 0)
    (hzk : (∫ r, ζ r*k r ∂halfLineMeasure) = 0) :
    h =ᵐ[halfLineMeasure] k := by
  obtain ⟨u,_,hu⟩ := minus_weighted_exact_test_unique σ (by linarith) F ζ hF hcharge hc hs hζ
  have hN (v : ℝ → ℝ) (hv : InWeightedL2 (-σ) v)
      (hb : ZeroSlopeDirichlet v) (he : hMinusApply v =ᵐ[halfLineMeasure] F)
      (hz : (∫ r, ζ r*v r ∂halfLineMeasure) = 0) :
      (dress_memLp σ hσhi v hv).toLp (dress v) = u :=
    hu _ ⟨minus_reverse_original_equation σ hσlo hσhi F v hF hv hb he,
      (physicalTestFunctional_eval ζ hc hs _ v
        (dress_memLp σ hσhi v hv).coeFn_toLp).trans hz⟩
  exact dress_injective_ae σ hσhi h k hh hk ((hN h hh hbh heh hzh).trans (hN k hk hbk hek hzk).symm)

#print axioms plus_original_normalized_uniqueness
#print axioms minus_original_normalized_uniqueness
end HBL.V7.Item19
