import HBL.SelectedClockSourceVariationUnweighted

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.SourceVariationScale
open HBL.DynamicAudit.RowDifference HBL.DynamicAudit.DilationMoment
open HBL.DynamicAudit.SourceVariationUnweighted

/-- A second-order change of the chirp parameter restores a first-order
row bound with just one frequency moment. This is an explicit alternative
to assuming a second moment of the actual source. The scale budgets remain
hypotheses to be proved on the selected orbit. -/
theorem changedRow_first_moment_scale_sq (c₀ c₁ : ℂ) (p₀ p₁ a b δ C M : ℝ)
    (f₀ f₁ : ℝ → ℂ) (hf₀ : Differentiable ℝ f₀) (hf₁ : Continuous f₁)
    (hab : a ≤ b)
    (G : ℝ → ℝ) (nu : Measure ℝ) (hG : MemLp G 2 nu)
    (hbound : ∀ r d, d ∈ Icc a b →
      |Real.exp (-d)*r| * ‖deriv f₀ (Real.exp (-d)*r)‖ ≤ G r)
    (hbase : MemLp (dilate f₀ a) 2 nu)
    (hmoment : MemLp (fun r => |r| * ‖dilate f₀ a r‖) 2 nu)
    (hinput : MemLp (fun r => dilate f₁ b r - dilate f₀ b r) 2 nu)
    (hc₀ : ‖c₀‖ ≤ C) (hc₁ : ‖c₁‖ ≤ C)
    (hcd : ‖c₁-c₀‖ ≤ C*δ) (hd : b-a ≤ δ) (hp : |p₁-p₀| ≤ δ^2)
    (hGI : (∫ r, (G r)^2 ∂nu) ≤ M^2)
    (hBI : (∫ r, ‖dilate f₀ a r‖^2 ∂nu) ≤ M^2)
    (hMI : (∫ r, (|r| * ‖dilate f₀ a r‖)^2 ∂nu) ≤ M^2)
    (hII : (∫ r, ‖dilate f₁ b r-dilate f₀ b r‖^2 ∂nu) ≤ δ^2*M^2) :
    (∫ r, ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖^2 ∂nu) ≤
      26*C^2*δ^2*M^2 := by
  have h0 := pow_le_pow_left₀ (norm_nonneg c₀) hc₀ 2
  have h1 := pow_le_pow_left₀ (norm_nonneg c₁) hc₁ 2
  have h2 := pow_le_pow_left₀ (norm_nonneg (c₁-c₀)) hcd 2
  have h3 := pow_le_pow_left₀ (sub_nonneg.mpr hab) hd 2
  have hA : ‖c₁‖^2 * (∫ r, ‖dilate f₁ b r-dilate f₀ b r‖^2 ∂nu)
      ≤ C^2*δ^2*M^2 := by
    calc
      _ ≤ ‖c₁‖^2*(δ^2*M^2) := mul_le_mul_of_nonneg_left hII (sq_nonneg _)
      _ ≤ C^2*(δ^2*M^2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hB : ‖c₁‖^2*(b-a)^2*(∫ r, (G r)^2 ∂nu) ≤ C^2*δ^2*M^2 := by
    calc
      _ ≤ ‖c₁‖^2*(b-a)^2*M^2 := mul_le_mul_of_nonneg_left hGI (by positivity)
      _ ≤ C^2*δ^2*M^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h3 (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hE : ‖c₁-c₀‖^2*(∫ r, ‖dilate f₀ a r‖^2 ∂nu) ≤ C^2*δ^2*M^2 := by
    calc
      _ ≤ ‖c₁-c₀‖^2*M^2 := mul_le_mul_of_nonneg_left hBI (sq_nonneg _)
      _ ≤ (C*δ)^2*M^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by ring
  have hF : ‖c₀‖^2*(2 * |p₁-p₀|)*(∫ r, (|r| * ‖dilate f₀ a r‖)^2 ∂nu) ≤
      2*(C^2*δ^2*M^2) := by
    calc
      _ ≤ ‖c₀‖^2*(2 * |p₁-p₀|)*M^2 := mul_le_mul_of_nonneg_left hMI (by positivity)
      _ ≤ C^2*(2*δ^2)*M^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h0 (mul_le_mul_of_nonneg_left hp (by norm_num))
            (by positivity) (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have ht := changedRow_joint_sq c₀ c₁ p₀ p₁ a b f₀ f₁ hf₀ hf₁ hab G nu hG hbound hbase hmoment hinput
  nlinarith only [ht,hA,hB,hE,hF]

#print axioms changedRow_first_moment_scale_sq
end HBL.DynamicAudit.SourceVariationScale
