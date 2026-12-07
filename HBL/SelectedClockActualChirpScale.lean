import HBL.SelectedClockSourceVariationScale
import HBL.SelectedClockExactChirp

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.ActualChirpScale
open HBL.DynamicAudit.RowDifference HBL.DynamicAudit.DilationMoment
open HBL.DynamicAudit.SourceVariationUnweighted
open HBL.DynamicAudit.ExactSelectedChirp

/-- The exact terminal phase supplies a mixed bound from actual
relative scale differences. No quadratic perturbation budget is
assumed: the phase error is of size epsilon squared times delta. -/
theorem actual_chirp_relative_scale_bound (ell₀ ell₁ : ℝ → ℝ) (s t ε δ : ℝ)
    (h₀ : ∀ u, 0 < ell₀ u) (h₁ : ∀ u, 0 < ell₁ u) (hst : s ≤ t)
    (hε : 0 ≤ ε) (_hδ : 0 ≤ δ)
    (he₀ : ell₀ s ≤ ε) (he₁ : ell₁ s ≤ ε)
    (he : |ell₁ s-ell₀ s| ≤ ε*δ) :
    |selectedTerminalChirp ell₁ s t-selectedTerminalChirp ell₀ s t| ≤ 2*ε^2*δ := by
  refine (selectedTerminalChirp_difference ell₀ ell₁ s t h₀ h₁ hst).trans ?_
  calc
    _ ≤ (ε+ε)*(ε*δ) :=
      mul_le_mul (add_le_add he₁ he₀) he (abs_nonneg _) (add_nonneg hε hε)
    _ = _ := by ring

theorem actual_chirp_mixed_row_sq (c₀ c₁ : ℂ) (ell₀ ell₁ : ℝ → ℝ)
    (s t a b δ C M ε : ℝ)
    (h₀ : ∀ u, 0 < ell₀ u) (h₁ : ∀ u, 0 < ell₁ u) (hst : s ≤ t)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (he₀ : ell₀ s ≤ ε) (he₁ : ell₁ s ≤ ε)
    (he : |ell₁ s-ell₀ s| ≤ ε*δ)
    (f₀ f₁ : ℝ → ℂ) (hf₀ : Differentiable ℝ f₀) (hf₁ : Continuous f₁)
    (hab : a ≤ b)
    (G : ℝ → ℝ) (nu : Measure ℝ) (hG : MemLp G 2 nu)
    (hbound : ∀ r d, d ∈ Icc a b →
      |Real.exp (-d)*r| * ‖deriv f₀ (Real.exp (-d)*r)‖ ≤ G r)
    (hbase : MemLp (dilate f₀ a) 2 nu)
    (hmoment : MemLp (fun r => |r| * ‖dilate f₀ a r‖) 2 nu)
    (hinput : MemLp (fun r => dilate f₁ b r - dilate f₀ b r) 2 nu)
    (hc₀ : ‖c₀‖ ≤ C) (hc₁ : ‖c₁‖ ≤ C)
    (hcd : ‖c₁-c₀‖ ≤ C*δ) (hd : b-a ≤ δ)
    (hGI : (∫ r, (G r)^2 ∂nu) ≤ M^2)
    (hBI : (∫ r, ‖dilate f₀ a r‖^2 ∂nu) ≤ M^2)
    (hMI : (∫ r, (|r| * ‖dilate f₀ a r‖)^2 ∂nu) ≤ M^2)
    (hII : (∫ r, ‖dilate f₁ b r-dilate f₀ b r‖^2 ∂nu) ≤ δ^2*M^2) :
    (∫ r, ‖changedRow c₀ c₁ (selectedTerminalChirp ell₀ s t) (selectedTerminalChirp ell₁ s t) a b f₀ f₁ r‖^2 ∂nu) ≤
      14*C^2*δ^2*M^2 + 24*C^2*ε^2*δ*M^2 := by
  have hp := actual_chirp_relative_scale_bound ell₀ ell₁ s t ε δ h₀ h₁ hst hε hδ he₀ he₁ he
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
  have hF : ‖c₀‖^2*(2 * |selectedTerminalChirp ell₁ s t-selectedTerminalChirp ell₀ s t|)*(∫ r, (|r| * ‖dilate f₀ a r‖)^2 ∂nu) ≤
      4*(C^2*ε^2*δ*M^2) := by
    calc
      _ ≤ ‖c₀‖^2*(2 * |selectedTerminalChirp ell₁ s t-selectedTerminalChirp ell₀ s t|)*M^2 := mul_le_mul_of_nonneg_left hMI (by positivity)
      _ ≤ C^2*(2*(2*ε^2*δ))*M^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h0 (mul_le_mul_of_nonneg_left hp (by norm_num))
            (by positivity) (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have ht := changedRow_joint_sq c₀ c₁ (selectedTerminalChirp ell₀ s t) (selectedTerminalChirp ell₁ s t) a b f₀ f₁ hf₀ hf₁ hab G nu hG hbound hbase hmoment hinput
  nlinarith only [ht,hA,hB,hE,hF]

#print axioms actual_chirp_relative_scale_bound
#print axioms actual_chirp_mixed_row_sq
end HBL.DynamicAudit.ActualChirpScale
