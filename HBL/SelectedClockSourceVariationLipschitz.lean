import HBL.SelectedClockSourceVariationUnweighted
import HBL.SelectedClockRowLipschitz

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.SourceVariationLipschitz
open HBL.DynamicAudit.RowDifference HBL.DynamicAudit.ChirpMoment HBL.DynamicAudit.DilationMoment
open HBL.DynamicAudit.RowUnweighted HBL.DynamicAudit.RowLipschitz HBL.DynamicAudit.SourceVariationUnweighted

/-- Joint source and parameter Lipschitz estimate with a second spectral moment. -/
theorem changedRow_joint_lipschitz_sq (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f₀ f₁ : ℝ → ℂ) (hf₀ : Differentiable ℝ f₀)
    (hf₁ : Continuous f₁) (hab : a ≤ b)
    (G : ℝ → ℝ) (nu : Measure ℝ) (hG : MemLp G 2 nu)
    (hbound : ∀ r d, d ∈ Icc a b →
      |Real.exp (-d)*r| * ‖deriv f₀ (Real.exp (-d)*r)‖ ≤ G r)
    (hbase : MemLp (dilate f₀ a) 2 nu)
    (hmoment : MemLp (fun r => r^2 * ‖dilate f₀ a r‖) 2 nu)
    (hinput : MemLp (fun r => dilate f₁ b r - dilate f₀ b r) 2 nu) :
    (∫ r, ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖^2 ∂nu) ≤
      2*(‖c₁‖^2 * (∫ r, ‖dilate f₁ b r - dilate f₀ b r‖^2 ∂nu) +
        3*(‖c₁‖^2*(b-a)^2*(∫ r, (G r)^2 ∂nu) +
          ‖c₁-c₀‖^2*(∫ r, ‖dilate f₀ a r‖^2 ∂nu) +
          ‖c₀‖^2*|p₁-p₀|^2*(∫ r, (r^2 * ‖dilate f₀ a r‖)^2 ∂nu))) := by
  have hc (d : ℝ) : Continuous (dilate f₀ d) :=
    hf₀.continuous.comp (continuous_const.mul continuous_id)
  have hd (d : ℝ) : Continuous (dilate f₁ d) :=
    hf₁.comp (continuous_const.mul continuous_id)
  have hrowC (f : ℝ → ℂ) (c : ℂ) (p d : ℝ)
      (hfd : Continuous (dilate f d)) : Continuous (row c p d f) := by
    unfold row phase
    have hp : Continuous (fun r : ℝ => Complex.exp (Complex.I * ((p*r^2 : ℝ) : ℂ))) := by
      fun_prop
    exact (continuous_const.mul hp).mul hfd
  have hmeas : AEStronglyMeasurable (changedRow c₀ c₁ p₀ p₁ a b f₀ f₁) nu :=
    ((hrowC f₁ c₁ p₁ b (hd b)).sub (hrowC f₀ c₀ p₀ a (hc a))).aestronglyMeasurable
  have hmD : AEStronglyMeasurable (fun r => dilate f₀ b r-dilate f₀ a r) nu :=
    ((hc b).sub (hc a)).aestronglyMeasurable
  have hD : MemLp (fun r => dilate f₀ b r-dilate f₀ a r) 2 nu := by
    refine (hG.const_mul (b-a)).mono' hmD ?_
    exact Filter.Eventually.of_forall (fun r =>
      dilate_difference_pointwise f₀ hf₀ a b r (G r) hab (hbound r))
  have hC : MemLp (chirpDiff p₁ p₀ (dilate f₀ a)) 2 nu :=
    chirp_lipschitz_memLp p₁ p₀ (dilate f₀ a) nu
      (hc a).aestronglyMeasurable hmoment
  let A : ℝ → ℝ := fun r => ‖c₁‖*‖dilate f₀ b r-dilate f₀ a r‖
  let B : ℝ → ℝ := fun r => ‖c₁-c₀‖*‖dilate f₀ a r‖
  let E : ℝ → ℝ := fun r => ‖c₀‖*‖chirpDiff p₁ p₀ (dilate f₀ a) r‖
  have hA : MemLp A 2 nu := hD.norm.const_mul _
  have hB : MemLp B 2 nu := hbase.norm.const_mul _
  have hE : MemLp E 2 nu := hC.norm.const_mul _
  have hrowMeas : AEStronglyMeasurable (fullDiff c₀ c₁ p₀ p₁ a b f₀) nu :=
    ((hrowC f₀ c₁ p₁ b (hc b)).sub (hrowC f₀ c₀ p₀ a (hc a))).aestronglyMeasurable
  have hrow : MemLp (fullDiff c₀ c₁ p₀ p₁ a b f₀) 2 nu :=
    ((hA.add hB).add hE).mono' hrowMeas
      (Filter.Eventually.of_forall (full_difference_pointwise c₀ c₁ p₀ p₁ a b f₀))
  refine (changedRow_sq c₀ c₁ p₀ p₁ a b f₀ f₁ nu hmeas hinput hrow).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (full_difference_lipschitz_sq c₀ c₁ p₀ p₁ a b f₀ hf₀ hab G nu hG hbound hbase hmoment))
    (by norm_num)

#print axioms changedRow_joint_lipschitz_sq
end HBL.DynamicAudit.SourceVariationLipschitz
