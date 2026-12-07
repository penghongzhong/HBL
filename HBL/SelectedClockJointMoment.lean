import HBL.SelectedClockSourceVariation

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.JointMoment
open HBL.DynamicAudit.RowDifference HBL.DynamicAudit.ChirpMoment
open HBL.DynamicAudit.DilationMoment HBL.DynamicAudit.SourceVariation

private theorem continuous_dilate (f : ℝ → ℂ) (hf : Continuous f) (d : ℝ) :
    Continuous (dilate f d) :=
  hf.comp (continuous_const.mul continuous_id)

private theorem continuous_row (f : ℝ → ℂ) (hf : Continuous f)
    (c : ℂ) (p d : ℝ) : Continuous (row c p d f) := by
  unfold row phase
  have hp : Continuous (fun r : ℝ => Complex.exp (Complex.I * ((p*r^2 : ℝ) : ℂ))) := by
    fun_prop
  exact (continuous_const.mul hp).mul (continuous_dilate f hf d)

private theorem continuous_weight : Continuous rowWeight :=
  (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).inv₀
    (fun r => (Real.sqrt_pos.2 (by positivity : 0 < 1+r^2)).ne')

/-- Assemble the previously certified dilation and chirp moments into
the actual row's integrability, without assuming the row difference
itself lies in the source space. -/
theorem row_difference_memLp_from_moments
    (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ) (f : ℝ → ℂ)
    (hf : Differentiable ℝ f) (hab : a ≤ b)
    (G : ℝ → ℝ) (nu : Measure ℝ) (hG : MemLp G 2 nu)
    (hbound : ∀ r d, d ∈ Icc a b →
      |Real.exp (-d)*r| * ‖deriv f (Real.exp (-d)*r)‖ ≤ G r)
    (hbase : MemLp (dilate f a) 2 nu)
    (hmoment : MemLp (fun r => |r| * ‖dilate f a r‖) 2 nu) :
    MemLp (rowDiff c₀ c₁ p₀ p₁ a b f) 2 nu := by
  let D : ℝ → ℂ := fun r => dilate f b r-dilate f a r
  let C := weightedDiff p₁ p₀ (dilate f a)
  have hc (d : ℝ) : Continuous (dilate f d) := continuous_dilate f hf.continuous d
  have hmD : AEStronglyMeasurable D nu := ((hc b).sub (hc a)).aestronglyMeasurable
  have hD : MemLp D 2 nu := by
    refine (hG.const_mul (b-a)).mono' hmD ?_
    exact Filter.Eventually.of_forall (fun r =>
      dilate_difference_pointwise f hf a b r (G r) hab (hbound r))
  have hC : MemLp C 2 nu :=
    weighted_chirp_difference_memLp p₁ p₀ (dilate f a) nu
      (hc a).aestronglyMeasurable hmoment
  have hmeas : AEStronglyMeasurable (rowDiff c₀ c₁ p₀ p₁ a b f) nu :=
    (continuous_weight.smul
      ((continuous_row f hf.continuous c₁ p₁ b).sub
        (continuous_row f hf.continuous c₀ p₀ a))).aestronglyMeasurable
  let A : ℝ → ℝ := fun r => ‖c₁‖*‖D r‖
  let B : ℝ → ℝ := fun r => ‖c₁-c₀‖*‖dilate f a r‖
  let E : ℝ → ℝ := fun r => ‖c₀‖*‖C r‖
  have hA : MemLp A 2 nu := hD.norm.const_mul _
  have hB : MemLp B 2 nu := hbase.norm.const_mul _
  have hE : MemLp E 2 nu := hC.norm.const_mul _
  exact ((hA.add hB).add hE).mono' hmeas
    (Filter.Eventually.of_forall (fun r =>
      row_difference_pointwise c₀ c₁ p₀ p₁ a b f r))

/-- Full sourcewise joint estimate for the actual Fourier rows. The
input difference is at the actual final dilation. No independent
measurability or integrability assumption on either row difference
is made. The genuine selected orbit must still supply the moments. -/
theorem changedRow_sq_from_moments
    (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ) (f₀ f₁ : ℝ → ℂ)
    (hf₀ : Differentiable ℝ f₀) (hf₁ : Continuous f₁) (hab : a ≤ b)
    (G : ℝ → ℝ) (nu : Measure ℝ) (hG : MemLp G 2 nu)
    (hbound : ∀ r d, d ∈ Icc a b →
      |Real.exp (-d)*r| * ‖deriv f₀ (Real.exp (-d)*r)‖ ≤ G r)
    (hbase : MemLp (dilate f₀ a) 2 nu)
    (hmoment : MemLp (fun r => |r| * ‖dilate f₀ a r‖) 2 nu)
    (hinput : MemLp (fun r => dilate f₁ b r - dilate f₀ b r) 2 nu) :
    (∫ r, ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖^2 ∂nu) ≤
      2*(‖c₁‖^2 * (∫ r, ‖dilate f₁ b r-dilate f₀ b r‖^2 ∂nu) +
        3*(‖c₁‖^2*(b-a)^2*(∫ r, (G r)^2 ∂nu) +
          ‖c₁-c₀‖^2*(∫ r, ‖dilate f₀ a r‖^2 ∂nu) +
          ‖c₀‖^2*|p₁-p₀| ^ 2*(∫ r, (|r| * ‖dilate f₀ a r‖)^2 ∂nu))) := by
  have hmeas : AEStronglyMeasurable (changedRow c₀ c₁ p₀ p₁ a b f₀ f₁) nu :=
    (continuous_weight.smul
      ((continuous_row f₁ hf₁ c₁ p₁ b).sub
        (continuous_row f₀ hf₀.continuous c₀ p₀ a))).aestronglyMeasurable
  have hrow := row_difference_memLp_from_moments c₀ c₁ p₀ p₁ a b f₀ hf₀ hab
    G nu hG hbound hbase hmoment
  have h1 := changedRow_sq c₀ c₁ p₀ p₁ a b f₀ f₁ nu hmeas hinput hrow
  have h2 := row_difference_sq c₀ c₁ p₀ p₁ a b f₀ hf₀ hab G nu hG hbound hbase hmoment
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by norm_num))

#print axioms row_difference_memLp_from_moments
#print axioms changedRow_sq_from_moments
end HBL.DynamicAudit.JointMoment
