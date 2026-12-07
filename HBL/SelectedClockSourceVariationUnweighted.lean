import HBL.SelectedClockRowUnweighted

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.SourceVariationUnweighted
open HBL.DynamicAudit.RowDifference HBL.DynamicAudit.ChirpMoment HBL.DynamicAudit.DilationMoment
open HBL.DynamicAudit.RowUnweighted

/-- The actual change of both the moving Fourier row and its input. -/
def changedRow (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f₀ f₁ : ℝ → ℂ) (r : ℝ) : ℂ :=
  row c₁ p₁ b f₁ r - row c₀ p₀ a f₀ r

/-- Separate actual input variation from the already certified row variation,
without invoking operator norm continuity on the full spectral space. -/
theorem changedRow_bound (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f₀ f₁ : ℝ → ℂ) (r : ℝ) :
    ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖ ≤
      ‖c₁‖ * ‖dilate f₁ b r - dilate f₀ b r‖ +
        ‖fullDiff c₀ c₁ p₀ p₁ a b f₀ r‖ := by
  let X : ℂ := c₁ * phase p₁ r * (dilate f₁ b r - dilate f₀ b r)
  have he : changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r =
      X + fullDiff c₀ c₁ p₀ p₁ a b f₀ r := by
    unfold changedRow X fullDiff row
    ring
  have hx : ‖X‖ ≤ ‖c₁‖ * ‖dilate f₁ b r - dilate f₀ b r‖ := by
    change ‖c₁ * phase p₁ r * (dilate f₁ b r - dilate f₀ b r)‖ ≤ _
    have hp : ‖phase p₁ r‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    rw [norm_mul, norm_mul, hp, mul_one]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hx le_rfl)

/-- The joint squared unweighted estimate, for actual spectral input differences.
Its inputs are genuine MemLp conditions and not the desired residual gain. -/
theorem changedRow_sq (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f₀ f₁ : ℝ → ℂ) (nu : Measure ℝ)
    (hmeas : AEStronglyMeasurable (changedRow c₀ c₁ p₀ p₁ a b f₀ f₁) nu)
    (hinput : MemLp (fun r => dilate f₁ b r - dilate f₀ b r) 2 nu)
    (hrow : MemLp (fullDiff c₀ c₁ p₀ p₁ a b f₀) 2 nu) :
    (∫ r, ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖^2 ∂nu) ≤
      2*(‖c₁‖^2 * (∫ r, ‖dilate f₁ b r - dilate f₀ b r‖^2 ∂nu) +
        (∫ r, ‖fullDiff c₀ c₁ p₀ p₁ a b f₀ r‖^2 ∂nu)) := by
  let A : ℝ → ℝ := fun r => ‖c₁‖ * ‖dilate f₁ b r - dilate f₀ b r‖
  let B : ℝ → ℝ := fun r => ‖fullDiff c₀ c₁ p₀ p₁ a b f₀ r‖
  have hA : MemLp A 2 nu := hinput.norm.const_mul _
  have hB : MemLp B 2 nu := hrow.norm
  have hp (r : ℝ) : ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖ ≤ A r+B r :=
    changedRow_bound c₀ c₁ p₀ p₁ a b f₀ f₁ r
  have hM : MemLp (changedRow c₀ c₁ p₀ p₁ a b f₀ f₁) 2 nu :=
    (hA.add hB).mono' hmeas (Filter.Eventually.of_forall hp)
  have hi := (memLp_two_iff_integrable_sq_norm hmeas).1 hM
  have hiA := hA.integrable_sq
  have hiB := hB.integrable_sq
  have hbound :
      (∫ r, ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖^2 ∂nu) ≤
        2*((∫ r, (A r)^2 ∂nu)+(∫ r, (B r)^2 ∂nu)) := by
    have heAB : (∫ r, (A r)^2 + (B r)^2 ∂nu) =
        (∫ r, (A r)^2 ∂nu) + (∫ r, (B r)^2 ∂nu) := integral_add hiA hiB
    rw [← heAB, ← integral_const_mul]
    apply integral_mono_ae hi ((hiA.add hiB).const_mul 2)
    filter_upwards with r
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hp r) 2
    change ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖^2 ≤ 2*((A r)^2+(B r)^2)
    exact hsq.trans (by nlinarith only [sq_nonneg (A r-B r)])
  have hIA : (∫ r, (A r)^2 ∂nu) =
      ‖c₁‖^2 * (∫ r, ‖dilate f₁ b r-dilate f₀ b r‖^2 ∂nu) := by
    simp only [A, mul_pow, integral_const_mul]
  rw [hIA] at hbound
  exact hbound

/-- Joint source and parameter estimate directly from the original moments. -/
theorem changedRow_joint_sq (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f₀ f₁ : ℝ → ℂ) (hf₀ : Differentiable ℝ f₀)
    (hf₁ : Continuous f₁) (hab : a ≤ b)
    (G : ℝ → ℝ) (nu : Measure ℝ) (hG : MemLp G 2 nu)
    (hbound : ∀ r d, d ∈ Icc a b →
      |Real.exp (-d)*r| * ‖deriv f₀ (Real.exp (-d)*r)‖ ≤ G r)
    (hbase : MemLp (dilate f₀ a) 2 nu)
    (hmoment : MemLp (fun r => |r| * ‖dilate f₀ a r‖) 2 nu)
    (hinput : MemLp (fun r => dilate f₁ b r - dilate f₀ b r) 2 nu) :
    (∫ r, ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖^2 ∂nu) ≤
      2*(‖c₁‖^2 * (∫ r, ‖dilate f₁ b r - dilate f₀ b r‖^2 ∂nu) +
        3*(‖c₁‖^2*(b-a)^2*(∫ r, (G r)^2 ∂nu) +
          ‖c₁-c₀‖^2*(∫ r, ‖dilate f₀ a r‖^2 ∂nu) +
          ‖c₀‖^2*(2*|p₁-p₀|)*(∫ r, (|r| * ‖dilate f₀ a r‖)^2 ∂nu))) := by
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
    HBL.DynamicAudit.ChirpUnweighted.chirp_unweighted_memLp p₁ p₀ (dilate f₀ a) nu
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
    (add_le_add le_rfl (full_difference_sq c₀ c₁ p₀ p₁ a b f₀ hf₀ hab G nu hG hbound hbase hmoment))
    (by norm_num)

#print axioms changedRow_joint_sq
#print axioms changedRow_bound
#print axioms changedRow_sq
end HBL.DynamicAudit.SourceVariationUnweighted
