import HBL.SelectedClockRowDifference

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.SourceVariation
open HBL.DynamicAudit.RowDifference HBL.DynamicAudit.ChirpMoment HBL.DynamicAudit.DilationMoment

/-- The actual change of both the moving Fourier row and its input. -/
def changedRow (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f₀ f₁ : ℝ → ℂ) (r : ℝ) : ℂ :=
  rowWeight r • (row c₁ p₁ b f₁ r - row c₀ p₀ a f₀ r)

private theorem weight_bounds (r : ℝ) : 0 ≤ rowWeight r ∧ rowWeight r ≤ 1 := by
  have hs : 0 < Real.sqrt (1+r^2) := Real.sqrt_pos.2 (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ 1+r^2 by positivity)
  have h1 : 1 ≤ Real.sqrt (1+r^2) := by
    nlinarith [Real.sqrt_nonneg (1+r^2),sq_nonneg r]
  unfold rowWeight
  exact ⟨inv_nonneg.mpr hs.le, (inv_le_one₀ hs).2 h1⟩

/-- Separate actual input variation from the already certified row variation,
without invoking operator norm continuity on the full spectral space. -/
theorem changedRow_bound (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f₀ f₁ : ℝ → ℂ) (r : ℝ) :
    ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖ ≤
      ‖c₁‖ * ‖dilate f₁ b r - dilate f₀ b r‖ +
        ‖rowDiff c₀ c₁ p₀ p₁ a b f₀ r‖ := by
  let X : ℂ := rowWeight r • (c₁ * phase p₁ r * (dilate f₁ b r - dilate f₀ b r))
  have he : changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r =
      X + rowDiff c₀ c₁ p₀ p₁ a b f₀ r := by
    unfold changedRow X rowDiff row
    simp only [Complex.real_smul]
    ring
  have hx : ‖X‖ ≤ ‖c₁‖ * ‖dilate f₁ b r - dilate f₀ b r‖ := by
    change ‖rowWeight r • (c₁ * phase p₁ r * (dilate f₁ b r - dilate f₀ b r))‖ ≤ _
    have hp : ‖phase p₁ r‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    rw [norm_smul, Real.norm_of_nonneg (weight_bounds r).1, norm_mul, norm_mul, hp, mul_one]
    exact mul_le_of_le_one_left (by positivity) (weight_bounds r).2
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hx le_rfl)

/-- The joint squared weighted estimate, for actual spectral input differences.
Its inputs are genuine MemLp conditions and not the desired residual gain. -/
theorem changedRow_sq (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f₀ f₁ : ℝ → ℂ) (nu : Measure ℝ)
    (hmeas : AEStronglyMeasurable (changedRow c₀ c₁ p₀ p₁ a b f₀ f₁) nu)
    (hinput : MemLp (fun r => dilate f₁ b r - dilate f₀ b r) 2 nu)
    (hrow : MemLp (rowDiff c₀ c₁ p₀ p₁ a b f₀) 2 nu) :
    (∫ r, ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖^2 ∂nu) ≤
      2*(‖c₁‖^2 * (∫ r, ‖dilate f₁ b r - dilate f₀ b r‖^2 ∂nu) +
        (∫ r, ‖rowDiff c₀ c₁ p₀ p₁ a b f₀ r‖^2 ∂nu)) := by
  let A : ℝ → ℝ := fun r => ‖c₁‖ * ‖dilate f₁ b r - dilate f₀ b r‖
  let B : ℝ → ℝ := fun r => ‖rowDiff c₀ c₁ p₀ p₁ a b f₀ r‖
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

#print axioms changedRow_bound
#print axioms changedRow_sq
end HBL.DynamicAudit.SourceVariation
