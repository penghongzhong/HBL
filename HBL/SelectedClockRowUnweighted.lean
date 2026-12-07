import HBL.SelectedClockRowDifference
import HBL.SelectedClockChirpUnweighted

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.RowUnweighted
open HBL.DynamicAudit.ChirpMoment HBL.DynamicAudit.DilationMoment
open HBL.DynamicAudit.ChirpUnweighted HBL.DynamicAudit.RowDifference

def fullDiff (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  row c₁ p₁ b f r - row c₀ p₀ a f r

def chirpDiff (a b : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (phase a r-phase b r)*f r

private theorem phase_norm (p r : ℝ) : ‖phase p r‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem full_difference_pointwise (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f : ℝ → ℂ) (r : ℝ) :
    ‖fullDiff c₀ c₁ p₀ p₁ a b f r‖ ≤
      ‖c₁‖*‖dilate f b r-dilate f a r‖ +
      ‖c₁-c₀‖*‖dilate f a r‖ +
      ‖c₀‖*‖chirpDiff p₁ p₀ (dilate f a) r‖ := by
  let X : ℂ := c₁*phase p₁ r*(dilate f b r-dilate f a r)
  let Y : ℂ := (c₁-c₀)*phase p₁ r*dilate f a r
  let Z : ℂ := c₀*chirpDiff p₁ p₀ (dilate f a) r
  have he : fullDiff c₀ c₁ p₀ p₁ a b f r = X+Y+Z := by
    unfold fullDiff row X Y Z chirpDiff
    ring
  have hX : ‖X‖ = ‖c₁‖*‖dilate f b r-dilate f a r‖ := by
    change ‖c₁*phase p₁ r*(dilate f b r-dilate f a r)‖ = _
    rw [norm_mul,norm_mul,phase_norm,mul_one]
  have hY : ‖Y‖ = ‖c₁-c₀‖*‖dilate f a r‖ := by
    change ‖(c₁-c₀)*phase p₁ r*dilate f a r‖ = _
    rw [norm_mul,norm_mul,phase_norm,mul_one]
  have hZ : ‖Z‖ = ‖c₀‖*‖chirpDiff p₁ p₀ (dilate f a) r‖ := norm_mul _ _
  rw [he]
  calc
    ‖X+Y+Z‖ ≤ ‖X+Y‖+‖Z‖ := norm_add_le _ _
    _ ≤ ‖X‖+‖Y‖+‖Z‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by rw [hX,hY,hZ]

/-- Unweighted moving Fourier row with a single frequency moment.
For radial measures this estimate supplies sourcewise continuity,
not a uniform operator norm estimate. -/
theorem full_difference_sq (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f : ℝ → ℂ) (hf : Differentiable ℝ f) (hab : a ≤ b)
    (G : ℝ → ℝ) (nu : Measure ℝ) (hG : MemLp G 2 nu)
    (hbound : ∀ r d, d ∈ Icc a b →
      |Real.exp (-d)*r| * ‖deriv f (Real.exp (-d)*r)‖ ≤ G r)
    (hbase : MemLp (dilate f a) 2 nu)
    (hmoment : MemLp (fun r => |r| * ‖dilate f a r‖) 2 nu) :
    (∫ r, ‖fullDiff c₀ c₁ p₀ p₁ a b f r‖^2 ∂nu) ≤
      3*(‖c₁‖^2*(b-a)^2*(∫ r, (G r)^2 ∂nu) +
        ‖c₁-c₀‖^2*(∫ r, ‖dilate f a r‖^2 ∂nu) +
        ‖c₀‖^2*(2*|p₁-p₀|)*(∫ r, (|r| * ‖dilate f a r‖)^2 ∂nu)) := by
  let D : ℝ → ℂ := fun r => dilate f b r-dilate f a r
  let C := chirpDiff p₁ p₀ (dilate f a)
  have hc (d : ℝ) : Continuous (dilate f d) :=
    hf.continuous.comp (continuous_const.mul continuous_id)
  have hmD : AEStronglyMeasurable D nu := ((hc b).sub (hc a)).aestronglyMeasurable
  have hD : MemLp D 2 nu := by
    refine (hG.const_mul (b-a)).mono' hmD ?_
    exact Filter.Eventually.of_forall (fun r =>
      dilate_difference_pointwise f hf a b r (G r) hab (hbound r))
  have hC : MemLp C 2 nu :=
    chirp_unweighted_memLp p₁ p₀ (dilate f a) nu
      (hc a).aestronglyMeasurable hmoment
  have hrow (c : ℂ) (p d : ℝ) : Continuous (row c p d f) := by
    unfold row phase
    have hp : Continuous (fun r : ℝ => Complex.exp (Complex.I * ((p*r^2 : ℝ) : ℂ))) := by
      fun_prop
    exact (continuous_const.mul hp).mul (hc d)
  have hmeas : AEStronglyMeasurable (fullDiff c₀ c₁ p₀ p₁ a b f) nu :=
    ((hrow c₁ p₁ b).sub (hrow c₀ p₀ a)).aestronglyMeasurable
  let A : ℝ → ℝ := fun r => ‖c₁‖*‖D r‖
  let B : ℝ → ℝ := fun r => ‖c₁-c₀‖*‖dilate f a r‖
  let E : ℝ → ℝ := fun r => ‖c₀‖*‖C r‖
  have hA : MemLp A 2 nu := hD.norm.const_mul _
  have hB : MemLp B 2 nu := hbase.norm.const_mul _
  have hE : MemLp E 2 nu := hC.norm.const_mul _
  have hpoint (r : ℝ) : ‖fullDiff c₀ c₁ p₀ p₁ a b f r‖ ≤ A r+B r+E r :=
    full_difference_pointwise c₀ c₁ p₀ p₁ a b f r
  have hM : MemLp (fullDiff c₀ c₁ p₀ p₁ a b f) 2 nu :=
    ((hA.add hB).add hE).mono' hmeas (Filter.Eventually.of_forall hpoint)
  have hi := (memLp_two_iff_integrable_sq_norm hmeas).1 hM
  have hiA := hA.integrable_sq
  have hiB := hB.integrable_sq
  have hiE := hE.integrable_sq
  have hboundInt :
      (∫ r, ‖fullDiff c₀ c₁ p₀ p₁ a b f r‖^2 ∂nu) ≤
        3*((∫ r, (A r)^2 ∂nu)+(∫ r, (B r)^2 ∂nu)+(∫ r, (E r)^2 ∂nu)) := by
    have hiAB : Integrable (fun r => (A r)^2 + (B r)^2) nu := hiA.add hiB
    have heAB : (∫ r, (A r)^2 + (B r)^2 ∂nu) =
        (∫ r, (A r)^2 ∂nu) + (∫ r, (B r)^2 ∂nu) := integral_add hiA hiB
    have heABE : (∫ r, (A r)^2 + (B r)^2 + (E r)^2 ∂nu) =
        (∫ r, (A r)^2 + (B r)^2 ∂nu) + (∫ r, (E r)^2 ∂nu) :=
      integral_add hiAB hiE
    rw [← heAB, ← heABE, ← integral_const_mul]
    apply integral_mono_ae hi (((hiA.add hiB).add hiE).const_mul 3)
    filter_upwards with r
    have hp := pow_le_pow_left₀ (norm_nonneg _) (hpoint r) 2
    change ‖fullDiff c₀ c₁ p₀ p₁ a b f r‖^2 ≤ 3*((A r)^2+(B r)^2+(E r)^2)
    refine hp.trans ?_
    nlinarith only [sq_nonneg (A r-B r),sq_nonneg (A r-E r),sq_nonneg (B r-E r)]
  have hIA : (∫ r, (A r)^2 ∂nu) = ‖c₁‖^2*∫ r, ‖D r‖^2 ∂nu := by
    simp only [A,mul_pow,integral_const_mul]
  have hIB : (∫ r, (B r)^2 ∂nu) = ‖c₁-c₀‖^2*∫ r, ‖dilate f a r‖^2 ∂nu := by
    simp only [B,mul_pow,integral_const_mul]
  have hIE : (∫ r, (E r)^2 ∂nu) = ‖c₀‖^2*∫ r, ‖C r‖^2 ∂nu := by
    simp only [E,mul_pow,integral_const_mul]
  rw [hIA,hIB,hIE] at hboundInt
  refine hboundInt.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h1 := mul_le_mul_of_nonneg_left
    (dilate_difference_sq f hf a b hab G nu hG hbound) (sq_nonneg ‖c₁‖)
  have h2 := mul_le_mul_of_nonneg_left
    (chirp_unweighted_sq p₁ p₀ (dilate f a) nu
      (hc a).aestronglyMeasurable hmoment) (sq_nonneg ‖c₀‖)
  dsimp [D,C] at h1 h2 ⊢
  have h1' : ‖c₁‖^2*(∫ r, ‖dilate f b r-dilate f a r‖^2 ∂nu) ≤
      ‖c₁‖^2*(b-a)^2*(∫ r, (G r)^2 ∂nu) := by
    simpa only [mul_assoc] using h1
  have h2' : ‖c₀‖^2*(∫ r, ‖chirpDiff p₁ p₀ (dilate f a) r‖^2 ∂nu) ≤
      ‖c₀‖^2*(2*|p₁-p₀|)*(∫ r, (|r| * ‖dilate f a r‖)^2 ∂nu) := by
    simpa only [mul_assoc, chirpDiff] using h2
  exact add_le_add (add_le_add h1' le_rfl) h2'

#print axioms full_difference_pointwise
#print axioms full_difference_sq
end HBL.DynamicAudit.RowUnweighted
