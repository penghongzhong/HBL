import HBL.SelectedClockRowUnweighted

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.RowLipschitz
open HBL.DynamicAudit.ChirpMoment HBL.DynamicAudit.DilationMoment
open HBL.DynamicAudit.RowDifference HBL.DynamicAudit.RowUnweighted

private theorem exp_chord (u v : ℝ) :
    ‖Complex.exp (Complex.I*(u:ℂ))-Complex.exp (Complex.I*(v:ℂ))‖ ≤ |u-v| := by
  have he : Complex.exp (Complex.I*(u:ℂ))-Complex.exp (Complex.I*(v:ℂ)) =
      Complex.exp (Complex.I*(v:ℂ)) *
      (Complex.exp (Complex.I*((u-v:ℝ):ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u-v))

/-- A full Lipschitz chirp estimate with the second frequency moment,
rather than the single-moment one-half Hölder estimate. -/
theorem chirp_lipschitz_pointwise (a b r : ℝ) (f : ℝ → ℂ) :
    ‖chirpDiff a b f r‖ ≤ |a-b| * (r^2 * ‖f r‖) := by
  have hc : ‖phase a r-phase b r‖ ≤ |a-b| *r^2 := by
    unfold phase
    refine (exp_chord _ _).trans_eq ?_
    rw [show a*r^2-b*r^2 = (a-b)*r^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg r)]
  rw [chirpDiff,norm_mul]
  calc
    _ ≤ (|a-b| *r^2)*‖f r‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = _ := by ring

private theorem chirp_measurable (a b : ℝ) {f : ℝ → ℂ}
    {ν : Measure ℝ} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (chirpDiff a b f) ν := by
  have hc (c : ℝ) : Continuous (phase c) := by
    unfold phase
    fun_prop
  exact ((hc a).sub (hc b)).aestronglyMeasurable.mul hf

theorem chirp_lipschitz_memLp (a b : ℝ) (f : ℝ → ℂ) (ν : Measure ℝ)
    (hf : AEStronglyMeasurable f ν)
    (hg : MemLp (fun r => r^2 * ‖f r‖) 2 ν) :
    MemLp (chirpDiff a b f) 2 ν := by
  refine (hg.const_mul (|a-b|)).mono' (chirp_measurable a b hf) ?_
  exact Filter.Eventually.of_forall (fun r => chirp_lipschitz_pointwise a b r f)

theorem chirp_lipschitz_sq (a b : ℝ) (f : ℝ → ℂ) (ν : Measure ℝ)
    (hf : AEStronglyMeasurable f ν)
    (hg : MemLp (fun r => r^2 * ‖f r‖) 2 ν) :
    (∫ r, ‖chirpDiff a b f r‖^2 ∂ν) ≤
      |a-b|^2 * ∫ r, (r^2 * ‖f r‖)^2 ∂ν := by
  have hm := chirp_lipschitz_memLp a b f ν hf hg
  have hi := (memLp_two_iff_integrable_sq_norm (chirp_measurable a b hf)).1 hm
  have hu := hg.integrable_sq.const_mul (|a-b|^2)
  calc
    _ ≤ ∫ r, |a-b|^2*(r^2 * ‖f r‖)^2 ∂ν := by
      apply integral_mono_ae hi hu
      filter_upwards with r
      calc
        ‖chirpDiff a b f r‖^2 ≤ (|a-b| *(r^2*‖f r‖))^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (chirp_lipschitz_pointwise a b r f) 2
        _ = _ := by rw [mul_pow]
    _ = _ := integral_const_mul _ _

theorem full_difference_lipschitz_sq (c₀ c₁ : ℂ) (p₀ p₁ a b : ℝ)
    (f : ℝ → ℂ) (hf : Differentiable ℝ f) (hab : a ≤ b)
    (G : ℝ → ℝ) (nu : Measure ℝ) (hG : MemLp G 2 nu)
    (hbound : ∀ r d, d ∈ Icc a b →
      |Real.exp (-d)*r| * ‖deriv f (Real.exp (-d)*r)‖ ≤ G r)
    (hbase : MemLp (dilate f a) 2 nu)
    (hmoment : MemLp (fun r => r^2 * ‖dilate f a r‖) 2 nu) :
    (∫ r, ‖fullDiff c₀ c₁ p₀ p₁ a b f r‖^2 ∂nu) ≤
      3*(‖c₁‖^2*(b-a)^2*(∫ r, (G r)^2 ∂nu) +
        ‖c₁-c₀‖^2*(∫ r, ‖dilate f a r‖^2 ∂nu) +
        ‖c₀‖^2* |p₁-p₀|^2*(∫ r, (r^2 * ‖dilate f a r‖)^2 ∂nu)) := by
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
    chirp_lipschitz_memLp p₁ p₀ (dilate f a) nu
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
    (chirp_lipschitz_sq p₁ p₀ (dilate f a) nu
      (hc a).aestronglyMeasurable hmoment) (sq_nonneg ‖c₀‖)
  dsimp [D,C] at h1 h2 ⊢
  have h1' : ‖c₁‖^2*(∫ r, ‖dilate f b r-dilate f a r‖^2 ∂nu) ≤
      ‖c₁‖^2*(b-a)^2*(∫ r, (G r)^2 ∂nu) := by
    simpa only [mul_assoc] using h1
  have h2' : ‖c₀‖^2*(∫ r, ‖chirpDiff p₁ p₀ (dilate f a) r‖^2 ∂nu) ≤
      ‖c₀‖^2* |p₁-p₀|^2*(∫ r, (r^2 * ‖dilate f a r‖)^2 ∂nu) := by
    simpa only [mul_assoc] using h2
  exact add_le_add (add_le_add h1' le_rfl) h2'

#print axioms chirp_lipschitz_pointwise
#print axioms chirp_lipschitz_memLp
#print axioms chirp_lipschitz_sq
#print axioms full_difference_lipschitz_sq
end HBL.DynamicAudit.RowLipschitz
