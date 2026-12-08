import HBL.TypeIIDynamicSelection.MovingCoreHessianLocalization
import HBL.TypeIIDynamicSelection.FullPhaseHessianUniform

/-! The first phase variation of the growing Hartree core on the fixed physical
ball. Constants are uniform over all complex inputs supported in the ball
and over all permitted cutoff/time choices. -/
noncomputable section
open Set MeasureTheory
namespace HBL.TypeIIDynamicSelection.MovingCoreLocalFirstVariation
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open PhaseFirstCorrectorODE MovingPhaseCorePotential FullPhaseHessian

private theorem core_on {L x : ℝ} (hL : 0 < L) (hx : 0 < x) (hxL : x ≤ L) :
    core L x = firstPhaseCorrector x := by
  simp [core, abs_of_pos hx, cutoff_zero_of_le_one _ ((div_le_one hL).2 hxL)]

/-- The first phase operator of the localized test is intrinsic to B₁:
even its nonlocal row agrees with the uncut appendix formula. -/
theorem fixed_firstVariation_eq (h : ℝ → ℂ) {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hrL : r ≤ L) (hoff : ∀ x, L < x → h x = 0) :
    firstVariation (core L) h r = firstVariation firstPhaseCorrector h r := by
  have e :
      radialHartreePotential (fun x => 4*bubble x ^ 2 * core L x * (h x).im) r =
      radialHartreePotential (fun x => 4*bubble x ^ 2 * firstPhaseCorrector x * (h x).im) r := by
    unfold radialHartreePotential
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    by_cases hl : x ≤ L
    · rw [core_on hL hx hl]
    · simp [hoff x (lt_of_not_ge hl)]
  unfold firstVariation
  rw [e, core_on hL hr hrL]

private theorem local_core_envelope {L : ℝ} (hL : 0 < L) (x : ℝ) (hx : 0 < x) :
    |core L x| ≤ (2*(1+4*L^2)) * bubble x := by
  by_cases h : 2*L ≤ x
  · rw [show core L x = 0 by simp [core, abs_of_pos hx,
      cutoff_one_of_two_le _ ((le_div_iff₀ hL).2 h)], abs_zero]
    exact mul_nonneg (by positivity) (bubble_nonneg x)
  · have hl := pow_le_pow_left₀ hx.le (le_of_not_ge h) 2
    have hs : 0 < Real.sqrt (1+x^2) := Real.sqrt_pos.2 (by positivity)
    have e := Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)
    apply (core_growth L x hx).trans
    unfold bubble
    rw [← div_eq_mul_inv, le_div_iff₀ hs]
    nlinarith only [hl, e]

/-- For each fixed L, all normalized continuous compactly supported complex
tests have an integrable full-complex pointwise Hessian remainder on 0<r≤L.
The rate window allows all L≤R≤√s and |b|≤1/s. -/
theorem local_full_hessian_integrable_order {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s R b : ℝ),
      2*(1+4*L^2) ≤ s → L ≤ R → R^2 ≤ s → |b| ≤ 1/s →
      ∀ (h : ℝ → ℂ) (H : ℝ), Continuous h → HasCompactSupport h → 0 ≤ H →
      (∀ x, 0 < x → ‖h x‖ ≤ H) → (∀ x, L < x → h x = 0) →
      ∀ (r : ℝ), 0 < r → r ≤ L →
      ‖actualHartreeComplexLinearization (field R b) h r -
        actualHartreeComplexLinearization (fun x => (bubble x : ℂ)) h r -
        (b : ℂ) * firstVariation firstPhaseCorrector h r‖ ≤ C*H/(s*Real.sqrt s) := by
  obtain ⟨K, hK, fixed⟩ := FullPhaseHessianUniform.uniform_quadratic_envelope
  let M : ℝ := 2*(1+4*L^2)
  let A : ℝ := Real.sqrt (1+L^2)
  have hL0 : 0 < L := by linarith
  have hM : 0 < M := by dsimp [M]; positivity
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith [sq_nonneg L]
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨1468800 + K*M^2*A, by positivity, ?_⟩
  intro s R b hsM hLR hwin hb h H hh sh hH htest hoff r hr hrL
  have hs1 := hM1.trans hsM
  have hs : 0 < s := lt_of_lt_of_le hM hsM
  have hbM : |b| * M ≤ 1 := (mul_le_mul_of_nonneg_left hsM (abs_nonneg b)).trans
    ((le_div_iff₀ hs).1 hb)
  have htestW (x : ℝ) (hx : 0 < x) : ‖h x‖ ≤ (H*A)*bubble x := by
    by_cases hl : x ≤ L
    · apply (htest x hx).trans
      unfold bubble
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (add_le_add (le_refl (1:ℝ)) (pow_le_pow_left₀ hx.le hl 2))) hH
    · rw [hoff x (lt_of_not_ge hl), norm_zero]
      exact mul_nonneg (mul_nonneg hH hA) (bubble_nonneg _)
  have hfixed := fixed (core L) h (core_continuous L) (core_compact hL0) hh sh
    M (H*A) hM (mul_nonneg hH hA) (local_core_envelope hL0) htestW b hbM r hr
  rw [fixed_firstVariation_eq h hL0 hr hrL hoff] at hfixed
  change ‖actualHartreeComplexLinearization (field L b) h r - _ - _‖ ≤ _ at hfixed
  have hw := pow_le_pow_left₀ (bubble_nonneg r) (bubble_le_one r) 5
  rw [one_pow] at hw
  have hw' := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ K*b^2*M^2*(H*A))
  rw [mul_one] at hw'
  have hfix' := hfixed.trans hw'
  have hm := MovingCoreHessianLocalization.full_hessian_localization_gain h hs hL hLR hwin hb hr hrL hoff
  have hsum := norm_add_le
    (actualHartreeComplexLinearization (field R b) h r -
      actualHartreeComplexLinearization (field L b) h r)
    (actualHartreeComplexLinearization (field L b) h r -
      actualHartreeComplexLinearization (fun x => (bubble x : ℂ)) h r -
      (b : ℂ)*firstVariation firstPhaseCorrector h r)
  have e (x y z w : ℂ) : x-y+(y-z-w) = x-z-w := by ring
  rw [e] at hsum
  have hsqrt := Real.sqrt_pos.2 hs
  have hsqrt' : Real.sqrt s ≤ s := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hs.le, by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]⟩
  have hb2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at hb2
  have hrec : b^2 ≤ 1/(s*Real.sqrt s) := hb2.trans (by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (mul_pos hs hsqrt)
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hsqrt' hs.le))
  have hg := mul_le_mul_of_nonneg_left hrec (by positivity : 0 ≤ K*M^2*(H*A))
  have hfix'' : K*b^2*M^2*(H*A) ≤ K*M^2*A*H/(s*Real.sqrt s) := by
    calc
      _ = (K*M^2*(H*A))*b^2 := by ring
      _ ≤ _ := hg
      _ = _ := by ring
  have hmove := hm.trans (mul_le_mul_of_nonneg_left (htest r hr) (by positivity))
  exact (hsum.trans (add_le_add hmove (hfix'.trans hfix''))).trans_eq (by ring)

#print axioms fixed_firstVariation_eq
#print axioms local_full_hessian_integrable_order
end HBL.TypeIIDynamicSelection.MovingCoreLocalFirstVariation
