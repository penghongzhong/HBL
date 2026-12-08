import HBL.TypeIIDynamicSelection.FullPhaseHessianUniform
import HBL.TypeIIDynamicSelection.MovingPhaseCorePotential

/-! An integrable full-complex Hessian remainder in the weighted supremum estimate
for the appendix phase core on a growing matching ball. -/
noncomputable section
namespace HBL.TypeIIDynamicSelection.MovingPhaseHessianGain
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open MovingPhaseCorePotential FullPhaseHessian

/-- The relative-to-bubble phase envelope costs at most two powers of the radius. -/
theorem relative_core {R x : ℝ} (hR : 1 ≤ R) (hx : 0 < x) :
    |core R x| ≤ (10 * R^2) * bubble x := by
  have hR0 : 0 < R := by linarith
  have hs : 0 < Real.sqrt (1+x^2) := Real.sqrt_pos.2 (by positivity)
  by_cases h : 2*R ≤ x
  · have hz : core R x = 0 := by
      simp [core,abs_of_pos hx,cutoff_one_of_two_le _ ((le_div_iff₀ hR0).2 h)]
    rw [hz, abs_zero]
    unfold bubble
    positivity
  unfold bubble
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hs).mpr
  have hx2 := pow_le_pow_left₀ hx.le (le_of_not_ge h) 2
  have hR2 : 1 ≤ R^2 := by nlinarith [sq_nonneg (R-1)]
  have hw := mul_le_mul_of_nonneg_right (core_growth R x hx) hs.le
  nlinarith only [hw, Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity), hx2, hR2]

/-- The universal constant works for every test in the weighted input unit ball,
every positive output radius, and every b and R in the given moving window. -/
theorem uniform_moving_phase_remainder :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s R b : ℝ), 100 ≤ s → 1 ≤ R → R^8 ≤ s → |b| ≤ 1/s →
      ∀ (h : ℝ → ℂ), Continuous h → HasCompactSupport h →
        ∀ H : ℝ, 0 ≤ H → (∀ x : ℝ, 0 < x → ‖h x‖ ≤ H * bubble x) →
          ∀ r : ℝ, 0 < r →
        ‖actualHartreeComplexLinearization (field R b) h r -
          actualHartreeComplexLinearization (fun x => (bubble x : ℂ)) h r -
          (b : ℂ) * firstVariation (core R) h r‖ ≤
          (C/(s * Real.sqrt s)) * H * bubble r^5 := by
  obtain ⟨K,hK,hest⟩ := FullPhaseHessianUniform.uniform_quadratic_envelope
  refine ⟨100*K,by positivity,fun s R b hs hR hwin hb h hh sh H hH htest r hr => ?_⟩
  have hs0 : 0 < s := by linarith
  have hR0 : 0 < R := by linarith
  have hsq := Real.sq_sqrt hs0.le
  have hroot := Real.sqrt_pos.2 hs0
  have h4 : R^4 ≤ Real.sqrt s := by
    by_contra! h
    have hh := mul_self_lt_mul_self hroot.le h
    nlinarith only [hh,hwin,hsq]
  have h2 : R^2 ≤ Real.sqrt s := by
    have h1 : 1 ≤ R^2 := by nlinarith [sq_nonneg (R-1)]
    have hle : R^2 ≤ R^4 := by nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr h1)]
    exact hle.trans h4
  have h10 : 10 * Real.sqrt s ≤ s := by
    have hx : 10 ≤ Real.sqrt s := by nlinarith only [hsq,hroot,hs]
    nlinarith only [mul_le_mul_of_nonneg_right hx hroot.le,hsq]
  let M := 10*R^2
  have hM : 0 < M := by dsimp [M]; positivity
  have hbM : |b| * M ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hb hM.le).trans ?_
    rw [one_div,inv_mul_eq_div]
    apply (div_le_one hs0).2
    dsimp [M]
    linarith
  have he := hest (core R) h (core_continuous R) (core_compact hR0) hh sh M H hM hH
    (fun _ hx => relative_core hR hx) htest b hbM r hr
  have hb2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at hb2
  have hg : b^2 * M^2 ≤ 100/(s * Real.sqrt s) := by
    dsimp [M]
    calc
      _ = 100*(b^2 * R^4) := by ring
      _ ≤ 100*((1/s)^2 * Real.sqrt s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hb2 h4 (by positivity) (by positivity)) (by norm_num)
      _ = _ := by field_simp; nlinarith only [hsq]
  refine he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hH)
    (by unfold bubble; positivity))
  calc
    _ = K*(b^2*M^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg hK
    _ = _ := by ring

#print axioms relative_core
#print axioms uniform_moving_phase_remainder
end HBL.TypeIIDynamicSelection.MovingPhaseHessianGain
