import HBL.TypeIIDynamicSelection.MovingPhaseHessianGain
import HBL.TypeIIDynamicSelection.ActualCutoffUniformTransport

/-! Material time derivative of the actual growing first-phase core,
including the term supported on the moving cutoff annulus. -/

noncomputable section
namespace HBL.TypeIIDynamicSelection.MovingPhaseTimeSource
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open MovingPhaseCorePotential PhaseFirstCorrectorODE

/-- The time derivative at a fixed positive observation radius keeps
the velocity of the moving boundary. -/
theorem moving_phase_core_hasDerivAt (R b : ℝ → ℝ) (s x R' b' : ℝ)
    (hx : 0 < x) (hR : 0 < R s) (hR' : HasDerivAt R R' s) (hb' : HasDerivAt b b' s) :
    HasDerivAt (fun t => b t * core (R t) x)
      (b' * core (R s) x + b s * ((R' / R s) *
        ((x/R s) * deriv cutoff (x/R s) * firstPhaseCorrector x))) s := by
  have harg := (hasDerivAt_const s x).div hR' hR.ne'
  have hχ := ((cutoff_contDiff_infty.differentiable (by simp)) (x/R s)).hasDerivAt.comp s harg
  have hprod := hb'.mul (((hasDerivAt_const s 1).sub hχ).mul_const (firstPhaseCorrector x))
  rw [show (fun t => b t * core (R t) x) =
      (fun t => b t * ((1-cutoff (x/R t)) * firstPhaseCorrector x)) by
    funext t; simp only [core, abs_of_pos hx]]
  apply hprod.congr_deriv
  change b' * ((1 - cutoff (x / R s)) * firstPhaseCorrector x) +
      b s * ((0 - deriv cutoff (x / R s) * ((0 * R s - x * R') / R s^2)) *
        firstPhaseCorrector x) =
      b' * core (R s) x + b s * ((R' / R s) *
        ((x / R s) * deriv cutoff (x / R s) * firstPhaseCorrector x))
  simp only [core, abs_of_pos hx, div_eq_mul_inv, inv_pow]
  ring

/-- Uniform, positive-radius relative estimate of the actual material source.
The same constant works for all times, velocities, amplitudes and radii. -/
theorem moving_phase_core_material_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (R b : ℝ → ℝ) (s x R' b' : ℝ),
      0 < x → 1 ≤ R s → HasDerivAt R R' s → HasDerivAt b b' s →
      |deriv (fun t => b t * core (R t) x) s| ≤
        C * R s ^ 2 * (|b'| + |b s| * |R'| / R s) * bubble x := by
  obtain ⟨K,hK,hKbound⟩ := exists_actual_fixed_cutoff_uniform_deriv_bound
  refine ⟨10 + 80*K, by positivity, ?_⟩
  intro R b s x R' b' hx hR hR' hb'
  have hR0 : 0 < R s := by linarith
  let z := x/R s
  have hz : 0 < z := div_pos hx hR0
  have hW : 0 ≤ bubble x := by unfold bubble; positivity
  have hrel := MovingPhaseHessianGain.relative_core hR hx
  have hann : |z * deriv cutoff z * firstPhaseCorrector x| ≤ 80*K * (R s)^2 * bubble x := by
    by_cases hfar : 2 < z
    · rw [actual_fixed_cutoff_deriv_zero_of_gt_two hfar, mul_zero, zero_mul, abs_zero]
      positivity
    have hin : z ≤ 2 := le_of_not_gt hfar
    have hrad : x ≤ 2 * R s := (div_le_iff₀ hR0).mp hin
    have hdouble : 1 ≤ 2*R s := by linarith
    have hr0 : 0 < 2*R s := by positivity
    have hbare := MovingPhaseHessianGain.relative_core (R := 2*R s) hdouble hx
    have hcut := cutoff_zero_of_le_one (x/(2*R s)) ((div_le_one hr0).mpr hrad)
    simp only [core, abs_of_pos hx, hcut, sub_zero, one_mul] at hbare
    rw [abs_mul,abs_mul,abs_of_pos hz]
    calc
      _ ≤ (2*K) * ((10*(2*R s)^2)*bubble x) :=
        mul_le_mul (mul_le_mul hin (hKbound z) (abs_nonneg _) (by norm_num))
          hbare (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [(moving_phase_core_hasDerivAt R b s x R' b' hx hR0 hR' hb').deriv]
  calc
    _ ≤ |b'| * |core (R s) x| +
          (|b s| * |R'| / R s) * |z * deriv cutoff z * firstPhaseCorrector x| := by
      refine (abs_add_le _ _).trans_eq ?_
      simp only [abs_mul, abs_div, abs_of_pos hR0, z]
      ring
    _ ≤ |b'| * (10*(R s)^2*bubble x) +
          (|b s| * |R'|/R s) * (80*K*(R s)^2*bubble x) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hrel (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hann (by positivity))
    _ ≤ _ := by
      have h1 : 0 ≤ 80*K*(R s)^2* |b'| *bubble x := by positivity
      have h2 : 0 ≤ 10*(R s)^2*(|b s| * |R'|/R s)*bubble x := by positivity
      linarith only [h1,h2]

#print axioms moving_phase_core_hasDerivAt
#print axioms moving_phase_core_material_bound
end HBL.TypeIIDynamicSelection.MovingPhaseTimeSource
