import HBL.SelectedClockIntegratedGate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.IntegratedGate

/-- Scalar exponential majorant on a backward time half-line. -/
theorem shifted_decay_integral (s d : ℝ) (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => Real.exp (-d*(t-s))) (Ioi s) ∧
      (∫ t in Ioi s, Real.exp (-d*(t-s))) = d⁻¹ := by
  have he : (fun t : ℝ => Real.exp (-d*(t-s))) =
      fun t => Real.exp (d*s) * Real.exp (-d*t) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hi := integrableOn_exp_mul_Ioi (a := -d) (by linarith) s
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (show -d < 0 by linarith),
    show -Real.exp (-d*s)/(-d) = Real.exp (-d*s)*d⁻¹ by ring,
    ← mul_assoc, ← Real.exp_add, show d*s + -d*s = 0 by ring,
    Real.exp_zero, one_mul]

/-- Conditional Bochner terminal estimate with cumulative scale excursions.
The input norm majorant and measurability must be supplied for the same
transported source. This does not construct the physical-space propagator. -/
theorem integrated_clock_terminal_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (G : ℝ → E) (ell b B : ℝ → ℝ) (s gamma theta kappa A eps M : ℝ)
    (hell : ∀ u, 0 < ell u) (hb : Continuous b)
    (hlog : ∀ u, HasDerivAt (fun v => Real.log (ell v)) (-b u) u)
    (hp : 0 ≤ gamma+theta) (hM : 0 ≤ M)
    (hd : 0 < kappa-(gamma+theta)*eps)
    (hG : AEStronglyMeasurable G (volume.restrict (Ioi s)))
    (hgap : ∀ t, s < t → kappa*(t-s) ≤ B t)
    (hbudget : ∀ t, s < t → -(∫ u in s..t, b u) ≤ A+eps*(t-s))
    (hsource : ∀ᵐ t ∂(volume.restrict (Ioi s)),
      ‖G t‖ ≤ M * (Real.exp (-(B t+theta*(∫ u in s..t, b u))) * ell t ^ gamma)) :
    IntegrableOn G (Ioi s) ∧
      ‖∫ t in Ioi s, G t‖ ≤
        M * ell s ^ gamma * Real.exp ((gamma+theta)*A) /
          (kappa-(gamma+theta)*eps) := by
  let d : ℝ := kappa-(gamma+theta)*eps
  let W : ℝ := M * ell s ^ gamma * Real.exp ((gamma+theta)*A)
  have hh := shifted_decay_integral s d hd
  have hi : IntegrableOn (fun t => W * Real.exp (-d*(t-s))) (Ioi s) :=
    hh.1.const_mul W
  have hdom : ∀ᵐ t ∂(volume.restrict (Ioi s)), ‖G t‖ ≤ W * Real.exp (-d*(t-s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hsource] with t ht hs
    have h := weighted_clock_integrated_gate ell b s t gamma theta (B t) kappa A eps
      hell hb hlog hp (hgap t ht) (hbudget t ht)
    calc
      ‖G t‖ ≤ _ := hs
      _ ≤ M * (ell s ^ gamma * Real.exp ((gamma+theta)*A) *
          Real.exp (-(kappa-(gamma+theta)*eps)*(t-s))) :=
        mul_le_mul_of_nonneg_left h hM
      _ = _ := by unfold W d; ring
  refine ⟨hi.mono' hG hdom, ?_⟩
  calc
    ‖∫ t in Ioi s, G t‖ ≤ ∫ t in Ioi s, W * Real.exp (-d*(t-s)) :=
      norm_integral_le_of_norm_le hi hdom
    _ = _ := by rw [integral_const_mul, hh.2]; unfold W d; rw [div_eq_mul_inv]

#print axioms shifted_decay_integral
#print axioms integrated_clock_terminal_bound
end HBL.DynamicAudit.IntegratedGate
