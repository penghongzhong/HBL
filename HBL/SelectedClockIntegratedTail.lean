import HBL.SelectedClockIntegratedTerminal

noncomputable section
open Set MeasureTheory
namespace HBL.DynamicAudit.IntegratedGate

/-- Tail error of a terminal integral, retaining the scale at the initial
time s rather than replacing it with a potentially growing scale at T.
The actual source majorant and measurability on the tail are premises. -/
theorem integrated_clock_tail_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (G : ℝ → E) (ell b B : ℝ → ℝ) (s T gamma theta kappa A eps M : ℝ)
    (hT : s ≤ T)
    (hell : ∀ u, 0 < ell u) (hb : Continuous b)
    (hlog : ∀ u, HasDerivAt (fun v => Real.log (ell v)) (-b u) u)
    (hp : 0 ≤ gamma+theta) (hM : 0 ≤ M)
    (hd : 0 < kappa-(gamma+theta)*eps)
    (hG : AEStronglyMeasurable G (volume.restrict (Ioi T)))
    (hgap : ∀ t, s < t → kappa*(t-s) ≤ B t)
    (hbudget : ∀ t, s < t → -(∫ u in s..t, b u) ≤ A+eps*(t-s))
    (hsource : ∀ᵐ t ∂(volume.restrict (Ioi T)),
      ‖G t‖ ≤ M * (Real.exp (-(B t+theta*(∫ u in s..t, b u))) * ell t ^ gamma)) :
    IntegrableOn G (Ioi T) ∧
      ‖∫ t in Ioi T, G t‖ ≤
        M * ell s ^ gamma * Real.exp ((gamma+theta)*A) *
          Real.exp (-(kappa-(gamma+theta)*eps)*(T-s)) /
          (kappa-(gamma+theta)*eps) := by
  let d : ℝ := kappa-(gamma+theta)*eps
  let W : ℝ := M * ell s ^ gamma * Real.exp ((gamma+theta)*A)
  let C : ℝ := W * Real.exp (-d*(T-s))
  have hh := shifted_decay_integral T d hd
  have hi : IntegrableOn (fun t => C * Real.exp (-d*(t-T))) (Ioi T) :=
    hh.1.const_mul C
  have hdom : ∀ᵐ t ∂(volume.restrict (Ioi T)), ‖G t‖ ≤ C * Real.exp (-d*(t-T)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hsource] with t ht hs
    have hst : s < t := hT.trans_lt ht
    have h := weighted_clock_integrated_gate ell b s t gamma theta (B t) kappa A eps
      hell hb hlog hp (hgap t hst) (hbudget t hst)
    calc
      ‖G t‖ ≤ _ := hs
      _ ≤ M * (ell s ^ gamma * Real.exp ((gamma+theta)*A) *
          Real.exp (-(kappa-(gamma+theta)*eps)*(t-s))) :=
        mul_le_mul_of_nonneg_left h hM
      _ = C * Real.exp (-d*(t-T)) := by
        change M * (ell s ^ gamma * Real.exp ((gamma+theta)*A) *
          Real.exp (-d*(t-s))) = _
        unfold C W
        rw [mul_assoc (M * ell s ^ gamma * Real.exp ((gamma+theta)*A)),
          ← Real.exp_add]
        rw [show -d*(T-s) + -d*(t-T) = -d*(t-s) by ring]
        ring
  refine ⟨hi.mono' hG hdom, ?_⟩
  calc
    ‖∫ t in Ioi T, G t‖ ≤ ∫ t in Ioi T, C * Real.exp (-d*(t-T)) :=
      norm_integral_le_of_norm_le hi hdom
    _ = _ := by rw [integral_const_mul, hh.2]; unfold C W d; rw [div_eq_mul_inv]

#print axioms integrated_clock_tail_bound
end HBL.DynamicAudit.IntegratedGate
