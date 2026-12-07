import HBL.SelectedClockIntegratedTail

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.IntegratedGate

/-- Separate the variation of a residual source from that of its transport. -/
theorem transported_residual_difference_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P Q : E →L[ℝ] E) (f g : E)
    (w v L K M rho : ℝ)
    (hw : 0 ≤ w) (hK : 0 ≤ K) (hrho : 0 ≤ rho)
    (hP : ‖P‖ ≤ w) (hPQ : ‖P-Q‖ ≤ K*rho*w)
    (hfg : ‖f-g‖ ≤ L*rho*v) (hg : ‖g‖ ≤ M*v) :
    ‖P f - Q g‖ ≤ ((L+K*M)*rho)*(w*v) := by
  have he : P f - Q g = P (f-g) + (P-Q) g := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  have h1 : ‖P (f-g)‖ ≤ w*(L*rho*v) :=
    (P.le_opNorm (f-g)).trans
      (mul_le_mul hP hfg (norm_nonneg _) hw)
  have h2 : ‖(P-Q) g‖ ≤ (K*rho*w)*(M*v) :=
    ((P-Q).le_opNorm g).trans
      (mul_le_mul hPQ hg (norm_nonneg _) (by positivity))
  rw [he]
  calc
    ‖P (f-g) + (P-Q) g‖ ≤ ‖P (f-g)‖ + ‖(P-Q) g‖ := norm_add_le _ _
    _ ≤ w*(L*rho*v)+(K*rho*w)*(M*v) := add_le_add h1 h2
    _ = _ := by ring

/-- Conditional Lipschitz estimate for terminal corrections on one reference
clock. Both the transported-source difference and transport variation must
be verified for the actual selected orbit before application to the PDE. -/
theorem integrated_clock_transport_difference {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P Q : ℝ → E →L[ℝ] E) (F J : ℝ → E)
    (ell b B : ℝ → ℝ)
    (s T gamma theta kappa A eps L K M rho : ℝ)
    (hT : s ≤ T)
    (hell : ∀ u, 0 < ell u) (hb : Continuous b)
    (hlog : ∀ u, HasDerivAt (fun v => Real.log (ell v)) (-b u) u)
    (hp : 0 ≤ gamma+theta) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hrho : 0 ≤ rho)
    (hd : 0 < kappa-(gamma+theta)*eps)
    (hPF : IntegrableOn (fun t => P t (F t)) (Ioi T))
    (hQJ : IntegrableOn (fun t => Q t (J t)) (Ioi T))
    (hgap : ∀ t, s < t → kappa*(t-s) ≤ B t)
    (hbudget : ∀ t, s < t → -(∫ u in s..t, b u) ≤ A+eps*(t-s))
    (hsource : ∀ᵐ t ∂(volume.restrict (Ioi T)),
      ‖P t‖ ≤ Real.exp (-(B t+theta*(∫ u in s..t, b u))) ∧
      ‖P t-Q t‖ ≤ K*rho*Real.exp (-(B t+theta*(∫ u in s..t, b u))) ∧
      ‖F t-J t‖ ≤ L*rho*ell t ^ gamma ∧
      ‖J t‖ ≤ M*ell t ^ gamma) :
    ‖(∫ t in Ioi T, P t (F t)) - (∫ t in Ioi T, Q t (J t))‖ ≤
        ((L+K*M)*rho) * ell s ^ gamma * Real.exp ((gamma+theta)*A) *
          Real.exp (-(kappa-(gamma+theta)*eps)*(T-s)) /
          (kappa-(gamma+theta)*eps) := by
  have hdiff : IntegrableOn (fun t => P t (F t)-Q t (J t)) (Ioi T) :=
    hPF.sub hQJ
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi T)),
      ‖P t (F t)-Q t (J t)‖ ≤
        ((L+K*M)*rho) *
        (Real.exp (-(B t+theta*(∫ u in s..t, b u))) * ell t ^ gamma) := by
    filter_upwards [hsource] with t ht
    exact transported_residual_difference_bound (P t) (Q t) (F t) (J t)
      _ _ L K M rho (Real.exp_nonneg _) hK hrho ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  have h := integrated_clock_tail_bound
    (fun t => P t (F t)-Q t (J t)) ell b B s T gamma theta kappa A eps
    ((L+K*M)*rho) hT hell hb hlog hp (by positivity) hd
    hdiff.aestronglyMeasurable hgap hbudget hbound
  have hout := h.2
  rw [integral_sub hPF hQJ] at hout
  exact hout

#print axioms transported_residual_difference_bound
#print axioms integrated_clock_transport_difference
end HBL.DynamicAudit.IntegratedGate
