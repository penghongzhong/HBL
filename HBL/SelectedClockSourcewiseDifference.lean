import HBL.SelectedClockIntegratedTail

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.IntegratedGate

/-- Estimate transport variation on the particular datum rather than in
operator norm. This allows regularity or moment bounds on the datum. -/
theorem sourcewise_transport_difference_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P Q : E →L[ℝ] E) (f g : E)
    (w v L K rho : ℝ)
    (hw : 0 ≤ w)
    (hP : ‖P‖ ≤ w)
    (hfg : ‖f-g‖ ≤ L*rho*v)
    (hdata : ‖P g-Q g‖ ≤ K*rho*(w*v)) :
    ‖P f-Q g‖ ≤ ((L+K)*rho)*(w*v) := by
  have he : P f-Q g = P (f-g)+(P g-Q g) := by
    rw [map_sub]
    abel
  have h1 : ‖P (f-g)‖ ≤ w*(L*rho*v) :=
    (P.le_opNorm (f-g)).trans
      (mul_le_mul hP hfg (norm_nonneg _) hw)
  rw [he]
  calc
    ‖P (f-g)+(P g-Q g)‖ ≤ ‖P (f-g)‖+‖P g-Q g‖ := norm_add_le _ _
    _ ≤ w*(L*rho*v)+K*rho*(w*v) := add_le_add h1 hdata
    _ = _ := by ring

/-- Sourcewise terminal difference without a uniform operator-norm
Lipschitz hypothesis on the full ambient Hilbert space. -/
theorem integrated_clock_sourcewise_difference {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P Q : ℝ → E →L[ℝ] E) (F J : ℝ → E)
    (ell b B : ℝ → ℝ)
    (s T gamma theta kappa A eps L K rho : ℝ)
    (hT : s ≤ T)
    (hell : ∀ u, 0 < ell u) (hb : Continuous b)
    (hlog : ∀ u, HasDerivAt (fun v => Real.log (ell v)) (-b u) u)
    (hp : 0 ≤ gamma+theta) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hrho : 0 ≤ rho)
    (hd : 0 < kappa-(gamma+theta)*eps)
    (hPF : IntegrableOn (fun t => P t (F t)) (Ioi T))
    (hQJ : IntegrableOn (fun t => Q t (J t)) (Ioi T))
    (hgap : ∀ t, s < t → kappa*(t-s) ≤ B t)
    (hbudget : ∀ t, s < t → -(∫ u in s..t, b u) ≤ A+eps*(t-s))
    (hsource : ∀ᵐ t ∂(volume.restrict (Ioi T)),
      ‖P t‖ ≤ Real.exp (-(B t+theta*(∫ u in s..t, b u))) ∧
      ‖F t-J t‖ ≤ L*rho*ell t ^ gamma ∧
      ‖P t (J t)-Q t (J t)‖ ≤ K*rho*
        (Real.exp (-(B t+theta*(∫ u in s..t, b u))) * ell t ^ gamma)) :
    ‖(∫ t in Ioi T, P t (F t)) - (∫ t in Ioi T, Q t (J t))‖ ≤
        ((L+K)*rho) * ell s ^ gamma * Real.exp ((gamma+theta)*A) *
          Real.exp (-(kappa-(gamma+theta)*eps)*(T-s)) /
          (kappa-(gamma+theta)*eps) := by
  have hdiff : IntegrableOn (fun t => P t (F t)-Q t (J t)) (Ioi T) :=
    hPF.sub hQJ
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi T)),
      ‖P t (F t)-Q t (J t)‖ ≤
        ((L+K)*rho) *
        (Real.exp (-(B t+theta*(∫ u in s..t, b u))) * ell t ^ gamma) := by
    filter_upwards [hsource] with t ht
    exact sourcewise_transport_difference_bound (P t) (Q t) (F t) (J t)
      _ _ L K rho (Real.exp_nonneg _) ht.1 ht.2.1 ht.2.2
  have h := integrated_clock_tail_bound
    (fun t => P t (F t)-Q t (J t)) ell b B s T gamma theta kappa A eps
    ((L+K)*rho) hT hell hb hlog hp (by positivity) hd
    hdiff.aestronglyMeasurable hgap hbudget hbound
  have hout := h.2
  rw [integral_sub hPF hQJ] at hout
  exact hout

#print axioms sourcewise_transport_difference_bound
#print axioms integrated_clock_sourcewise_difference
end HBL.DynamicAudit.IntegratedGate
