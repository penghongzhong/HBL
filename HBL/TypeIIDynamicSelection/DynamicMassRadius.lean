import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! A scale measured by the mass of the radial field F(t,r)=r u(t,r).
The current and the Galerkin forcing term are evaluated on this same field. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.DynamicMassRadius

def massInside (F : ℝ → ℝ → ℂ) (t R : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..R, ‖F t x‖ ^ 2

def current (F : ℝ → ℝ → ℂ) (t R : ℝ) : ℝ :=
  (star (F t R) * deriv (F t) R).im

def effectiveFlux (F e : ℝ → ℝ → ℂ) (t R : ℝ) : ℝ :=
  current F t R - current F t 0 - ∫ x in (0:ℝ)..R, (star (F t x) * e t x).re

def transverse (K : ℝ) (F : ℝ → ℝ → ℂ) (t R : ℝ) : ℝ :=
  2 * K * R - ‖F t R‖ ^ 2

private theorem norm_sq_deriv {f : ℝ → ℂ} {v : ℂ} {x : ℝ} (h : HasDerivAt f v x) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (star (f x) * v).re) x := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  have hd := (hr.mul hr).add (hi.mul hi)
  change HasDerivAt (fun s => (f s).re * (f s).re + (f s).im * (f s).im) _ x at hd
  simp only [Complex.sq_norm, Complex.normSq_apply]
  apply hd.congr_deriv
  simp [Complex.mul_re]
  ring

private theorem current_deriv {F : ℝ → ℝ → ℂ} {t r : ℝ} {v : ℂ}
    (h : DifferentiableAt ℝ (F t) r)
    (h2 : HasDerivAt (deriv (F t)) v r) :
    HasDerivAt (current F t) (star (F t r) * v).im r := by
  have hbar := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r h.hasDerivAt
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hbar.mul h2)
  apply hd.congr_deriv
  change (star (deriv (F t) r) * deriv (F t) r + star (F t r) * v).im = _
  simp [Complex.mul_im]
  ring

private theorem density_rhs (F Frr e : ℂ) (V : ℝ) :
    2 * (star F * (Complex.I * (Frr + (V:ℂ) * F) + e)).re =
      (-2) * (star F * Frr).im + 2 * (star F * e).re := by
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

/-- Local mass balance for a forced radial Schrödinger flow with a real
potential. A compact spacetime neighborhood suffices for the time derivative. -/
theorem local_mass_balance_of_equation {F e A : ℝ → ℝ → ℂ} {V : ℝ → ℝ → ℝ}
    {t R δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ s ∈ Metric.closedBall t δ, Continuous (F s))
    (he : Continuous (e t))
    (hA : Continuous (A t))
    (hfield : ContinuousOn (fun p : ℝ × ℝ => 2 * (star (F p.1 p.2) *
      (Complex.I * (A p.1 p.2 + (V p.1 p.2 : ℂ) * F p.1 p.2) + e p.1 p.2)).re)
      (Metric.closedBall t δ ×ˢ uIcc 0 R))
    (hsp : ∀ r ∈ uIcc 0 R, DifferentiableAt ℝ (F t) r ∧
      HasDerivAt (deriv (F t)) (A t r) r)
    (hpde : ∀ s ∈ Metric.ball t δ, ∀ r ∈ uIcc 0 R,
      HasDerivAt (fun s' => F s' r)
        (Complex.I * (A s r + (V s r : ℂ) * F s r) + e s r) s) :
    HasDerivAt (fun s => massInside F s R) (-2 * effectiveFlux F e t R) t := by
  let D := fun s r => 2 * (star (F s r) * (Complex.I *
    (A s r + (V s r : ℂ) * F s r) + e s r)).re
  let J := fun r => (star (F t r) * A t r).im
  let E := fun r => (star (F t r) * e t r).re
  have hFt := hF t (Metric.mem_closedBall_self hδ.le)
  have cj : Continuous J := Complex.continuous_im.comp ((hFt.star).mul hA)
  have ce : Continuous E := Complex.continuous_re.comp ((hFt.star).mul he)
  have iJ : IntervalIntegrable J volume 0 R := cj.intervalIntegrable _ _
  have iE : IntervalIntegrable E volume 0 R := ce.intervalIntegrable _ _
  have deq (r : ℝ) : D t r = (-2) * J r + 2 * E r := density_rhs _ _ _ _
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun r => ‖F s r‖ ^ 2)
      (volume.restrict (uIoc 0 R)) := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    exact ((hF s (Metric.ball_subset_closedBall hs)).norm.pow 2).aestronglyMeasurable
  have hmeasD : AEStronglyMeasurable (D t) (volume.restrict (uIoc 0 R)) := by
    have eq : D t = fun r => (-2) * J r + 2 * E r := funext deq
    rw [eq]
    exact ((continuous_const.mul cj).add (continuous_const.mul ce)).aestronglyMeasurable
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t δ).prod (isCompact_uIcc (a:=0) (b:=R))).exists_bound_of_continuousOn hfield
  have hbound : ∀ᵐ r ∂volume, r ∈ uIoc 0 R → ∀ s ∈ Metric.ball t δ, ‖D s r‖ ≤ B :=
    Eventually.of_forall (fun r hr s hs => hB (s,r) ⟨Metric.ball_subset_closedBall hs,
      uIoc_subset_uIcc hr⟩)
  have hdiff : ∀ᵐ r ∂volume, r ∈ uIoc 0 R → ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun s' => ‖F s' r‖ ^ 2) (D s r) s :=
    Eventually.of_forall (fun r hr s hs => norm_sq_deriv (hpde s hs r (uIoc_subset_uIcc hr)))
  have hInt := (hFt.norm.pow 2).intervalIntegrable (μ:=volume) 0 R
  have hIB : IntervalIntegrable (fun _ : ℝ => B) volume 0 R := intervalIntegrable_const
  have hd : HasDerivAt (fun s => massInside F s R) (∫ r in (0:ℝ)..R, D t r) t := by
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds t hδ) hmeas hInt hmeasD hbound hIB hdiff).2
  have ft : (∫ r in (0:ℝ)..R, J r) = current F t R - current F t 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => current_deriv (hsp r hr).1 (hsp r hr).2) iJ
  apply hd.congr_deriv
  rw [intervalIntegral.integral_congr (g:=fun r => (-2) * J r + 2 * E r) (fun r _ => deq r),
    intervalIntegral.integral_add (iJ.const_mul _) (iE.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ft]
  unfold effectiveFlux
  dsimp [E]
  ring

theorem radial_mass_derivative {F : ℝ → ℝ → ℂ} {t R : ℝ} (h : Continuous (F t)) :
    HasDerivAt (massInside F t) (‖F t R‖ ^ 2) R := by
  have d := h.norm.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable _ _)
    (d.stronglyMeasurableAtFilter _ _) d.continuousAt

set_option maxHeartbeats 1000000 in
/-- The velocity of a continuously tracked mass radius follows from local conservation. -/
theorem mass_radius_velocity {F e : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {K t : ℝ}
    (hF : Continuous (F t))
    (hM : DifferentiableAt ℝ (fun p : ℝ × ℝ => massInside F p.1 p.2) (t, ρ t))
    (hρ : DifferentiableAt ℝ ρ t)
    (hbalance : HasDerivAt (fun s => massInside F s (ρ t)) (-2 * effectiveFlux F e t (ρ t)) t)
    (hlevel : ∀ᶠ s in 𝓝 t, massInside F s (ρ s) = K * (ρ s)^2)
    (htrans : transverse K F t (ρ t) ≠ 0) :
    HasDerivAt ρ (-2 * effectiveFlux F e t (ρ t) / transverse K F t (ρ t)) t := by
  let L := fderiv ℝ (fun p : ℝ × ℝ => massInside F p.1 p.2) (t, ρ t)
  have hL : HasFDerivAt (fun p : ℝ × ℝ => massInside F p.1 p.2) L (t,ρ t) := hM.hasFDerivAt
  have ht : HasDerivAt (fun s => massInside F s (ρ t)) (L (1,0)) t :=
    hL.comp_hasDerivAt (f := fun s : ℝ => (s,ρ t)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (ρ t)))
  have hR : HasDerivAt (massInside F t) (L (0,1)) (ρ t) :=
    hL.comp_hasDerivAt (f := fun r : ℝ => (t,r)) (ρ t) ((hasDerivAt_const (ρ t) t).prodMk (hasDerivAt_id (ρ t)))
  have hp : HasDerivAt (fun s => massInside F s (ρ s)) (L (1,deriv ρ t)) t :=
    hL.comp_hasDerivAt (f := fun s : ℝ => (s,ρ s)) t ((hasDerivAt_id t).prodMk hρ.hasDerivAt)
  have hp' := ((hρ.hasDerivAt.pow 2).const_mul K).congr_of_eventuallyEq hlevel
  have eq := hp.unique hp'
  have split : (1,deriv ρ t) = ((1,0):ℝ × ℝ) + deriv ρ t • ((0,1):ℝ × ℝ) := by simp
  rw [split, map_add, map_smul, ht.unique hbalance, hR.unique (radial_mass_derivative hF)] at eq
  apply hρ.hasDerivAt.congr_deriv
  apply (eq_div_iff htrans).mpr
  unfold transverse
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul] at eq
  linarith

/-- Two-sided speed estimates use the current-to-transversality ratio; the
terminal scale may be positive, as in a finite-rank approximation. -/
theorem mass_radius_window {F e : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {K a b c C : ℝ}
    (hab : a < b) (hcρ : ContinuousOn ρ (Icc a b))
    (hpos : ∀ t ∈ Ioo a b, 0 < ρ t)
    (hregular : ∀ t ∈ Ioo a b, Continuous (F t) ∧
      DifferentiableAt ℝ (fun p : ℝ × ℝ => massInside F p.1 p.2) (t, ρ t) ∧
      DifferentiableAt ℝ ρ t)
    (hbalance : ∀ t ∈ Ioo a b, HasDerivAt (fun s => massInside F s (ρ t))
      (-2 * effectiveFlux F e t (ρ t)) t)
    (hlevel : ∀ t ∈ Ioo a b, massInside F t (ρ t) = K * (ρ t)^2)
    (htrans : ∀ t ∈ Ioo a b, transverse K F t (ρ t) ≠ 0)
    (hflux : ∀ t ∈ Ioo a b,
      c * √(ρ t) ≤ effectiveFlux F e t (ρ t) / transverse K F t (ρ t) ∧
      effectiveFlux F e t (ρ t) / transverse K F t (ρ t) ≤ C * √(ρ t)) :
    √(ρ b) + c * (b-a) ≤ √(ρ a) ∧ √(ρ a) ≤ √(ρ b) + C * (b-a) := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) := mass_radius_velocity
    (hregular t ht).1 (hregular t ht).2.1 (hregular t ht).2.2 (hbalance t ht)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hlevel) (htrans t ht)
  have hs (t : ℝ) (ht : t ∈ Ioo a b) := (hd t ht).sqrt (hpos t ht).ne'
  obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope (fun t => √(ρ t)) hab hcρ.sqrt
    (fun t ht => (hs t ht).differentiableAt.differentiableWithinAt)
  rw [(hs u hu).deriv] at he
  have hsq := Real.sqrt_pos.mpr (hpos u hu)
  have idiv : -2 * effectiveFlux F e u (ρ u) / transverse K F u (ρ u) / (2 * √(ρ u)) =
      -(effectiveFlux F e u (ρ u) / transverse K F u (ρ u)) / √(ρ u) := by ring
  rw [idiv] at he
  have lo : -C ≤ (√(ρ b) - √(ρ a)) / (b-a) := by
    rw [← he, le_div_iff₀ hsq]
    linarith [(hflux u hu).2]
  have hi : (√(ρ b) - √(ρ a)) / (b-a) ≤ -c := by
    rw [← he, div_le_iff₀ hsq]
    linarith [(hflux u hu).1]
  constructor <;> linarith [(le_div_iff₀ (sub_pos.mpr hab)).mp lo,
    (div_le_iff₀ (sub_pos.mpr hab)).mp hi]

/-- A terminally vanishing mass radius has a quadratic two-sided rate. -/
theorem quadratic_mass_radius {F e : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {K a T c C : ℝ}
    (hre : ContinuousOn ρ (Icc a T)) (hT : ρ T = 0) (hc : 0 ≤ c)
    (hpos : ∀ t ∈ Ioo a T, 0 < ρ t)
    (hregular : ∀ t ∈ Ioo a T, Continuous (F t) ∧
      DifferentiableAt ℝ (fun p : ℝ × ℝ => massInside F p.1 p.2) (t, ρ t) ∧
      DifferentiableAt ℝ ρ t)
    (hbalance : ∀ t ∈ Ioo a T, HasDerivAt (fun s => massInside F s (ρ t))
      (-2 * effectiveFlux F e t (ρ t)) t)
    (hlevel : ∀ t ∈ Ioo a T, massInside F t (ρ t) = K * (ρ t)^2)
    (htrans : ∀ t ∈ Ioo a T, transverse K F t (ρ t) ≠ 0)
    (hflux : ∀ t ∈ Ioo a T,
      c * √(ρ t) ≤ effectiveFlux F e t (ρ t) / transverse K F t (ρ t) ∧
      effectiveFlux F e t (ρ t) / transverse K F t (ρ t) ≤ C * √(ρ t)) :
    ∀ t ∈ Ioo a T, (c * (T-t))^2 ≤ ρ t ∧ ρ t ≤ (C * (T-t))^2 := by
  intro t ht
  have sub : Ioo t T ⊆ Ioo a T := fun _ hs => ⟨ht.1.trans hs.1, hs.2⟩
  have win := mass_radius_window ht.2 (hre.mono (Icc_subset_Icc_left ht.1.le))
    (fun s hs => hpos s (sub hs)) (fun s hs => hregular s (sub hs))
    (fun s hs => hbalance s (sub hs)) (fun s hs => hlevel s (sub hs))
    (fun s hs => htrans s (sub hs)) (fun s hs => hflux s (sub hs))
  simp only [hT,Real.sqrt_zero,zero_add] at win
  have hs := Real.sq_sqrt (hpos t ht).le
  constructor
  · have q := (sq_le_sq₀ (mul_nonneg hc (sub_nonneg.mpr ht.2.le)) (Real.sqrt_nonneg _)).2 win.1
    linarith
  · have q := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans win.2)).2 win.2
    linarith

/-- The physical radial field attains the lower amplitude enforced by its
ball mass. This turns a shrinking radius into an observable blow-up bound. -/
theorem amplitude_of_ball_mass {F u : ℝ → ℝ → ℂ} {K t R : ℝ} (hR : 0 < R)
    (hu : Continuous (u t)) (hF : ∀ r ∈ Icc 0 R, F t r = (r:ℂ) * u t r)
    (hM : massInside F t R = K * R^2) :
    ∃ r ∈ Icc 0 R, 3*K/R ≤ ‖u t r‖ ^ 2 := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR.le)
    (hu.norm.pow 2).continuousOn
  refine ⟨y,hy,?_⟩
  have hpow : (∫ x in (0:ℝ)..R, x^2) = R^3/3 := by
    have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x^3/3) (x^2) x := by
      apply (((hasDerivAt_id x).pow 3).div_const 3).congr_deriv
      simp
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=R) (fun x _ => hd x) ((continuous_id.pow 2).intervalIntegrable _ _)
  have hmass : massInside F t R = ∫ x in (0:ℝ)..R, x^2 * ‖u t x‖^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hR.le] at hx
    change ‖F t x‖ ^ 2 = x^2 * ‖u t x‖^2
    rw [hF x hx, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1,mul_pow]
  have hm := intervalIntegral.integral_mono_on (μ:=volume) hR.le
    (((continuous_id.pow 2).mul (hu.norm.pow 2)).intervalIntegrable _ _)
    (((continuous_id.pow 2).mul (continuous_const (y:=‖u t y‖^2))).intervalIntegrable _ _)
    (fun x hx => mul_le_mul_of_nonneg_left ((isMaxOn_iff.mp hmax) x hx) (sq_nonneg x))
  change (∫ x in (0:ℝ)..R, x^2 * ‖u t x‖^2) ≤ ∫ x in (0:ℝ)..R, x^2 * ‖u t y‖^2 at hm
  rw [← hmass,hM,intervalIntegral.integral_mul_const,hpow] at hm
  apply (div_le_iff₀ hR).2
  apply le_of_not_gt
  intro hn
  nlinarith [mul_lt_mul_of_pos_left hn (sq_pos_of_pos hR)]

#print axioms local_mass_balance_of_equation
#print axioms radial_mass_derivative
#print axioms mass_radius_velocity
#print axioms mass_radius_window
#print axioms quadratic_mass_radius
#print axioms amplitude_of_ball_mass
end HBL.TypeIIDynamicSelection.DynamicMassRadius
