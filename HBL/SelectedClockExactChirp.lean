import HBL.SelectedClockIntegratedGate

noncomputable section
open MeasureTheory
namespace HBL.DynamicAudit.ExactSelectedChirp

/-- The normalized primitive for c = 1/2 - b, with (log ell)' = -b.
An additive constant in the primitive cancels in the terminal chirp. -/
def clockPrimitive (ell : ℝ → ℝ) (u : ℝ) : ℝ :=
  u/2 + Real.log (ell u)

/-- The same terminal integral as in the nonautonomous Kummer checkpoint,
with the selected spatial coefficient a = ell². -/
def selectedTerminalChirp (ell : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (2*clockPrimitive ell s) *
    ∫ u in s..t, (ell u)^2 * Real.exp (-2*clockPrimitive ell u)

theorem clockPrimitive_hasDerivAt (ell b : ℝ → ℝ) (s : ℝ)
    (hlog : HasDerivAt (fun u => Real.log (ell u)) (-b s) s) :
    HasDerivAt (clockPrimitive ell) (1/2-b s) s := by
  have h := ((hasDerivAt_id s).div_const (2:ℝ)).add hlog
  change HasDerivAt ((fun x : ℝ => id x / 2) + fun u => Real.log (ell u)) (1/2-b s) s
  rw [sub_eq_add_neg]
  exact h

/-- The integral is explicit: the time-varying scale cancels pointwise
inside the chirp. No derivative bounds on the clock are required. -/
theorem selectedTerminalChirp_exact (ell : ℝ → ℝ) (s t : ℝ)
    (hell : ∀ u, 0 < ell u) :
    selectedTerminalChirp ell s t =
      (ell s)^2 * (1-Real.exp (-(t-s))) := by
  have hrow (u : ℝ) :
      (ell u)^2 * Real.exp (-2*clockPrimitive ell u) = Real.exp (-u) := by
    unfold clockPrimitive
    rw [show -2*(u/2+Real.log (ell u)) =
      -u + -(Real.log (ell u)+Real.log (ell u)) by ring,
      Real.exp_add, Real.exp_neg (Real.log (ell u)+Real.log (ell u)), Real.exp_add]
    simp only [Real.exp_log (hell u)]
    field_simp [(hell u).ne']
  have hI : (∫ u in s..t, Real.exp (-u)) = Real.exp (-s)-Real.exp (-t) := by
    have hd (u : ℝ) : HasDerivAt (fun v : ℝ => -Real.exp (-v))
        (Real.exp (-u)) u := by
      convert (((hasDerivAt_id u).neg.exp).neg) using 1 <;> (try rfl)
      simp
    have hc : Continuous (fun u : ℝ => Real.exp (-u)) := by fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hd u) (hc.intervalIntegrable s t)
    rw [h]
    ring
  unfold selectedTerminalChirp
  simp_rw [hrow]
  rw [hI]
  unfold clockPrimitive
  rw [show 2*(s/2+Real.log (ell s)) =
      s+(Real.log (ell s)+Real.log (ell s)) by ring,
      Real.exp_add, Real.exp_add]
  simp only [Real.exp_log (hell s)]
  have he : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = (ell s)^2*(Real.exp s*Real.exp (-s)-Real.exp s*Real.exp (-t)) := by ring
    _ = _ := by
      rw [he, ← Real.exp_add, show s + -t = -(t-s) by ring]

/-- Exact history cancellation yields a scale-sensitive phase estimate.
It is not a claim of Lipschitz dependence of the selected nonlinear
trajectory itself. -/
theorem selectedTerminalChirp_difference (ell₀ ell₁ : ℝ → ℝ) (s t : ℝ)
    (h₀ : ∀ u, 0 < ell₀ u) (h₁ : ∀ u, 0 < ell₁ u) (hst : s ≤ t) :
    |selectedTerminalChirp ell₁ s t-selectedTerminalChirp ell₀ s t| ≤
      (ell₁ s+ell₀ s)*|ell₁ s-ell₀ s| := by
  have he : Real.exp (-(t-s)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hf : 0 ≤ 1-Real.exp (-(t-s)) := sub_nonneg.mpr he
  have hf' : 1-Real.exp (-(t-s)) ≤ 1 := by
    linarith [Real.exp_pos (-(t-s))]
  have hsum : 0 ≤ ell₁ s+ell₀ s := add_nonneg (h₁ s).le (h₀ s).le
  rw [selectedTerminalChirp_exact ell₁ s t h₁,
      selectedTerminalChirp_exact ell₀ s t h₀]
  rw [show (ell₁ s)^2*(1-Real.exp (-(t-s))) -
      (ell₀ s)^2*(1-Real.exp (-(t-s))) =
      ((ell₁ s+ell₀ s)*(ell₁ s-ell₀ s))*(1-Real.exp (-(t-s))) by ring,
      abs_mul, abs_mul, abs_of_nonneg hsum,
      abs_of_nonneg hf]
  exact (mul_le_mul_of_nonneg_left hf' (mul_nonneg hsum (abs_nonneg _))).trans_eq (mul_one _)

theorem selectedTerminalChirp_quadratic_budget
    (ell₀ ell₁ : ℝ → ℝ) (s t δ : ℝ)
    (h₀ : ∀ u, 0 < ell₀ u) (h₁ : ∀ u, 0 < ell₁ u) (hst : s ≤ t)
    (hbudget : (ell₁ s+ell₀ s)*|ell₁ s-ell₀ s| ≤ δ^2) :
    |selectedTerminalChirp ell₁ s t-selectedTerminalChirp ell₀ s t| ≤ δ^2 :=
  (selectedTerminalChirp_difference ell₀ ell₁ s t h₀ h₁ hst).trans hbudget

#print axioms clockPrimitive_hasDerivAt
#print axioms selectedTerminalChirp_exact
#print axioms selectedTerminalChirp_difference
#print axioms selectedTerminalChirp_quadratic_budget
end HBL.DynamicAudit.ExactSelectedChirp
