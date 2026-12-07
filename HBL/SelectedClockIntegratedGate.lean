import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
Scalar integrated damping for a selected scale. No particular trajectory,
Fourier operator, or nonlinear equation is asserted by this module.
-/
noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.IntegratedGate

theorem log_clock_integral (ell b : ℝ → ℝ) (s t : ℝ)
    (hb : Continuous b)
    (hlog : ∀ u, HasDerivAt (fun v => Real.log (ell v)) (-b u) u) :
    Real.log (ell t) - Real.log (ell s) = -(∫ u in s..t, b u) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hlog u) (hb.neg.intervalIntegrable s t)
  rw [intervalIntegral.integral_neg] at h
  exact h.symm

theorem clock_trap_iff (ell b : ℝ → ℝ) (s t K : ℝ)
    (hK : 0 < K) (hell : ∀ u, 0 < ell u) (hb : Continuous b)
    (hlog : ∀ u, HasDerivAt (fun v => Real.log (ell v)) (-b u) u) :
    ell t ≤ K * ell s ↔ -(∫ u in s..t, b u) ≤ Real.log K := by
  have h := log_clock_integral ell b s t hb hlog
  calc
    ell t ≤ K * ell s ↔ Real.log (ell t) ≤ Real.log (K * ell s) := by
      constructor
      · intro H
        apply Real.exp_le_exp.mp
        simpa only [Real.exp_log (hell t),Real.exp_log (mul_pos hK (hell s))] using H
      · intro H
        have he := Real.exp_le_exp.mpr H
        simpa only [Real.exp_log (hell t),Real.exp_log (mul_pos hK (hell s))] using he
    _ ↔ _ := by
      rw [Real.log_mul hK.ne' (hell s).ne',← h]
      constructor <;> intro H <;> linarith

theorem weighted_clock_integrated_gate
    (ell b : ℝ → ℝ) (s t gamma theta G kappa A eps : ℝ)
    (hell : ∀ u, 0 < ell u) (hb : Continuous b)
    (hlog : ∀ u, HasDerivAt (fun v => Real.log (ell v)) (-b u) u)
    (hp : 0 ≤ gamma+theta)
    (hG : kappa*(t-s) ≤ G)
    (hB : -(∫ u in s..t, b u) ≤ A+eps*(t-s)) :
    Real.exp (-(G+theta*(∫ u in s..t, b u))) * ell t ^ gamma ≤
      ell s ^ gamma * Real.exp ((gamma+theta)*A) *
        Real.exp (-(kappa-(gamma+theta)*eps)*(t-s)) := by
  have h := log_clock_integral ell b s t hb hlog
  have he : ell t ^ gamma = ell s ^ gamma *
      Real.exp (-gamma*(∫ u in s..t, b u)) := by
    rw [Real.rpow_def_of_pos (hell t),Real.rpow_def_of_pos (hell s),← Real.exp_add]
    congr 1
    nlinarith [congrArg (fun x : ℝ => gamma*x) h]
  have hbudget := mul_le_mul_of_nonneg_left hB hp
  have hexp : -(G+theta*(∫ u in s..t, b u)) +
        (-gamma*(∫ u in s..t, b u)) ≤
      (gamma+theta)*A - (kappa-(gamma+theta)*eps)*(t-s) := by
    linarith [hG,hbudget]
  rw [he]
  calc
    _ = ell s ^ gamma * Real.exp (-(G+theta*(∫ u in s..t, b u)) +
        (-gamma*(∫ u in s..t, b u))) := by rw [Real.exp_add]; ring
    _ ≤ ell s ^ gamma * Real.exp ((gamma+theta)*A -
        (kappa-(gamma+theta)*eps)*(t-s)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg (hell s).le _)
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring

#print axioms log_clock_integral
#print axioms clock_trap_iff
#print axioms weighted_clock_integrated_gate
end HBL.DynamicAudit.IntegratedGate
