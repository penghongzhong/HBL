import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! A nonzero logarithmic drift is incompatible with a finite limit even
after adding an arbitrary Lebesgue-integrable forcing on a terminal time tail. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.IntegrableDriftObstruction

/-- Integrating the one-sided derivative of c log(s) - M(s) needs only
eventual differentiability of M. The error can be signed and measurable,
and it may have arbitrarily high spikes. -/
theorem integrable_tail_precludes_log_drift (M h : ℝ → ℝ) (m c : ℝ) (hc : 0 < c)
    (hm : Tendsto M atTop (𝓝 m)) (hd : ∀ᶠ s in atTop, DifferentiableAt ℝ M s)
    (hi : ∃ S : ℝ, IntegrableOn h (Ici S))
    (hl : ∀ᶠ s in atTop, c/s - h s ≤ deriv M s) : False := by
  obtain ⟨S,hint⟩ := hi
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventually_ge_atTop S).and ((eventually_gt_atTop (0:ℝ)).and (hd.and hl)))
  let F := fun x : ℝ => c*Real.log x - M x
  have hF (x : ℝ) (hx : T ≤ x) : HasDerivAt F (c/x-deriv M x) x := by
    obtain ⟨_,hpos,hD,_⟩ := hT x hx
    rw [div_eq_mul_inv]
    change HasDerivAt ((fun y : ℝ => c * Real.log y) - M) (c * x⁻¹ - deriv M x) x
    exact ((Real.hasDerivAt_log hpos.ne').const_mul c).sub hD.hasDerivAt
  have habs : IntegrableOn (fun x => |h x|) (Ici S) := hint.abs
  let cost := ∫ x in Ici S, |h x|
  have upper (t : ℝ) (ht : T ≤ t) : F t - F T ≤ cost := by
    have sub : Icc T t ⊆ Ici S := fun x hx => (hT x hx.1).1
    have hcF : ContinuousOn F (Icc T t) := fun x hx => (hF x hx.1).continuousAt.continuousWithinAt
    have hb := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht hcF
      (fun x hx => (hF x hx.1.le).hasDerivWithinAt)
      (habs.mono_set sub) (fun x hx => by linarith [(hT x hx.1.le).2.2.2, le_abs_self (h x)])
    rw [intervalIntegral.integral_of_le ht] at hb
    exact hb.trans (setIntegral_mono_set habs (.of_forall fun x => abs_nonneg _) <|
      ae_of_all _ fun x hx => sub (Ioc_subset_Icc_self hx))
  have hlog := Real.tendsto_log_atTop.eventually_gt_atTop ((cost + F T + m + 1)/c)
  obtain ⟨t,hL,hM,ht⟩ := (hlog.and ((hm.eventually_lt_const (by linarith : m < m+1)).and (eventually_ge_atTop T))).exists
  have ha := (div_lt_iff₀ hc).mp hL
  have hb := upper t ht
  change c * Real.log t - M t - F T ≤ cost at hb
  nlinarith

#print axioms integrable_tail_precludes_log_drift
end HBL.TypeIIDynamicSelection.IntegrableDriftObstruction
