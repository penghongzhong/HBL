module
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item31
variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact-time uniform bound from individual orbit continuity. -/
theorem compact_bound {T : ℝ} {W : ℝ → D →L[ℝ] E}
    (hc : ∀ x, ContinuousOn (fun t => W t x) (Icc 0 T)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ‖W t‖ ≤ C := by
  have h (x : D) : ∃ C, ∀ t : Icc 0 T, ‖W t.val x‖ ≤ C := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc x)
    exact ⟨C,fun t => hC t.val t.property⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun t : Icc 0 T => W t.val) h
  exact ⟨max C 1,lt_of_lt_of_le one_pos (le_max_right _ _),
    fun t ht => (hC ⟨t,ht⟩).trans (le_max_left _ _)⟩

/- Local product rule for a strongly differentiable orbit and a differentiable input.
No derivative in operator norm is required. -/
omit [CompleteSpace D] in
theorem moving_apply {R : ℝ → D →L[ℝ] E} {v : ℝ → D} {x : D} {y : E} {t : ℝ}
    (hc : Continuous (fun p : ℝ × D => R p.1 p.2))
    (hv : HasDerivAt v x t) (hr : HasDerivAt (fun s => R s (v t)) y t) :
    HasDerivAt (fun s => R s (v s)) (R t x + y) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hv hr ⊢
  have ht : Tendsto (fun s : ℝ => s) (𝓝[≠] t) (𝓝 t) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu : Tendsto (fun s => R s (slope v t s)) (𝓝[≠] t) (𝓝 (R t x)) :=
    (hc.tendsto (t,x)).comp (ht.prodMk_nhds hv)
  apply (hu.add hr).congr'
  apply Eventually.of_forall
  intro s
  simp only [slope_def_module,map_smul,map_sub,← smul_add,sub_add_sub_cancel]

omit [CompleteSpace D] in
theorem primitive_bound {a t M : ℝ} {f : ℝ → D} (ha : 0 < a) (ht : 0 < t)
    (hc : ContinuousOn f (Ioc 0 t)) (hf : ∀ r ∈ Ioc 0 t, ‖f r‖ ≤ M*r^(a-1)) :
    IntervalIntegrable f volume 0 t ∧ ‖∫ r in (0:ℝ)..t, f r‖ ≤ M*t^a/a := by
  have h : (-1:ℝ) < a-1 := by linarith
  have hb : IntervalIntegrable (fun r : ℝ => M*r^(a-1)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' h).const_mul M
  have h' : ∀ᵐ r ∂volume, r ∈ Ioc 0 t → ‖f r‖ ≤ M*r^(a-1) := Eventually.of_forall hf
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    exact hb.1.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr h')
  · refine (intervalIntegral.norm_integral_le_of_norm_le ht.le h' hb).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl h),
        sub_add_cancel, Real.zero_rpow ha.ne',sub_zero,mul_div_assoc]

#print axioms compact_bound
#print axioms moving_apply
#print axioms primitive_bound
end HBL.V7.Item31

