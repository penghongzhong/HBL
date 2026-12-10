module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! Both sides of the normalized diagonal Green kernel have an explicit
weighted estimate. The stable side requires a late initial time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace HBL.V7.Item49
variable {s t S m μ e C B p : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exp_to_power (ht : 0 < t) (hs : t ≤ s) (hp : 0 ≤ p)
    (he : p ≤ e*t) : Real.exp (-e*(s-t)) ≤ (t/s)^p := by
  have hs' := ht.trans_le hs
  have hx := Real.log_le_sub_one_of_pos (div_pos hs' ht)
  have hl : (s/t-1)*p ≤ (s-t)*e := by
    rw [div_sub_one ht.ne', div_mul_eq_mul_div]
    apply (div_le_iff₀ ht).2
    exact (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hs)).trans_eq (by ring)
  rw [Real.rpow_def_of_pos (div_pos ht hs'),Real.exp_le_exp,
      Real.log_div ht.ne' hs'.ne']
  rw [Real.log_div hs'.ne' ht.ne'] at hx
  linarith [mul_le_mul_of_nonneg_right hx hp]

omit [NormedSpace ℝ E] in
theorem kernel_row (hs : 0 < s) (ht : 0 < t) (hc : 0 ≤ C) (x y : E)
    (hu : ‖y‖ ≤ C*(t/s)^p*‖x‖) (hf : t^(m+1)*‖x‖ ≤ B) :
    ‖y‖ ≤ C*B/s^p*t^(p-m-1) := by
  refine hu.trans ?_
  rw [Real.div_rpow ht.le hs.le]
  calc
    _ = C*(t^(m+1)*‖x‖)/s^p*t^(p-m-1) := by
      rw [show p-m-1 = p-(m+1) by ring, Real.rpow_sub ht]
      have h1 := (Real.rpow_pos_of_pos ht (m+1)).ne'
      have h2 := (Real.rpow_pos_of_pos hs p).ne'
      field_simp
    _ ≤ _ := by gcongr

theorem weight_cancel (hs : 0 < s) (m p C B d : ℝ) :
    s^m * (C*B/s^p * (s^(p-m)/d)) = C/d*B := by
  rw [Real.rpow_sub hs]
  have hm := (Real.rpow_pos_of_pos hs m).ne'
  have hp := (Real.rpow_pos_of_pos hs p).ne'
  by_cases hd : d = 0
  · simp [hd]
  field_simp

theorem future (hs : 0 < s) (hm : μ < m) (g : ℝ → E)
    (hmg : AEStronglyMeasurable g (volume.restrict (Ioi s)))
    (hg : ∀ t > s, ‖g t‖ ≤ C*B/s^μ*t^(μ-m-1)) :
    IntegrableOn g (Ioi s) ∧ s^m * ‖∫ t in Ioi s, g t‖ ≤ C/(m-μ)*B := by
  have h : μ-m-1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt h hs).const_mul (C*B/s^μ)
  have hle : ∀ᵐ t ∂volume.restrict (Ioi s), ‖g t‖ ≤ C*B/s^μ*t^(μ-m-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hg t ht
  refine ⟨hi.mono' hmg hle,?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi hle)
    (Real.rpow_pos_of_pos hs m).le).trans
  rw [integral_const_mul, integral_Ioi_rpow_of_lt h hs,
      show μ-m-1+1=μ-m by ring, show -(s^(μ-m))/(μ-m) = s^(μ-m)/(m-μ) by
        rw [← neg_div_neg_eq (s^(μ-m)) (m-μ),neg_sub]]
  exact (weight_cancel hs m μ C B (m-μ)).le

theorem past (hS : 0 < S) (hs : S ≤ s) (hp : m < p) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (g : ℝ → E) (hmg : AEStronglyMeasurable g (volume.restrict (Ioc S s)))
    (hg : ∀ t ∈ Ioc S s, ‖g t‖ ≤ C*B/s^p*t^(p-m-1)) :
    IntegrableOn g (Ioc S s) ∧ s^m * ‖∫ t in Ioc S s, g t‖ ≤ C/(p-m)*B := by
  have hs' := hS.trans_le hs
  have h : -1 < p-m-1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => t^(p-m-1)) (Icc S s) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (hS.trans_le ht.1).ne')
  have hfi : IntegrableOn (fun t : ℝ => t^(p-m-1)) (Ioc S s) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi := hfi.const_mul (C*B/s^p)
  have hle : ∀ᵐ t ∂volume.restrict (Ioc S s), ‖g t‖ ≤ C*B/s^p*t^(p-m-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hg t ht
  refine ⟨hi.mono' hmg hle,?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi hle)
    (Real.rpow_pos_of_pos hs' m).le).trans
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hs,integral_rpow (Or.inl h),
      show p-m-1+1=p-m by ring, ← weight_cancel hs' m p C B (p-m)]
  have hpm : 0 < p-m := sub_pos.mpr hp
  gcongr
  exact sub_le_self _ (Real.rpow_pos_of_pos hS _).le

#print axioms exp_to_power
#print axioms kernel_row
#print axioms weight_cancel
#print axioms future
#print axioms past
end HBL.V7.Item49
