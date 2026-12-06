import HBL.V7.Env19MomentBasis
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! Classification of locally integrable half-line functions whose second
distributional derivative vanishes. This uses the explicit two-moment
test basis, actual compact support bounds, and Mathlib's distributional
a.e. separation theorem. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff Interval
namespace HBL.V7.Env19Affine
open HBL.V7.Env19MomentTests HBL.V7.Env19MomentBasis

def pair (u f : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), u r * f r

def WeakSecondZero (u : ℝ → ℝ) : Prop :=
  ∀ (phi : ℝ → ℝ) (a b : ℝ), 0 < a → ContDiff ℝ ∞ phi →
    (∀ x ≤ a, phi x = 0) → (∀ x ≥ b, phi x = 0) →
    pair u (deriv (deriv phi)) = 0

theorem compact_test_pair_integrable
    (u f : ℝ → ℝ) (hu : LocallyIntegrableOn u (Ioi (0 : ℝ)) volume)
    (hf : Continuous f) (a b : ℝ) (ha : 0 < a)
    (hlo : ∀ x ≤ a, f x = 0) (hhi : ∀ x ≥ b, f x = 0) :
    Integrable (fun r => u r * f r) volume := by
  have hs : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_le hx.1
  have hui := hu.integrableOn_compact_subset hs isCompact_Icc
  have hfi := hui.mul_continuousOn hf.continuousOn isCompact_Icc
  have he : (Icc a b).indicator (fun r => u r * f r) = fun r => u r * f r := by
    funext r
    by_cases hr : r ∈ Icc a b
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr]
      by_cases hr' : r ≤ a
      · rw [hlo r hr', mul_zero]
      · have hb : b ≤ r := by
          by_contra hn
          exact hr ⟨(lt_of_not_ge hr').le, (lt_of_not_ge hn).le⟩
        rw [hhi r hb, mul_zero]
  rw [← he, integrable_indicator_iff measurableSet_Icc]
  exact hfi

theorem pair_eq_full
    (u f : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ x ≤ a, f x = 0) :
    pair u f = ∫ r, u r * f r := by
  unfold pair
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hr]
  · rw [indicator_of_notMem hr]
    have hr0 : r ≤ 0 := le_of_not_gt hr
    rw [hlo r (hr0.trans ha.le), mul_zero]

theorem primitive_eq_global_moment
    (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) (hb : 0 ≤ b)
    (hhi : ∀ x ≥ b, f x = 0) :
    primitive f b = ∫ r in Ioi (0 : ℝ), f r := by
  have hleft : IntegrableOn f (Ioc (0 : ℝ) b) :=
    hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn f (Ioi b) := by
    have hz : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi b) := by simp
    exact hz.congr_fun (fun r hr => (hhi r hr.le).symm) measurableSet_Ioi
  have hzero : (∫ r in Ioi b, f r) = 0 := by
    calc
      (∫ r in Ioi b, f r) = ∫ _r in Ioi b, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi (fun r hr => hhi r hr.le)
      _ = 0 := by simp
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hleft htail
  rw [Ioc_union_Ioi_eq_Ioi hb, hzero, add_zero] at hsplit
  unfold primitive
  rw [intervalIntegral.integral_of_le hb]
  exact hsplit.symm

theorem compact_test_bounds
    (f : ℝ → ℝ) (hf : HasCompactSupport f) (hs : tsupport f ⊆ Ioi (0 : ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 2 < b ∧
      (∀ x ≤ a, f x = 0) ∧ (∀ x ≥ b, f x = 0) := by
  let K := insert (1 : ℝ) (tsupport f)
  have hK : IsCompact K := hf.insert
  have hne : K.Nonempty := ⟨1, mem_insert _ _⟩
  have hpos : K ⊆ Ioi (0 : ℝ) := by
    intro x hx
    rcases (mem_insert_iff.mp hx) with rfl | hx'
    · norm_num
    · exact hs hx'
  obtain ⟨l, hl, hmin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨r, hr, hmax⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
  let a := min l 1 / 2
  let b := max r 2 + 1
  have hl0 : 0 < l := hpos hl
  have ha0 : 0 < a := by
    dsimp [a]
    exact div_pos (lt_min hl0 (by norm_num)) (by norm_num)
  have ha1 : a < 1 := by
    dsimp [a]
    linarith [min_le_right l (1 : ℝ)]
  have hb2 : 2 < b := by
    dsimp [b]
    linarith [le_max_right r (2 : ℝ)]
  refine ⟨a, b, ha0, ha1, hb2, ?_, ?_⟩
  · intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have hxK : x ∈ K := mem_insert_of_mem _ hxs
    have hh : l ≤ x := hmin hxK
    have hal : a < l := by
      dsimp [a]
      linarith [min_le_left l (1 : ℝ)]
    linarith
  · intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have hxK : x ∈ K := mem_insert_of_mem _ hxs
    have hh : x ≤ r := hmax hxK
    have hbr : r < b := by
      dsimp [b]
      linarith [le_max_left r (2 : ℝ)]
    linarith

/-- All smooth positive-half-line tests are determined by their two
moments. The coefficients depend only on u, not on the support interval. -/
theorem affine_test_representation
    (u : ℝ → ℝ) (hu : LocallyIntegrableOn u (Ioi (0 : ℝ)) volume)
    (hweak : WeakSecondZero u)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (hs : tsupport f ⊆ Ioi (0 : ℝ)) :
    pair u f =
      (pair u q + (∫ r in Ioi (0 : ℝ), r * q r) * pair u dq) *
        (∫ r in Ioi (0 : ℝ), f r) -
      pair u dq * (∫ r in Ioi (0 : ℝ), r * f r) := by
  obtain ⟨a, b, ha, ha1, hb, hlo, hhi⟩ := compact_test_bounds f hcompact hs
  obtain ⟨hbl, hbh⟩ := balanced_support a b ha1 hb f hlo hhi
  obtain ⟨hm0, hm1⟩ := balanced_zero_moments b hb f hf
  have hz := weak_second_zero_annihilates_zero_moments u (balanced b f)
    (balanced_smooth b f hf) a b ha hbl hbh hm0 hm1
    (fun phi hp hpl hph => hweak phi a b ha hp hpl hph)
  have hqi : Integrable (fun r => u r * q r) volume :=
    compact_test_pair_integrable u q hu q_smooth.continuous a b ha
      (fun r hr => q_zero_left (hr.trans_lt ha1))
      (fun r hr => q_zero_right (hb.trans_le hr))
  have hdqi : Integrable (fun r => u r * dq r) volume :=
    compact_test_pair_integrable u dq hu dq_smooth.continuous a b ha
      (fun r hr => dq_zero_left (hr.trans_lt ha1))
      (fun r hr => dq_zero_right (hb.trans_le hr))
  have hfi := compact_test_pair_integrable u f hu hf.continuous a b ha hlo hhi
  let A := primitive f b
  let B := A * firstMoment b q - firstMoment b f
  have he : (fun r => u r * balanced b f r) =
      fun r => u r * f r - A * (u r * q r) - B * (u r * dq r) := by
    funext r
    unfold balanced A B
    ring
  rw [he, integral_sub (hfi.integrableOn.sub (hqi.integrableOn.const_mul A))
      (hdqi.integrableOn.const_mul B),
    integral_sub hfi.integrableOn (hqi.integrableOn.const_mul A),
    integral_const_mul, integral_const_mul] at hz
  change pair u f - A * pair u q - B * pair u dq = 0 at hz
  have hA : A = ∫ r in Ioi (0 : ℝ), f r :=
    primitive_eq_global_moment f hf.continuous b (by linarith) hhi
  have hQ : firstMoment b q = ∫ r in Ioi (0 : ℝ), r * q r :=
    primitive_eq_global_moment (fun r => r * q r)
      (continuous_id.mul q_smooth.continuous) b (by linarith)
      (fun r hr => by rw [q_zero_right (hb.trans_le hr), mul_zero])
  have hF : firstMoment b f = ∫ r in Ioi (0 : ℝ), r * f r :=
    primitive_eq_global_moment (fun r => r * f r)
      (continuous_id.mul hf.continuous) b (by linarith)
      (fun r hr => by rw [hhi r hr, mul_zero])
  dsimp only [B] at hz
  rw [hA, hQ, hF] at hz
  linear_combination hz

#print axioms compact_test_pair_integrable
#print axioms pair_eq_full
#print axioms primitive_eq_global_moment
#print axioms compact_test_bounds
#print axioms affine_test_representation
end HBL.V7.Env19Affine
