import HBL.V7.Original50Continuous
import HBL.V7.Original50Bubble
import HBL.V7.Original50Path
import HBL.V7.Original50Terminal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import HBL.V7.Original14Corrected
import HBL.V7.Original41Spatial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus





/-! A complete space of continuous paths on a closed half-line. Only the
positive weight is inverted, and functions prior to S are never tested. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item49

abbrev Paths (E : Type*) [NormedAddCommGroup E] (S : ℝ) :=
  BoundedContinuousFunction (Ici S) E

namespace Paths
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S m : ℝ}

def ev (S m t : ℝ) : Paths E S →L[ℝ] E :=
  (t^m)⁻¹ • BoundedContinuousFunction.evalCLM ℝ (⟨max S t,le_max_left S t⟩ : Ici S)

theorem point (x : Paths E S) {t : ℝ} (ht : S ≤ t) :
    ev S m t x = (t^m)⁻¹ • x ⟨t,ht⟩ := by
  change (t^m)⁻¹ • x ⟨max S t,_⟩ = _
  rw [show (⟨max S t,le_max_left S t⟩ : Ici S) = ⟨t,ht⟩ from Subtype.ext (max_eq_right ht)]

theorem norm_eq (hS : 0 < S) (x : Paths E S) {t : ℝ} (ht : S ≤ t) :
    t^m * ‖ev S m t x‖ = ‖x ⟨t,ht⟩‖ := by
  have h := Real.rpow_pos_of_pos (hS.trans_le ht) m
  rw [point x ht,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
    ← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

theorem upper (hS : 0 < S) (t : ℝ) (ht : S ≤ t) (x : Paths E S) :
    t^m * ‖ev S m t x‖ ≤ ‖x‖ := by
  rw [norm_eq hS x ht]
  exact x.norm_coe_le_norm _

theorem lower (hS : 0 < S) (x : Paths E S) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ t ≥ S, t^m * ‖ev S m t x‖ ≤ K) : ‖x‖ ≤ K := by
  apply (BoundedContinuousFunction.norm_le hK).mpr
  intro t
  exact (norm_eq (m := m) hS x t.property).symm.le.trans (h _ t.property)

theorem cont (hS : 0 < S) (x : Paths E S) :
    ContinuousOn (fun t => ev S m t x) (Ici S) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h : Continuous (fun t : Ici S => (t:ℝ)^m) :=
    continuous_subtype_val.rpow_const (fun t => Or.inl (hS.trans_le t.property).ne')
  have h' := h.inv₀ (fun t => (Real.rpow_pos_of_pos (hS.trans_le t.property) m).ne')
  exact (h'.smul x.continuous).congr (fun t => (point x t.property).symm)

theorem realize (hS : 0 < S) (f : ℝ → E) (hc : ContinuousOn f (Ici S))
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ S, t^m * ‖f t‖ ≤ K) :
    ∃ x : Paths E S, ∀ t ≥ S, ev S m t x = f t := by
  obtain ⟨K,_,h⟩ := hb
  let g := fun t : Ici S => (t:ℝ)^m • f t
  have hp : Continuous (fun t : Ici S => (t:ℝ)^m) :=
    continuous_subtype_val.rpow_const (fun t => Or.inl (hS.trans_le t.property).ne')
  have hg : Continuous g := hp.smul (continuousOn_iff_continuous_domRestrict.mp hc)
  have hn (t : Ici S) : ‖g t‖ ≤ K := by
    have ht := Real.rpow_pos_of_pos (hS.trans_le t.property) m
    unfold g
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact h t t.property
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hg K hn,?_⟩
  intro t ht
  rw [point _ ht]
  change (t^m)⁻¹ • (t^m • f t) = f t
  exact inv_smul_smul₀ (Real.rpow_pos_of_pos (hS.trans_le ht) m).ne' _

#print axioms point
#print axioms norm_eq
#print axioms upper
#print axioms lower
#print axioms cont
#print axioms realize
end Paths
end HBL.V7.Item50

end





/-! Moving Duhamel integrals on the common continuous forcing class.
One integrable power controls both branches uniformly in the evaluation
time. Continuity across the diagonal is not required. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace HBL.V7.Item50
open Item49
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S m μ e C B : ℝ}

/-- Continuity in the target time on each time triangle. In the source
time it suffices to assume continuity on fixed vectors. -/
structure FlowCont (A : Split E S m μ e C) : Prop where
  u : ∀ t ≥ S, ∀ x, ContinuousOn (fun s => A.U s t x) (Icc S t)
  v : ∀ t ≥ S, ∀ x, ContinuousOn (fun s => A.V s t x) (Ici t)
  srcU : ∀ s ≥ S, ∀ x, ContinuousOn (fun t => A.U s t x) (Ici s)
  srcV : ∀ s ≥ S, ∀ x, ContinuousOn (fun t => A.V s t x) (Icc S s)

namespace FlowCont
variable {A : Split E S m μ e C} {f : ℝ → E}

theorem action {J : Set ℝ} (P : ℝ → E →L[ℝ] E) (M : ℝ → ℝ)
    (h : ∀ x, ContinuousOn (fun t => P t x) J)
    (hm : ContinuousOn M J)
    (hb : ∀ t ∈ J, ∀ x, ‖P t x‖ ≤ M t * ‖x‖)
    (hf : ContinuousOn f J) : ContinuousOn (fun t => P t (f t)) J := by
  intro t ht
  have hh : Tendsto (fun s => P s (f s - f t)) (𝓝[J] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu : Tendsto (fun s => M s * ‖f s - f t‖) (𝓝[J] t) (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using
        (hm t ht).tendsto.mul ((hf t ht).tendsto.sub_const (f t)).norm
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
    filter_upwards [self_mem_nhdsWithin] with s hs using hb s hs _
  exact (show Tendsto (fun s => P s (f s)) (𝓝[J] t) (𝓝 (P t (f t))) by
    simpa only [map_sub,sub_add_cancel,zero_add] using hh.add ((h (f t)) t ht).tendsto)

theorem meas (h : FlowCont A) (hf : Ct S m f) : A.Meas f := by
  intro s hs
  have hu : ContinuousOn (fun t => A.U s t (f t)) (Ici s) :=
    action (A.U s) (fun t => C*(t/s)^μ) (h.srcU s hs)
      (continuousOn_const.mul ((continuousOn_id.div_const s).rpow_const
        (fun _ _ => Or.inr A.hμ))) (A.terminal s hs) (hf.1.mono (Ici_subset_Ici.mpr hs))
  have hv : ContinuousOn (fun t => A.V s t (f t)) (Icc S s) :=
    action (A.V s) (fun t => C*Real.exp (-e*(s-t))) (h.srcV s hs)
      (by fun_prop) (fun t ht => A.stable t ht.1 s ht.2)
      (hf.1.mono (fun _ ht => ht.1))
  exact ⟨(hu.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi,
    (hv.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc⟩

def right (A : Split E S m μ e C) (f : ℝ → E) (s : ℝ) :=
  (Ioi s).indicator (fun t => A.U s t (f t))
def left (A : Split E S m μ e C) (f : ℝ → E) (s : ℝ) :=
  (Ioc S s).indicator (fun t => A.V s t (f t))
def power (S μ m C B : ℝ) :=
  (Ioi S).indicator (fun t => C*B/S^μ*t^(μ-m-1))

theorem majorant (A : Split E S m μ e C) (hb : 0 ≤ B) (hf : Bound S m f B)
    {s : ℝ} (hs : S ≤ s) (t : ℝ) :
    ‖right A f s t‖ ≤ power S μ m C B t ∧ ‖left A f s t‖ ≤ power S μ m C B t := by
  unfold right left power
  by_cases ht : S < t
  · have hp := A.hS.trans ht
    have hts : 1 ≤ t/S := (one_le_div A.hS).mpr ht.le
    have h1 := Real.one_le_rpow hts A.hμ
    have ha := A.hS.trans_le hs
    have hs' := A.hS
    have hC := A.hc
    rw [indicator_of_mem (show t ∈ Ioi S from ht)]
    constructor
    · by_cases hst : s < t
      · rw [indicator_of_mem (show t ∈ Ioi s from hst)]
        refine kernel_row A.hS hp A.hc (f t) _ ?_ (hf t ht.le)
        apply (A.terminal s hs t hst.le _).trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg hp.le ha.le)
              (div_le_div_of_nonneg_left hp.le A.hS hs) A.hμ) hC)
          (norm_nonneg _)
      · rw [indicator_of_notMem (show t ∉ Ioi s from hst),norm_zero]
        positivity
    · by_cases hts' : t ≤ s
      · rw [indicator_of_mem (show t ∈ Ioc S s from ⟨ht,hts'⟩)]
        refine kernel_row A.hS hp A.hc (f t) _ ?_ (hf t ht.le)
        have he : Real.exp (-e*(s-t)) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr A.he.le) (sub_nonneg.mpr hts'))
        exact (A.stable t ht.le s hts' _).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he.trans h1) hC)
            (norm_nonneg _))
      · rw [indicator_of_notMem (show t ∉ Ioc S s from fun h => hts' h.2),norm_zero]
        positivity
  · rw [indicator_of_notMem (show t ∉ Ioi S from ht),
      indicator_of_notMem (show t ∉ Ioi s from fun h => ht (lt_of_le_of_lt hs h)),
      indicator_of_notMem (show t ∉ Ioc S s from fun h => ht h.1), norm_zero]
    exact ⟨le_rfl,le_rfl⟩

theorem point (h : FlowCont A) (f : ℝ → E) {s : ℝ} (hs : S ≤ s) {t : ℝ}
    (hne : t ≠ s) :
    Tendsto (fun r => right A f r t) (𝓝[Ici S] s) (𝓝 (right A f s t)) ∧
    Tendsto (fun r => left A f r t) (𝓝[Ici S] s) (𝓝 (left A f s t)) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[Ici S] s) (𝓝 s) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  unfold left right
  rcases lt_or_gt_of_ne hne with ht | ht
  · have he : ∀ᶠ r in 𝓝[Ici S] s, t < r := hi.eventually (lt_mem_nhds ht)
    rw [indicator_of_notMem (show t ∉ Ioi s from not_lt.mpr ht.le)]
    refine ⟨tendsto_const_nhds.congr' (he.mono (fun r hr =>
      (indicator_of_notMem (show t ∉ Ioi r from not_lt.mpr hr.le) _).symm)),?_⟩
    by_cases hS : S < t
    · rw [indicator_of_mem (show t ∈ Ioc S s from ⟨hS,ht.le⟩)]
      have hr : Tendsto (fun r : ℝ => r) (𝓝[Ici S] s) (𝓝[Ici t] s) :=
        tendsto_nhdsWithin_iff.mpr ⟨hi,he.mono fun _ k => k.le⟩
      exact (((h.v t hS.le (f t)) s ht.le).tendsto.comp hr).congr'
        (he.mono fun r k => (indicator_of_mem (show t ∈ Ioc S r from ⟨hS,k.le⟩) _).symm)
    · rw [indicator_of_notMem (show t ∉ Ioc S s from fun k => hS k.1)]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun r =>
        (indicator_of_notMem (show t ∉ Ioc S r from fun k => hS k.1) _).symm)
  · have he : ∀ᶠ r in 𝓝[Ici S] s, r < t := hi.eventually (gt_mem_nhds ht)
    rw [indicator_of_mem (show t ∈ Ioi s from ht),
        indicator_of_notMem (show t ∉ Ioc S s from fun k => not_le.mpr ht k.2)]
    have hr : Tendsto (fun r : ℝ => r) (𝓝[Ici S] s) (𝓝[Icc S t] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hi,?_⟩
      filter_upwards [self_mem_nhdsWithin,he] with r h0 h1 using ⟨h0,h1.le⟩
    refine ⟨(((h.u t (hs.trans ht.le) (f t)) s ⟨hs,ht.le⟩).tendsto.comp hr).congr' ?_,
      tendsto_const_nhds.congr' ?_⟩
    · exact he.mono fun r k => (indicator_of_mem (show t ∈ Ioi r from k)
        (fun y => A.U r y (f y))).symm
    · exact he.mono fun r k => (indicator_of_notMem
        (show t ∉ Ioc S r from fun j => not_le.mpr k j.2) _).symm

theorem cont (h : FlowCont A) (hf : Ct S m f) : ContinuousOn (A.D f) (Ici S) := by
  intro s hs
  have hm := h.meas hf
  obtain ⟨B,hb,hf'⟩ := hf.2
  have hi : Integrable (power S μ m C B) volume := by
    unfold power
    apply (integrable_indicator_iff measurableSet_Ioi).2
    exact (integrableOn_Ioi_rpow_of_lt (show μ-m-1 < -1 by linarith [A.hm]) A.hS).const_mul _
  have hh : ∀ᶠ r in 𝓝[Ici S] s, S ≤ r := self_mem_nhdsWithin
  have ht := Measure.ae_ne (volume : Measure ℝ) s
  have hu := tendsto_integral_filter_of_dominated_convergence
    (F := right A f) (f := right A f s) (l := 𝓝[Ici S] s) (power S μ m C B)
    (hh.mono fun r k => (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr (hm r k).1)
    (hh.mono fun _ k => Eventually.of_forall fun t => (majorant A hb hf' k t).1)
    hi (ht.mono fun _ k => (h.point f hs k).1)
  have hv := tendsto_integral_filter_of_dominated_convergence
    (F := left A f) (f := left A f s) (l := 𝓝[Ici S] s) (power S μ m C B)
    (hh.mono fun r k => (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr (hm r k).2)
    (hh.mono fun _ k => Eventually.of_forall fun t => (majorant A hb hf' k t).2)
    hi (ht.mono fun _ k => (h.point f hs k).2)
  unfold ContinuousWithinAt Split.D
  simpa only [left,right,integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioi] using hv.sub hu

#print axioms action
#print axioms meas
#print axioms majorant
#print axioms point
#print axioms cont
end FlowCont
end HBL.V7.Item50

end






/-! Projected finite-interval Duhamel laws and recovery of the source
from a normalized path. The two endpoint values are computed by one-sided
FTC on compact intervals, without differentiating the unbounded generator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace HBL.V7.Item50
open Item49
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S m μ e C : ℝ}

/-- The exterior transport includes no input rotation. Only the kernels
of the integral equation include the source map, e.g. multiplication by -i. -/
structure Transports (A : Split E S m μ e C) where
  V' : ℝ → ℝ → E →L[ℝ] E
  U' : ℝ → ℝ → E →L[ℝ] E
  vv : ∀ r s t, S ≤ t → t ≤ s → s ≤ r → ∀ x, V' r s (A.V s t x) = A.V r t x
  uu : ∀ r s t, S ≤ r → r ≤ s → s ≤ t → ∀ x, U' r s (A.U s t x) = A.U r t x
  vu : ∀ r s t, S ≤ s → s ≤ r → s ≤ t → ∀ x, V' r s (A.U s t x) = 0
  uv : ∀ r s t, S ≤ r → r ≤ s → S ≤ t → t ≤ s → ∀ x, U' r s (A.V s t x) = 0

structure FlowLaw (A : Split E S m μ e C) : Prop where
  total : ∀ r > S, Function.Injective (fun x => A.V r r x + A.U r r x)
  kernels : Nonempty (Transports A)

namespace Transports
variable [CompleteSpace E] {A : Split E S m μ e C} {f g : ℝ → E} {r s : ℝ}

theorem stable (h : Transports A) (hc : FlowCont A) (hf : Ct S m f)
    (hs : S ≤ s) (hr : s ≤ r) :
    h.V' r s (A.D f s) = ∫ t in S..s, A.V r t (f t) := by
  obtain ⟨B,hb,hb'⟩ := hf.2
  obtain ⟨hu,hv,_⟩ := A.diagonal (hc.meas hf) hb hb' hs
  have hv' : (∫ t in Ioc S s, h.V' r s (A.V s t (f t))) =
      ∫ t in Ioc S s, A.V r t (f t) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => h.vv r s t ht.1.le ht.2 hr _
  have hu' : (∫ t in Ioi s, h.V' r s (A.U s t (f t))) =
      ∫ _ : ℝ in Ioi s, (0 : E) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => h.vu r s t hs hr (le_of_lt ht) _
  rw [Split.D,map_sub,← (h.V' r s).integral_comp_comm hv,
    ← (h.V' r s).integral_comp_comm hu,hv',hu',integral_zero,sub_zero,
    intervalIntegral.integral_of_le hs]

theorem terminal (h : Transports A) (hc : FlowCont A) (hf : Ct S m f)
    (hr : S ≤ r) (hs : r ≤ s) :
    h.U' r s (A.D f s) = -(∫ t in Ioi s, A.U r t (f t)) := by
  obtain ⟨B,hb,hb'⟩ := hf.2
  obtain ⟨hu,hv,_⟩ := A.diagonal (hc.meas hf) hb hb' (hr.trans hs)
  have hv' : (∫ t in Ioc S s, h.U' r s (A.V s t (f t))) =
      ∫ _ : ℝ in Ioc S s, (0 : E) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => h.uv r s t hr hs ht.1.le ht.2 _
  have hu' : (∫ t in Ioi s, h.U' r s (A.U s t (f t))) =
      ∫ t in Ioi s, A.U r t (f t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => h.uu r s t hr hs (le_of_lt ht) _
  rw [Split.D,map_sub,← (h.U' r s).integral_comp_comm hv,
    ← (h.U' r s).integral_comp_comm hu,hv',hu',integral_zero,zero_sub]

theorem future_interval (h : Transports A) (hc : FlowCont A) (hf : Ct S m f)
    (hr : S ≤ r) (hs : r ≤ s) :
    (∫ t in r..s, A.U r t (f t)) = h.U' r s (A.D f s) - h.U' r r (A.D f r) := by
  obtain ⟨B,hb,hb'⟩ := hf.2
  have hu := (A.diagonal (hc.meas hf) hb hb' hr).1
  rw [h.terminal hc hf hr hs,h.terminal hc hf hr le_rfl,
    ← intervalIntegral.integral_interval_add_Ioi hu
      (hu.mono_set (show Ioi s ⊆ Ioi r from fun _ ht => lt_of_le_of_lt hs ht))]
  abel

theorem recover {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (heq : ∀ t ∈ Icc a b, (∫ u in a..t, f u) = ∫ u in a..t, g u) : f x = g x := by
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  have hd (v : ℝ → E) (hv : ContinuousOn v (Icc a b)) :
      derivWithin (fun t => ∫ u in a..t, v u) (Icc a b) x = v x := by
    apply intervalIntegral.derivWithin_integral_right
      ((hv.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
      (hv.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hv x hx)
      (uniqueDiffOn_Icc hab x hx)
  rw [← hd f hf,← hd g hg]
  exact derivWithin_congr (fun t ht => heq t ht) (heq x hx)

#print axioms stable
#print axioms terminal
#print axioms future_interval
#print axioms recover
end Transports

namespace FlowLaw
open Transports
variable [CompleteSpace E] {A : Split E S m μ e C} {f g : ℝ → E}

theorem injective (h : FlowLaw A) (hc : FlowCont A) (hf : Ct S m f) (hg : Ct S m g)
    (heq : EqOn (A.D f) (A.D g) (Ici S)) : EqOn f g (Ici S) := by
  refine Set.EqOn.of_subset_closure (s := Ioi S) ?_ hf.1 hg.1 Ioi_subset_Ici_self
    (by rw [closure_Ioi])
  obtain ⟨k⟩ := h.kernels
  intro r hr
  have hr' : S < r := hr
  have hv (w : ℝ → E) (hw : Ct S m w) : ContinuousOn (fun t => A.V r t (w t)) (Icc S r) :=
    FlowCont.action (A.V r) (fun t => C*Real.exp (-e*(r-t))) (hc.srcV r hr'.le)
      (by fun_prop) (fun t ht => A.stable t ht.1 r ht.2)
      (hw.1.mono (fun _ ht => ht.1))
  have hu (w : ℝ → E) (hw : Ct S m w) : ContinuousOn (fun t => A.U r t (w t)) (Icc r (r+1)) :=
    FlowCont.action (A.U r) (fun t => C*(t/r)^μ)
      (fun x => (hc.srcU r hr'.le x).mono (fun _ ht => ht.1))
      (continuousOn_const.mul ((continuousOn_id.div_const r).rpow_const
        (fun _ _ => Or.inr A.hμ))) (fun t ht => A.terminal r hr'.le t ht.1)
      (hw.1.mono (fun _ ht => hr'.le.trans ht.1))
  have ev : A.V r r (f r) = A.V r r (g r) := by
    refine recover hr' (right_mem_Icc.mpr hr'.le) (hv f hf) (hv g hg) ?_
    intro t ht
    rw [← k.stable hc hf ht.1 ht.2,← k.stable hc hg ht.1 ht.2,heq ht.1]
  have ep : r < r+1 := by linarith
  have eu : A.U r r (f r) = A.U r r (g r) := by
    refine recover ep (left_mem_Icc.mpr ep.le) (hu f hf) (hu g hg) ?_
    intro t ht
    rw [k.future_interval hc hf hr'.le ht.1,k.future_interval hc hg hr'.le ht.1,
      heq (hr'.le.trans ht.1),heq hr'.le]
  exact h.total r hr' (congrArg₂ (· + ·) ev eu)

#print axioms injective
end FlowLaw
end HBL.V7.Item50

end





/-! The field, derivatives and integral in the nonlinear remainder equation
give the actual physical Hartree equation by means of item 14. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology
namespace HBL.V7.Item50PDE
open Item14

variable {E D P X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

def path (M : Item41.Spatial E D P) (V : ℝ → E) : Flow := fun s => M.field (V s)

def corrected (M : Item41.Spatial E D P) (V : ℝ → E) (ev : ℝ → X →L[ℝ] E)
    (x : X) : Flow := path M (fun s => V s + ev s x)

def physical (T ν γ : ℝ) (M : Item41.Spatial E D P) (V : ℝ → E)
    (ev : ℝ → X →L[ℝ] E) (x : X) : Flow :=
  lift T ν γ (corrected M V ev x)

def free (ν γ : ℝ) (q : Flow) (s : ℝ) (y : Item14.X) : ℂ :=
  Complex.I * deriv (fun t => q t y) s + Laplacian.laplacian (q s) y +
    Complex.I * ((beta ν / s : ℝ) : ℂ) * dil (q s) y +
    ((omega ν γ / s : ℝ) : ℂ) * q s y

def Regular (q : Flow) (s : ℝ) := (∀ y, JointRegular q s y) ∧ ContDiff ℝ 2 (q s)

/-- Regularity and separate identifications of the known error and the
linear evolution. There is no assumption on the corrected residual. -/
structure Fits (ν γ S : ℝ) (M : Item41.Spatial E D P) (A : Item41.Factors E D P P)
    (V R : ℝ → E) (ev : ℝ → X →L[ℝ] E) (L : X → ℝ → E) (x : X) : Prop where
  base : ∀ s ≥ S, Regular (path M V) s
  variation : ∀ s ≥ S, Regular (path M (fun t => ev t x)) s
  error : ∀ s ≥ S, ∀ y, M.e y (R s) = normalizedResidual ν γ (path M V) s y
  linear : ∀ s ≥ S, ∀ y, M.e y (L x s) =
    free ν γ (path M (fun t => ev t x)) s y + M.e y (A.linearPart (V s) (ev s x))

theorem free_add (ν γ : ℝ) {u q : Flow} {s : ℝ}
    (hu : Regular u s) (hq : Regular q s) (y : Item14.X) :
    free ν γ (u+q) s y = free ν γ u s y + free ν γ q s y := by
  have ht : deriv (fun t => (u+q) t y) s =
      deriv (fun t => u t y) s + deriv (fun t => q t y) s :=
    ((time_slice_regular u s y (hu.1 y)).hasDerivAt.add
      (time_slice_regular q s y (hq.1 y)).hasDerivAt).deriv
  have hl : Laplacian.laplacian ((u+q) s) y =
      Laplacian.laplacian (u s) y + Laplacian.laplacian (q s) y :=
    hu.2.contDiffAt.laplacian_add hq.2.contDiffAt
  have hd : dil ((u+q) s) y = dil (u s) y + dil (q s) y := by
    have hw := hu.2.differentiable (by norm_num) y
    have hz := hq.2.differentiable (by norm_num) y
    unfold dil
    rw [Pi.add_apply,(hw.hasFDerivAt.add hz.hasFDerivAt).fderiv]
    simp only [Pi.add_apply,add_apply]
    ring
  unfold free
  rw [ht,hl,hd]
  simp only [Pi.add_apply]
  ring

theorem split (ν γ : ℝ) (u : Flow) (s : ℝ) (y : Item14.X) :
    normalizedResidual ν γ u s y = free ν γ u s y + hartree (u s) y := by
  unfold normalizedResidual free physicalResidual
  ring

variable {T ν γ S : ℝ} {M : Item41.Spatial E D P} {A : Item41.Factors E D P P}
    {V R : ℝ → E} {ev : ℝ → X →L[ℝ] E} {L : X → ℝ → E} {x : X}

theorem rows (hA : M.Realizes A) (v : E) (y : Item14.X) :
    Integrable (densityRow (M.field v) y) := by
  have hs (z : Item14.X) : M.d z (A.square v) = ‖M.e z v‖ ^ 2 := by
    rw [Item41.Factors.square,hA.pair,Complex.sq_norm,Complex.normSq_apply]
    rfl
  refine (M.rows (A.square v) (A.square v) y).congr ?_
  filter_upwards with z
  change Item41.physicalHartreeKernel (z-y) * M.d z (A.square v) * M.d z (A.square v) =
    Item41.physicalHartreeKernel (z-y) * ‖M.e z v‖^4
  rw [hs]
  ring

theorem nonlinear (hA : M.Realizes A) (v : E) (y : Item14.X) :
    hartree (M.field v) y = M.e y (A.N v) :=
  congrFun (Item41.Spatial.physical_nonlinearity hA v).symm y

theorem linear_part (hA : M.Realizes A) (v q : E) (y : Item14.X) :
    HasDerivAt (fun t : ℝ => hartree (M.field (v+t • q)) y)
      (M.e y (A.linearPart v q)) 0 :=
  Item41.Spatial.derivative_agrees hA v q y

theorem path_add (M : Item41.Spatial E D P) (V : ℝ → E) (ev : ℝ → X →L[ℝ] E)
    (x : X) : corrected M V ev x = path M V + path M (fun t => ev t x) := by
  funext s y
  exact (M.e y).map_add (V s) (ev s x)

theorem admissible (hA : M.Realizes A) (hf : Fits ν γ S M A V R ev L x)
    (s : ℝ) (hs : S ≤ s) : AdmissibleAt (corrected M V ev x) s := by
  have hv := hf.base s hs
  have hq := hf.variation s hs
  refine ⟨?_,?_,rows hA (V s + ev s x)⟩
  · rw [path_add]
    intro y
    exact (hv.1 y).add (hq.1 y)
  · rw [path_add]
    exact hv.2.add hq.2

theorem residual (hA : M.Realizes A) (hf : Fits ν γ S M A V R ev L x)
    (s : ℝ) (hs : S ≤ s) (y : Item14.X) :
    normalizedResidual ν γ (corrected M V ev x) s y =
      M.e y (R s + L x s + A.Q (V s) (ev s x)) := by
  have hd : free ν γ (corrected M V ev x) s y =
      free ν γ (path M V) s y + free ν γ (path M (fun t => ev t x)) s y := by
    rw [path_add,free_add ν γ (hf.base s hs) (hf.variation s hs)]
  have hn : hartree (corrected M V ev x s) y = M.e y (A.N (V s + ev s x)) :=
    nonlinear hA _ y
  have hb : hartree (path M V s) y = M.e y (A.N (V s)) := nonlinear hA _ y
  rw [split,hd,hn,map_add,map_add,hf.error s hs y,hf.linear s hs y,split,hb,
    Item41.Factors.Q,map_sub,map_sub]
  ring

theorem to_physical (hν : 1 < ν) (hS : ∀ t ∈ Ico 0 T, S ≤ Item47.clock T ν t)
    (hA : M.Realizes A) (hf : Fits ν γ S M A V R ev L x)
    (he : ∀ s ≥ S, R s + L x s + A.Q (V s) (ev s x) = 0) :
    ∀ t ∈ Ico 0 T, AdmissibleAt (physical T ν γ M V ev x) t ∧
      ∀ y, physicalResidual (physical T ν γ M V ev x) t y = 0 := by
  obtain ⟨hi,hr⟩ := time_interval_iff T ν γ (corrected M V ev x) hν
    (fun t ht => admissible hA hf _ (hS t ht))
  have hzero : ∀ s ∈ clock T ν '' Ico 0 T, ∀ y,
      normalizedResidual ν γ (corrected M V ev x) s y = 0 := by
    rintro _ ⟨t,ht,rfl⟩ y
    change normalizedResidual ν γ (corrected M V ev x) (Item47.clock T ν t) y = 0
    rw [residual hA hf _ (hS t ht),he _ (hS t ht),map_zero]
  intro t ht
  let v := corrected M V ev x
  have ha : AdmissibleAt v (clock T ν t) := admissible hA hf _ (hS t ht)
  obtain ⟨hl,_,hs',hl',hg'⟩ := clock_jets T ν γ t hν ht.2
  refine ⟨⟨?_,?_,hi t ht⟩,hr.mpr hzero t ht⟩
  · intro y
    have hp := phase_jet (angle T γ) t _ hg'
    have hf := (hp.mul (hl'.sqrt hl.ne').ofReal_comp).differentiableAt
    have h1 : DifferentiableAt ℝ (fun z : ℝ × Item14.X => z.1) (t,y) := differentiableAt_fst
    have h2 : DifferentiableAt ℝ (fun z : ℝ × Item14.X => z.2) (t,y) := differentiableAt_snd
    have hc := (hs'.differentiableAt.comp (t,y) h1).prodMk
      ((hl'.differentiableAt.comp (t,y) h1).smul h2)
    let φ := fun z : ℝ × Item14.X => (clock T ν z.1, scale T ν z.1 • z.2)
    have hv : DifferentiableAt ℝ (fun z : ℝ × Item14.X => v z.1 z.2) (φ (t,y)) :=
      ha.1 (scale T ν t • y)
    have hφ : DifferentiableAt ℝ φ (t,y) := hc
    exact (hf.comp (t,y) h1).mul (hv.comp (t,y) hφ)
  · let D₀ : Item14.X →L[ℝ] Item14.X := scale T ν t • ContinuousLinearMap.id ℝ Item14.X
    let a := phase (angle T γ t) * (Real.sqrt (scale T ν t) : ℂ)
    change ContDiff ℝ 2 (fun y => a * (v (clock T ν t) ∘ D₀) y)
    exact contDiff_const.mul (ha.2.1.comp D₀.contDiff)

theorem wave_eq (v : Flow) (T ν γ t : ℝ) (hν : 1 < ν) (ht : t < T) :
    lift T ν γ v t = Item50Terminal.wave (v (Item47.clock T ν t))
      (Item50Terminal.freq T ν t) (γ*Real.log (T-t)) := by
  funext y
  unfold Item50Terminal.freq
  rw [Item47.physical_clock hν ht]
  unfold lift scaled Item50Terminal.wave phase angle
  rw [smul_eq_mul,Complex.real_smul,mul_comm Complex.I,← mul_assoc]
  rfl

#print axioms free_add
#print axioms rows
#print axioms nonlinear
#print axioms linear_part
#print axioms admissible
#print axioms residual
#print axioms to_physical
#print axioms wave_eq
end HBL.V7.Item50PDE

end




/-! Transport a correction in the weighted path space to a physical
gradient with no scaling loss. The two gradients use the same lift. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50PDE
open Item14 Item50Terminal
open Item50Energy (H)

theorem grad_add (f g : Item14.Field) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (y : Item14.X) :
    grad (f+g) y = grad f y + grad g y := by
  ext i
  change fderiv ℝ (f+g) y (EuclideanSpace.basisFun (Fin 3) ℝ i) =
    fderiv ℝ f y (EuclideanSpace.basisFun (Fin 3) ℝ i) +
    fderiv ℝ g y (EuclideanSpace.basisFun (Fin 3) ℝ i)
  rw [((hf y).hasFDerivAt.add (hg y).hasFDerivAt).fderiv]
  rfl

theorem wave_grad_add (f g : Item14.Field) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (k θ : ℝ) (y : Item14.X) :
    grad (wave (f+g) k θ) y = grad (wave f k θ) y + grad (wave g k θ) y := by
  rw [chain _ (hf.add hg),grad_add _ _ hf hg,chain f hf,chain g hg]
  simp only [smul_add]

theorem wave_isometry (f : Item14.Field) (hf : Differentiable ℝ f) (v : H)
    (hv : ∀ᵐ y, v y = grad f y) (k θ : ℝ) (hk : 0 < k) :
    ∃ u : H, (∀ᵐ y, u y = grad (wave f k θ) y) ∧ ‖u‖ = ‖v‖ := by
  have hm := scaled_mem f hf v hv θ hk
  let u : H := hm.toLp _
  have hu : ∀ᵐ y, u y = grad (wave f k θ) y := hm.coeFn_toLp
  refine ⟨u,hu,?_⟩
  have hd := density f hf k θ hk v u hv hu
  have h := Item50Mass.weighted (inv_pos.mpr hk) (B := u) (W := v)
    (by simpa only [inv_inv] using hd) (fun _ => 1)
  simp only [one_mul,Item50Mass.square] at h
  nlinarith [norm_nonneg u,norm_nonneg v]

variable {E D P X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T ν γ S m : ℝ} {M : Item41.Spatial E D P} {A : Item41.Factors E D P P}
    {V R : ℝ → E} {ev : ℝ → X →L[ℝ] E} {L : X → ℝ → E} {x : X}

theorem physical_grad_add (hν : 1 < ν)
    (hc : ∀ t ∈ Ico 0 T, S ≤ Item47.clock T ν t)
    (hf : Fits ν γ S M A V R ev L x) (t : ℝ) (ht : t ∈ Ico 0 T)
    (y : Item14.X) :
    grad (physical T ν γ M V ev x t) y =
      grad (lift T ν γ (path M V) t) y +
        grad (lift T ν γ (path M (fun s => ev s x)) t) y := by
  have h1 := (hf.base _ (hc t ht)).2.differentiable (by norm_num)
  have h2 := (hf.variation _ (hc t ht)).2.differentiable (by norm_num)
  rw [physical, path_add, wave_eq _ _ _ _ _ hν ht.2,
    wave_eq (path M V) _ _ _ _ hν ht.2,
    wave_eq (path M (fun s => ev s x)) _ _ _ _ hν ht.2]
  exact wave_grad_add _ _ h1 h2 _ _ y

theorem realized_correction (hν : 1 < ν)
    (hc : ∀ t ∈ Ico 0 T, S ≤ Item47.clock T ν t)
    (hf : Fits ν γ S M A V R ev L x)
    (W : E →L[ℝ] H) (hw : ∀ a : E, ∀ᵐ y, W a y = grad (M.field a) y) :
    ∃ c : ℝ → H, ∀ t ∈ Ico 0 T,
      (∀ᵐ y, c t y = grad (lift T ν γ (path M (fun s => ev s x)) t) y) ∧
      ‖c t‖ = ‖W (ev (Item47.clock T ν t) x)‖ := by
  have each (t : ℝ) : ∃ v : H, t ∈ Ico 0 T →
      (∀ᵐ y, v y = grad (lift T ν γ (path M (fun s => ev s x)) t) y) ∧
      ‖v‖ = ‖W (ev (Item47.clock T ν t) x)‖ := by
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨ha,hk⟩ := scale_formula hν ht.2
      have hp : 0 < freq T ν t := hk.symm ▸ inv_pos.mpr ha
      have hq := (hf.variation _ (hc t ht)).2.differentiable (by norm_num)
      obtain ⟨u,h1,h2⟩ := wave_isometry _ hq _ (hw (ev (Item47.clock T ν t) x))
        _ (γ*Real.log (T-t)) hp
      refine ⟨u,fun _ => ⟨?_,h2⟩⟩
      rw [wave_eq _ _ _ _ _ hν ht.2]
      exact h1
    · exact ⟨0,fun h => (ht h).elim⟩
  choose c h using each
  exact ⟨c,h⟩

theorem return_gradient (hT : 0 < T) (hν : 1 < ν) (hm : 0 < m) (hS : 1 ≤ S)
    (hc : ∀ t ∈ Ico 0 T, S ≤ Item47.clock T ν t)
    (hf : Fits ν γ S M A V R ev L x)
    (he : ∀ s ≥ S, s^m * ‖ev s x‖ ≤ ‖x‖)
    (W : E →L[ℝ] H) (hw : ∀ a : E, ∀ᵐ y, W a y = grad (M.field a) y)
    (base B : ℝ → H) (g : H)
    (hb : ∀ t ∈ Ico 0 T, ∀ᵐ y, base t y = grad (lift T ν γ (path M V) t) y)
    (hg : Tendsto (fun t => base t - B t) (𝓝[<] T) (𝓝 g)) :
    ∃ U : ℝ → H, (∀ t ∈ Ico 0 T, ∀ᵐ y, U t y = grad (physical T ν γ M V ev x t) y) ∧
      (∀ t ∈ Ico 0 T, ‖U t - B t‖ ≤ ‖base t - B t‖ + ‖W‖ * ‖x‖) ∧
      Tendsto (fun t => U t - B t) (𝓝[<] T) (𝓝 g) := by
  obtain ⟨c,hd⟩ := realized_correction hν hc hf W hw
  have cweight (t : ℝ) (ht : t ∈ Ico 0 T) :
      (Item47.clock T ν t)^m * ‖c t‖ ≤ ‖W‖ * ‖x‖ := by
    have hp := one_pos.trans_le (hS.trans (hc t ht))
    rw [(hd t ht).2]
    apply (mul_le_mul_of_nonneg_left (W.le_opNorm _) (Real.rpow_pos_of_pos hp m).le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he _ (hc t ht)) (norm_nonneg W)
  have hlim : Tendsto c (𝓝[<] T) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hu := ((tendsto_rpow_neg_atTop hm).const_mul (‖W‖*‖x‖)).comp
      (Item47.clock_limit hν T)
    rw [mul_zero] at hu
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
    filter_upwards [self_mem_nhdsWithin,hi.eventually (lt_mem_nhds hT)] with t ht hp
    have h : t ∈ Ico 0 T := ⟨le_of_lt hp,ht⟩
    have hs := one_pos.trans_le (hS.trans (hc t h))
    change ‖c t‖ ≤ ‖W‖*‖x‖*(Item47.clock T ν t)^(-m)
    rw [Real.rpow_neg hs.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hs m),mul_comm]
    exact cweight t h
  refine ⟨fun t => base t + c t,?_,?_,?_⟩
  · intro t ht
    filter_upwards [Lp.coeFn_add (base t) (c t),hb t ht,(hd t ht).1] with y h h1 h2
    rw [h,Pi.add_apply,h1,h2,physical_grad_add hν hc hf t ht]
  · intro t ht
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    have h1 := Real.one_le_rpow (hS.trans (hc t ht)) hm.le
    exact add_le_add le_rfl ((le_mul_of_one_le_left (norm_nonneg _) h1).trans (cweight t ht))
  · simpa only [add_sub_right_comm,add_zero] using hg.add hlim

#print axioms grad_add
#print axioms wave_isometry
#print axioms physical_grad_add
#print axioms realized_correction
#print axioms return_gradient
end HBL.V7.Item50PDE

end




/-! Interaction energy on the physical Cartesian product. The analytic
input HLS is an absolute mixed-row estimate, independent of any solution,
time, bubble or energy difference. -/
noncomputable section
open MeasureTheory
namespace HBL.V7.Item50Potential
open Item50Energy Item50Terminal Item50Bubble

abbrev Field := X → ℂ

def kernel (z : X × X) : ℝ :=
  (3 / Real.pi ^ 2) * (‖z.2-z.1‖ ^ 2)⁻¹

def row (u v : Field) (z : X × X) := kernel z * ‖u z.1‖^4 * ‖v z.2‖^4

def mixed (u w v : Field) (z : X × X) :=
  kernel z * ‖u z.1‖^3 * ‖w z.1‖ * ‖v z.2‖^4

def form (u v : Field) : ℝ := ∫ z, row u v z

def energy (u : Field) (U : H) : ℝ := ‖U‖^2 / 2 - form u u / 8

structure HLS (Q : Field → H → Prop) (C : ℝ) : Prop where
  pos : 0 ≤ C
  bound : ∀ {u w v : Field} {U A V : H}, Q u U → Q w A → Q v V →
    Integrable (mixed u w v) ∧ (∫ z, mixed u w v z) ≤ C*‖U‖^3*‖A‖*‖V‖^4

theorem symmetry (u v : Field) : form u v = form v u := by
  have hs : ∀ z : X × X, row v u z.swap = row u v z := by
    intro z
    unfold row kernel
    simp only [Prod.fst_swap,Prod.snd_swap]
    rw [norm_sub_rev]
    ring
  unfold form
  have h := integral_prod_swap (μ := (volume : Measure X)) (ν := volume) (row v u)
  simp_rw [hs] at h
  exact h

theorem fourth (z w : ℂ) :
    |‖z‖^4-‖w‖^4| ≤ 4*(‖z‖^3+‖w‖^3)*‖z-w‖ := by
  have h : ‖z‖+‖w‖ ≥ 0 := by positivity
  rw [show ‖z‖^4-‖w‖^4 = (‖z‖+‖w‖)*(‖z‖^2+‖w‖^2)*(‖z‖-‖w‖) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ (‖z‖+‖w‖)*(‖z‖^2+‖w‖^2))]
  refine mul_le_mul ?_ (abs_norm_sub_norm_le z w) (abs_nonneg _) (by positivity)
  nlinarith only [mul_nonneg (sq_nonneg (‖z‖-‖w‖)) h,
      show 0 ≤ ‖z‖^3 + ‖w‖^3 by positivity]

theorem row_diff (u w v : Field) (z : X × X) :
    ‖row u v z - row w v z‖ ≤ 4*(mixed u (u-w) v z + mixed w (u-w) v z) := by
  have hp : 0 ≤ kernel z := by unfold kernel; positivity
  unfold row mixed
  rw [Real.norm_eq_abs,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hp,
    abs_of_nonneg (by positivity : 0 ≤ ‖v z.2‖^4),Pi.sub_apply]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fourth _ _) hp) (by positivity)).trans_eq (by ring)

variable {Q : Field → H → Prop} {C : ℝ} {u w v : Field} {U A V : H}

theorem HLS.finite (h : HLS Q C) (hu : Q u U) (hv : Q v V) : Integrable (row u v) := by
  have heq : row u v = mixed u u v := by
    funext z
    unfold row mixed
    ring
  exact heq.symm ▸ (h.bound hu hu hv).1

theorem HLS.first (h : HLS Q C) (hu : Q u U) (hw : Q w A) (hv : Q v V)
    (hd : Q (u-w) (U-A)) :
    |form u v - form w v| ≤ 4*C*(‖U‖^3+‖A‖^3)*‖U-A‖*‖V‖^4 := by
  obtain ⟨h1,b1⟩ := h.bound hu hd hv
  obtain ⟨h2,b2⟩ := h.bound hw hd hv
  unfold form
  rw [← integral_sub (h.finite hu hv) (h.finite hw hv),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h1.add h2).const_mul 4)
    (Filter.Eventually.of_forall (row_diff u w v))).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add h1 h2]
  exact (mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring)

theorem HLS.diag (h : HLS Q C) (hu : Q u U) (hw : Q w A) (hd : Q (u-w) (U-A)) :
    |form u u - form w w| ≤ 4*C*(‖U‖^3+‖A‖^3)*‖U-A‖*(‖U‖^4+‖A‖^4) := by
  refine (abs_sub_le _ (form w u) _).trans ?_
  rw [mul_add]
  refine add_le_add (h.first hu hw hu hd) ?_
  rw [symmetry w u]
  exact h.first hu hw hw hd

#print axioms symmetry
#print axioms fourth
#print axioms row_diff
#print axioms HLS.finite
#print axioms HLS.first
#print axioms HLS.diag
end HBL.V7.Item50Potential

end



/-! Exact critical invariance on the six-dimensional product and a uniform
energy estimate at every scale and phase. Conservation of the energy is
a separate question about the evolution. -/
noncomputable section
open MeasureTheory
namespace HBL.V7.Item50Potential
open Item50Energy Item50Terminal Item50Bubble

theorem phase_fourth (f : Field) {k : ℝ} (hk : 0 < k) (θ : ℝ) (x : X) :
    ‖wave f k θ x‖ ^ 4 = k ^ 2 * ‖f (k • x)‖ ^ 4 := by
  rw [wave,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    show (4 : ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt hk.le]

theorem interaction_scale (f : Field) {k : ℝ} (hk : 0 < k) (θ : ℝ) :
    form (wave f k θ) (wave f k θ) = form f f := by
  have hs : ∀ z : X × X, row (wave f k θ) (wave f k θ) z = k^6 * row f f (k • z) := by
    intro z
    unfold row kernel
    rw [phase_fourth f hk, phase_fourth f hk]
    simp only [Prod.smul_fst,Prod.smul_snd,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos hk,mul_pow,mul_inv]
    field_simp
  unfold form
  simp_rw [hs]
  have hd : Module.finrank ℝ (X × X) = 6 := by rw [Module.finrank_prod]; simp [X]
  let _ : Measure.IsAddHaarMeasure (volume : Measure (X × X)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure X).prod (volume : Measure X)))
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (row f f) k
    (hR := hk.le), hd, smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hk.ne'),one_mul]

theorem invariance {W B : H} (hw : ∀ᵐ x : X, W x = grad ground x)
    {k θ : ℝ} (hk : 0 < k)
    (hb : ∀ᵐ x : X, B x = grad (wave ground k θ) x) :
    ‖B‖ = ‖W‖ ∧ energy (wave ground k θ) B = energy ground W := by
  have hd := density ground profile.1 k θ hk W B hw hb
  have he : ‖B‖^2 = ‖W‖^2 := by
    rw [← Item50Mass.square B,← Item50Mass.square W,integral_congr_ae hd,integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun x => ‖W x‖^2) k (hR := hk.le),
      show Module.finrank ℝ X = 3 by simp [X],smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hk.ne'),one_mul]
  refine ⟨by nlinarith [norm_nonneg B,norm_nonneg W],?_⟩
  rw [energy,energy,interaction_scale _ hk,he]

variable {Q : Field → H → Prop} {C : ℝ}

def constant (C M : ℝ) := M + 2*C*M^7

theorem kinetic (U B : H) {M : ℝ} (hU : ‖U‖ ≤ M) (hB : ‖B‖ ≤ M) :
    |‖U‖^2/2 - ‖B‖^2/2| ≤ M * ‖U-B‖ := by
  rw [← sub_div, sq_sub_sq, abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖U‖+‖B‖),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  calc
    _ ≤ (M+M)*‖U-B‖ := by
      exact mul_le_mul (add_le_add hU hB) (abs_norm_sub_norm_le _ _) (abs_nonneg _)
        (add_nonneg ((norm_nonneg U).trans hU) ((norm_nonneg B).trans hB))
    _ = _ := by ring

theorem difference (h : HLS Q C) {u w : Field} {U B : H} {M : ℝ}
    (hu : Q u U) (hw : Q w B) (hd : Q (u-w) (U-B))
    (hU : ‖U‖ ≤ M) (hB : ‖B‖ ≤ M) :
    |energy u U - energy w B| ≤ constant C M * ‖U-B‖ := by
  have hp := h.pos
  have hm := (norm_nonneg U).trans hU
  have he := h.diag hu hw hd
  have hb : |form u u / 8 - form w w / 8| ≤ 2*C*M^7*‖U-B‖ := by
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
    refine he.trans ?_
    calc
      _ ≤ 4*C*(M^3+M^3)*‖U-B‖*(M^4+M^4) := by gcongr
      _ = _ := by ring
  unfold energy constant
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (kinetic U B hU hB) hb)

theorem small (h : HLS Q C) {W : H} (hw : ∀ᵐ x : X, W x = grad ground x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k θ : ℝ), 0 < k → ∀ (u : Field) (U B : H),
      (∀ᵐ x : X, B x = grad (wave ground k θ) x) →
      Q (wave ground k θ) B → Q u U → Q (u - wave ground k θ) (U - B) →
      ‖U - B‖ ≤ δ → |energy u U - energy ground W| < ε := by
  let M := 1 + ‖W‖
  let K := constant C M
  have hp := h.pos
  have hK : 0 < K := by unfold K constant M; positivity
  refine ⟨min 1 (ε/(K+1)),by positivity,?_⟩
  intro k θ hk u U B hb qb qu qd hx
  obtain ⟨hB,hen⟩ := invariance hw hk hb
  have hU : ‖U‖ ≤ M := by
    have ht := norm_add_le (U-B) B
    rw [sub_add_cancel,hB] at ht
    exact ht.trans (add_le_add (hx.trans (min_le_left _ _)) le_rfl)
  rw [← hen]
  refine (difference h qu qb qd hU (hB.le.trans (le_add_of_nonneg_left zero_le_one))).trans_lt ?_
  have hk' : 0 < K+1 := by positivity
  calc
    _ ≤ K*(ε/(K+1)) := mul_le_mul_of_nonneg_left (hx.trans (min_le_right _ _)) hK.le
    _ < (K+1)*(ε/(K+1)) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ = ε := mul_div_cancel₀ _ hk'.ne'

#print axioms phase_fourth
#print axioms interaction_scale
#print axioms invariance
#print axioms kinetic
#print axioms difference
#print axioms small
end HBL.V7.Item50Potential

end




/-! Recover the diagonal source from the represented Duhamel path. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Classical
namespace HBL.V7.Item50
open Item49 Item46
namespace Paths
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {S m μ e C b : ℝ} {P : ℝ → Op E} {A : Split E S m μ e C}

def Represents (A : Split E S m μ e C) (x : Paths E S) (f : ℝ → E) : Prop :=
  Ct S m f ∧ ∀ s ≥ S, ev S m s x = A.D f s

def readSource (A : Split E S m μ e C) (x : Paths E S) : ℝ → E :=
  if h : ∃ f, Represents A x f then h.choose else 0

theorem recover (hc : FlowCont A) (hl : FlowLaw A)
    {x : Paths E S} {f : ℝ → E} (h : Represents A x f) :
    EqOn (readSource A x) f (Ici S) := by
  have h' : ∃ g, Represents A x g := ⟨f,h⟩
  rw [readSource,dite_eq_left h']
  exact hl.injective hc h'.choose_spec.1 h.1
    (fun t ht => (h'.choose_spec.2 t ht).symm.trans (h.2 t ht))

def concrete (A : Split E S m μ e C) (hc : FlowCont A) (hl : FlowLaw A)
    (hb : 0 ≤ b) (hp : ∀ s ≥ S, ∀ x : E, s*‖P s x‖ ≤ b*‖x‖)
    (hP : ContinuousOn P (Ici S)) :
    Uncoupled (Paths E S) E S m μ e C P where
  toSplit := A
  ev := ev S m
  upper := upper A.hS
  lower := lower A.hS
  admissible := Ct S m
  finite := fun _ h => h.2
  meas := fun _ h => hc.meas h
  L₀ := readSource A
  realize := by
    intro f hf _ hb'
    obtain ⟨x,hx⟩ := realize A.hS _ (hc.cont hf) hb'
    have h := recover hc hl (show Represents A x f from ⟨hf,hx⟩)
    exact ⟨x,fun s hs => ⟨hx s hs,h hs⟩⟩
  closed := fun _ h x => ct_coupling A.hS hb (upper A.hS) hp
    (fun y => hP.clm_apply (cont A.hS y)) h x

#print axioms recover
#print axioms concrete
end Paths
end HBL.V7.Item50

end




/-! From the same residual order and diagonal flow to a weighted path
and the pointwise physical Hartree equation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item46 Item49 Original38 Item35 Item50PDE

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D P Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace Ω]
  {d₀ ν κ θ M H p N μ C q e J L γ : ℝ} {z : Radiation}
  {V₀ : Op E} {K₀ W : ℝ → Op E}

def lin {S m : ℝ} (F : Split E S m μ e C) (U : ℝ → Op E) (x : Paths E S)
    (s : ℝ) := Paths.readSource F x s - U s (Paths.ev S m s x)

/-- Once an uncoupled response has been represented, the analytic input
is required only on that range. The extra unit of time avoids imposing
a two-sided derivative at the endpoint of a closed half-line. -/
def Matched {S m : ℝ} (ν γ : ℝ) (B : Item41.Spatial E D P)
    (A : Item41.Factors E D P P) (F : Split E S m μ e C)
    (U : ℝ → Op E) (V R : ℝ → E) : Prop :=
  ∀ x : Paths E S,
    Paths.Represents F x (fun t => source A (Paths.ev S m) R V x t + U t (Paths.ev S m t x)) →
    Fits ν γ (S+1) B A V R (Paths.ev S m) (lin F U) x

def equation (T : ℝ) (u : Item14.Flow) : Prop :=
  ∀ t ∈ Ico 0 T, Item14.AdmissibleAt u t ∧
    ∀ y, Item14.physicalResidual u t y = 0

theorem construct (A : Item41.Factors E D P P)
    (G : Hessian E Ω d₀ ν κ p z V₀ K₀ W) (Z : Exterior z ν θ M H)
    (hν : 1 < ν) (hk : 0 ≤ κ) (hH : 0 ≤ H) (hq : 0 ≤ q) (hc : 0 < C)
    (he : 0 < e) (hL : 0 ≤ L)
    (hN : 2 < N) (hg : μ+4*C*q < N-1)
    (U : ℝ → Op E) (hU : ∀ᶠ s in atTop, ‖U s‖ ≤ q/s + J*shortSize ν κ z V₀ K₀ W s)
    {R₀ : Item47.Field} (hr : Item45.errorBound R₀ N)
    (B : Item41.Spatial E D P) (hA : B.Realizes A) (γ : ℝ) :
    ∃ m : ℝ, 1 ≤ m ∧ μ < m ∧ m+1 < N ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℝ in atTop, 1 ≤ S ∧ 2*m-μ ≤ e*S ∧
        ∀ F : Split E S m μ e C, FlowCont F → FlowLaw F →
        ContinuousOn U (Ici S) → ∀ V R : ℝ → E,
        (∀ s ≥ S, ‖V s‖ ≤ L) → (∀ s ≥ S, ‖R s‖ ≤ xNorm (R₀ s)) →
        ContinuousOn V (Ici S) → ContinuousOn R (Ici S) →
        Matched ν γ B A F U V R →
        ∃ x : Paths E S, ‖x‖ ≤ ε ∧
          Fits ν γ (S+1) B A V R (Paths.ev S m) (lin F U) x ∧
          (∀ s ≥ S, Paths.ev S m s x =
            F.D (fun t => source A (Paths.ev S m) R V x t + U t (Paths.ev S m t x)) s) ∧
          ∀ T : ℝ, (∀ t ∈ Ico 0 T, S+1 ≤ Item47.clock T ν t) →
            equation T (physical T ν γ B V (Paths.ev S m) x) := by
  obtain ⟨m,b,D₀,h1,hm,h3,_,hb,_,_,ht⟩ :=
    continuous_at_order.{v} A G Z hν hk hH hq hc he hL hN hg U hU hr
  obtain ⟨D₁,hpos,_,hs⟩ := Item47.source_order hr h3
  have hdec : Tendsto (fun S : ℝ => 2*(2*Item49.gain m μ C)*(D₀*S^(m+1-N))) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (sub_pos.mpr h3)
    simpa only [neg_sub,mul_zero] using (h.const_mul D₀).const_mul (2*(2*Item49.gain m μ C))
  refine ⟨m,h1,hm,h3,?_⟩
  intro ε hε
  filter_upwards [ht,eventually_ge_atTop (1:ℝ),hdec.eventually (gt_mem_nhds hε),
    hdec.eventually (gt_mem_nhds one_pos)] with S hS hS1 hrε hr1
  refine ⟨hS1,hS.1,?_⟩
  intro F c law hu V R hv hR vc rc fit
  let Dg := Paths.concrete F c law hb hS.2.1 hu
  obtain ⟨x,⟨hx,hn,hq'⟩,_⟩ := hS.2.2 (Paths E S) Dg V R hv hR vc rc
    (Paths.cont F.hS) (fun _ h => h)
  have hct : Ct S m R := by
    refine ⟨rc,D₁*S^(m+1-N),by positivity,?_⟩
    intro s hss
    exact (mul_le_mul_of_nonneg_left (hR s hss)
      (Real.rpow_pos_of_pos (F.hS.trans_le hss) _).le).trans (hs S hS1 s hss)
  have hxs : ‖x‖ ≤ S^m := (hx.trans (le_of_lt hr1)).trans
    (Real.one_le_rpow hS1 (zero_le_one.trans h1))
  have hsrc := ct_source A F.hS h1 hL hv vc hct (Paths.upper F.hS) x (Paths.cont F.hS x) hxs
  have hsum := ct_coupling F.hS hb (Paths.upper F.hS) hS.2.1
    (fun y => hu.clm_apply (Paths.cont F.hS y)) hsrc x
  have hxfit := fit x ⟨hsum,hn⟩
  exact ⟨x,hx.trans (le_of_lt hrε),hxfit,hn,fun T ht =>
    to_physical hν ht hA hxfit (fun s hs' => hq' s (by linarith))⟩

#print axioms construct
end HBL.V7.Item50

end




/-! Physical conclusion of the correction criterion. The preconditions
below concern an approximate orbit, the linear flow and spatial estimates.
No existence of an exact Hartree orbit is a premise. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item50PDE Item50Energy Item50Terminal Item50Bubble
open Item50Potential (energy HLS)

def Core (T ν γ t : ℝ) := wave ground (freq T ν t) (γ*Real.log (T-t))

def Radial (f : Item14.Field) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → f x = f y

def Gradient (f : Item14.Field) (z : H) := ∀ᵐ x : X, z x = grad f x

def Result (T ν γ ε δ : ℝ) (g : H) : Prop :=
  ∃ (u : Item14.Flow) (U B : ℝ → H) (w : H),
    Gradient ground w ∧ w ≠ 0 ∧ equation T u ∧
    (∀ t ∈ Ico 0 T, Radial (u t) ∧ Gradient (u t) (U t) ∧ Gradient (Core T ν γ t) (B t) ∧
      ‖U t - B t‖ ≤ δ ∧ ‖U t‖ ≤ ‖w‖ + δ ∧ |energy (u t) (U t) - energy ground w| < ε) ∧
    Tendsto (fun t => U t - B t) (𝓝[<] T) (𝓝 g) ∧
    (∀ v : H, ¬ Tendsto U (𝓝[<] T) (𝓝 v)) ∧
    (∀ L : ℝ, T ≤ L → ContinuousOn U (Ico 0 L) → L = T) ∧
    ∀ φ : X → ℝ, Continuous φ → ∀ K : ℝ, (∀ y, |φ y| ≤ K) →
      Tendsto (fun t => ∫ y, φ y * ‖U t y‖^2) (𝓝[<] T)
        (𝓝 (φ 0 * ‖w‖^2 + ∫ y, φ y * ‖g y‖^2))

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T ν γ S m δ ε K : ℝ} {Q : Item14.Field → H → Prop}

structure EnergyDomain (M : Item41.Spatial E D P) (Q : Item14.Field → H → Prop) : Prop where
  radial : ∀ a, Radial (M.field a)
  closed : ∀ (a : E) (k θ : ℝ), 0 < k → ∀ U B : H,
    Gradient (wave (M.field a) k θ) U → Gradient (wave ground k θ) B →
    Q (wave ground k θ) B ∧ Q (wave (M.field a) k θ) U ∧
      Q (wave (M.field a) k θ - wave ground k θ) (U-B)

def Radius (Q : Item14.Field → H → Prop) (ε δ : ℝ) : Prop :=
  ∀ w : H, Gradient ground w → ∀ k θ : ℝ, 0 < k → ∀ (f : Item14.Field) (U B : H),
    Gradient (wave ground k θ) B → Q (wave ground k θ) B → Q f U →
    Q (f - wave ground k θ) (U - B) → ‖U-B‖ ≤ δ → |energy f U - energy ground w| < ε

theorem radius_exists (h : HLS Q K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Radius Q ε δ := by
  obtain ⟨w,_,hw⟩ := profile.2
  obtain ⟨δ,hd,hδ⟩ := Item50Potential.small h hw he
  refine ⟨δ,hd,?_⟩
  intro w' hw'
  have e : w' = w := by
    apply Lp.ext
    unfold Gradient at hw'
    filter_upwards [hw',hw] with y h1 h2
    exact h1.trans h2.symm
  rw [e]
  exact hδ

theorem finish {M : Item41.Spatial E D P} {A : Item41.Factors E D P P}
    {V R : ℝ → E} {L₀ : Paths E S → ℝ → E} {x : Paths E S}
    (hT : 0 < T) (hν : 1 < ν) (hm : 1 ≤ m) (hs : 1 ≤ S)
    (hc : ∀ t ∈ Ico 0 T, S+1 ≤ Item47.clock T ν t)
    (hf : Fits ν γ (S+1) M A V R (Paths.ev S m) L₀ x)
    (heq : equation T (physical T ν γ M V (Paths.ev S m) x))
    (W : E →L[ℝ] H) (hw : ∀ a : E, Gradient (M.field a) (W a))
    (hQ : EnergyDomain M Q) (hd : Radius Q ε δ)
    (base B : ℝ → H) (g : H)
    (hb : ∀ t ∈ Ico 0 T, Gradient (Item14.lift T ν γ (path M V) t) (base t))
    (hB : ∀ t ∈ Ico 0 T, Gradient (Core T ν γ t) (B t))
    (hg : Tendsto (fun t => base t - B t) (𝓝[<] T) (𝓝 g))
    (hbnd : ∀ t ∈ Ico 0 T, ‖base t - B t‖ ≤ δ/2)
    (hx : ‖W‖ * ‖x‖ ≤ δ/2) :
    Result T ν γ ε δ g := by
  have hs0 := one_pos.trans_le hs
  obtain ⟨U,hu,hb',ht⟩ := return_gradient hT hν (one_pos.trans_le hm)
    (by linarith : 1 ≤ S+1) hc hf
    (fun s h => Paths.upper (m := m) hs0 s (by linarith) x) W hw base B g hb hg
  obtain ⟨w,hwn,hwg⟩ := profile.2
  have ht' := terminal (γ := γ) hT hν _ profile.1 w hwn hwg B
    (fun t => U t - B t) g hB ht
  simp only [add_sub_cancel] at ht'
  refine ⟨_,U,B,w,hwg,hwn,heq,?_,ht,ht'.2.1,fun _ hl hj => maximal hT ht'.2.1 hl hj,ht'.2.2⟩
  intro t ht
  have hsmall : ‖U t-B t‖ ≤ δ := (hb' t ht).trans (by linarith [hbnd t ht])
  obtain ⟨ha,hk⟩ := scale_formula hν ht.2
  have hk' : 0 < freq T ν t := hk.symm ▸ inv_pos.mpr ha
  let v := V (Item47.clock T ν t) + Paths.ev S m (Item47.clock T ν t) x
  let θ := γ*Real.log (T-t)
  have eid : physical T ν γ M V (Paths.ev S m) x t = wave (M.field v) (freq T ν t) θ :=
    wave_eq _ _ _ _ _ hν ht.2
  have hu' : Gradient (physical T ν γ M V (Paths.ev S m) x t) (U t) := hu t ht
  rw [eid] at hu' ⊢
  obtain ⟨h1,h2,h3⟩ := hQ.closed v _ θ hk' (U t) (B t) hu' (hB t ht)
  refine ⟨?_,hu',hB t ht,hsmall,(ht'.1 t ht).trans (add_le_add le_rfl hsmall),
    hd w hwg _ θ hk' _ _ _ (hB t ht) h1 h2 h3 hsmall⟩
  intro y z hz
  unfold wave
  rw [hQ.radial v (freq T ν t • y) (freq T ν t • z) (by rw [norm_smul,norm_smul,hz])]

#print axioms radius_exists
#print axioms finish
end HBL.V7.Item50

end



/-! One criterion from approximate data and split evolution to the
physical equation, a uniform energy estimate and concentration.
It remains to supply the approximate family and the analytic inputs. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item46 Item49 Original38 Item35 Item50PDE

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D P Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace Ω]
  {d₀ ν κ θ M H₀ p N μ C q e J L γ : ℝ} {z : Radiation}
  {V₀ : Op E} {K₀ W : ℝ → Op E}

theorem physical_criterion (A : Item41.Factors E D P P)
    (G : Hessian E Ω d₀ ν κ p z V₀ K₀ W) (Z : Exterior z ν θ M H₀)
    (hν : 1 < ν) (hk : 0 ≤ κ) (hH : 0 ≤ H₀) (hq : 0 ≤ q) (hc : 0 < C)
    (he : 0 < e) (hL : 0 ≤ L)
    (hN : 2 < N) (hg : μ+4*C*q < N-1)
    (U : ℝ → Op E) (hU : ∀ᶠ s in atTop, ‖U s‖ ≤ q/s + J*shortSize ν κ z V₀ K₀ W s)
    {R₀ : Item47.Field} (hr : Item45.errorBound R₀ N)
    (B : Item41.Spatial E D P) (hA : B.Realizes A) (γ : ℝ)
    (Wg : E →L[ℝ] Item50Energy.H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    {Q : Item14.Field → Item50Energy.H → Prop} {K : ℝ}
    (hd : EnergyDomain B Q) (hls : Item50Potential.HLS Q K)
    {ε : ℝ} (heps : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∃ m : ℝ, 1 ≤ m ∧ μ < m ∧ m+1 < N ∧
      ∀ᶠ S : ℝ in atTop, 1 ≤ S ∧ 2*m-μ ≤ e*S ∧
        ∀ F : Split E S m μ e C, FlowCont F → FlowLaw F →
        ContinuousOn U (Ici S) → ∀ V R : ℝ → E,
        (∀ s ≥ S, ‖V s‖ ≤ L) → (∀ s ≥ S, ‖R s‖ ≤ xNorm (R₀ s)) →
        ContinuousOn V (Ici S) → ContinuousOn R (Ici S) →
        Matched ν γ B A F U V R →
        ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀,
        ∀ (base B₀ : ℝ → Item50Energy.H) (g : Item50Energy.H),
        (∀ t ∈ Ico 0 T, Gradient (Item14.lift T ν γ (path B V) t) (base t)) →
        (∀ t ∈ Ico 0 T, Gradient (Core T ν γ t) (B₀ t)) →
        Tendsto (fun t => base t - B₀ t) (𝓝[<] T) (𝓝 g) →
        (∀ t ∈ Ico 0 T, ‖base t - B₀ t‖ ≤ δ/2) →
        Result T ν γ ε δ g := by
  obtain ⟨δ,hδ,hRad⟩ := radius_exists hls heps
  obtain ⟨m,hm,hmu,hN',go⟩ := construct A G Z hν hk hH hq hc he hL hN hg U hU hr B hA γ
  refine ⟨δ,hδ,m,hm,hmu,hN',?_⟩
  filter_upwards [go ((δ/2)/(‖Wg‖+1)) (by positivity)] with S hS
  refine ⟨hS.1,hS.2.1,?_⟩
  intro F c law hu V R hv hR vc rc fit
  obtain ⟨x,hx,hfit,_,heq⟩ := hS.2.2 F c law hu V R hv hR vc rc fit
  obtain ⟨T₀,hT₀,hclock⟩ := Item47.whole_interval hν (S+1)
  refine ⟨T₀,hT₀,?_⟩
  intro T ht base B₀ g hb hB hlim hbnd
  refine finish ht.1 hν hm hS.1 (hclock T ht) hfit (heq T (hclock T ht))
    Wg hw hd hRad base B₀ g hb hB hlim hbnd ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg x)).trans ((le_div_iff₀ (by positivity : 0 < ‖Wg‖+1)).mp hx)

#print axioms physical_criterion
end HBL.V7.Item50

end

/-! A single trace in remaining time suffices for every small blow-up time. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item46 Item49 Original38 Item35 Item50PDE
open Item50Terminal (grad)
open Item50Energy (H)

def RadiationTrace (ν γ : ℝ) (v : Item14.Flow) (g : H) : Prop :=
  ∃ r : ℝ → H, Tendsto r (𝓝[>] 0) (𝓝 g) ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᵐ y : Item14.X,
      r τ y = grad (Item14.lift 0 ν γ v (-τ)) y - grad (Core 0 ν γ (-τ)) y

theorem remaining_time (T : ℝ) :
    Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hi
  · filter_upwards [self_mem_nhdsWithin] with t ht using (show 0 < T-t from sub_pos.mpr (show t < T from ht))

theorem trace_paths {ν γ δ : ℝ} {v : Item14.Flow} {g : H}
    (hν : 1 < ν) (hs : ‖g‖ < δ/2) (ht : RadiationTrace ν γ v g) :
    ∃ a : ℝ, 0 < a ∧ ∀ T ∈ Ioo 0 a, ∃ base B₀ : ℝ → H,
      (∀ t ∈ Ico 0 T, Gradient (Item14.lift T ν γ v t) (base t)) ∧
      (∀ t ∈ Ico 0 T, Gradient (Core T ν γ t) (B₀ t)) ∧
      Tendsto (fun t => base t - B₀ t) (𝓝[<] T) (𝓝 g) ∧
      (∀ t ∈ Ico 0 T, ‖base t - B₀ t‖ ≤ δ/2) := by
  obtain ⟨r,hlim,hrep⟩ := ht
  have hall := hrep.and (hlim.norm.eventually (gt_mem_nhds hs))
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  obtain ⟨w,_,hw⟩ := Item50Bubble.profile.2
  refine ⟨a,ha,?_⟩
  intro T hT
  obtain ⟨B₀,hB⟩ := Item50Terminal.make_path _ Item50Bubble.profile.1 w hw T ν γ hν
  have hτ (t : ℝ) (h₁ : t ∈ Ico 0 T) : T-t ∈ Ioo 0 a :=
    ⟨sub_pos.mpr h₁.2, (sub_le_self T h₁.1).trans_lt hT.2⟩
  refine ⟨fun t => r (T-t) + B₀ t,B₀,?_,hB,?_,?_⟩
  · intro t h₁
    have hcore : Core 0 ν γ (-(T-t)) = Core T ν γ t := by
      simp only [Core,Item50Terminal.freq,Item47.clock,zero_sub,neg_neg]
    have hbase : Item14.lift 0 ν γ v (-(T-t)) = Item14.lift T ν γ v t := by
      simp only [Item14.lift,Item14.scale,Item14.clock,Item14.angle,zero_sub,neg_neg]
    have hr : ∀ᵐ y : Item14.X, r (T-t) y =
        grad (Item14.lift 0 ν γ v (-(T-t))) y - grad (Core 0 ν γ (-(T-t))) y :=
      (h (hτ t h₁)).1
    have hb : ∀ᵐ y : Item14.X, B₀ t y = grad (Core T ν γ t) y := hB t h₁
    unfold Gradient
    filter_upwards [Lp.coeFn_add (r (T-t)) (B₀ t),hr,hb] with y hy hr' hb'
    rw [hy,Pi.add_apply,hr',hb',hcore,hbase,sub_add_cancel]
  · simpa only [add_sub_cancel_right,Function.comp_def] using hlim.comp (remaining_time T)
  · intro t h₁
    rw [add_sub_cancel_right]
    have hu : ‖r (T-t)‖ < δ/2 := (h (hτ t h₁)).2
    exact hu.le

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D P Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace Ω]
  {d₀ ν κ θ M H₀ p N μ C q e J L γ : ℝ} {z : Radiation}
  {V₀ : Op E} {K₀ W : ℝ → Op E}

theorem physical_from_trace (A : Item41.Factors E D P P)
    (G : Hessian E Ω d₀ ν κ p z V₀ K₀ W) (Z : Exterior z ν θ M H₀)
    (hν : 1 < ν) (hk : 0 ≤ κ) (hH : 0 ≤ H₀) (hq : 0 ≤ q) (hc : 0 < C)
    (he : 0 < e) (hL : 0 ≤ L)
    (hN : 2 < N) (hg : μ+4*C*q < N-1)
    (U : ℝ → Op E) (hU : ∀ᶠ s in atTop, ‖U s‖ ≤ q/s + J*shortSize ν κ z V₀ K₀ W s)
    {R₀ : Item47.Field} (hr : Item45.errorBound R₀ N)
    (B : Item41.Spatial E D P) (hA : B.Realizes A) (γ : ℝ)
    (Wg : E →L[ℝ] Item50Energy.H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    {Q : Item14.Field → Item50Energy.H → Prop} {K : ℝ}
    (hd : EnergyDomain B Q) (hls : Item50Potential.HLS Q K)
    {ε : ℝ} (heps : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∃ m : ℝ, 1 ≤ m ∧ μ < m ∧ m+1 < N ∧
      ∀ᶠ S : ℝ in atTop, 1 ≤ S ∧ 2*m-μ ≤ e*S ∧
        ∀ F : Split E S m μ e C, FlowCont F → FlowLaw F →
        ContinuousOn U (Ici S) → ∀ V R : ℝ → E,
        (∀ s ≥ S, ‖V s‖ ≤ L) → (∀ s ≥ S, ‖R s‖ ≤ xNorm (R₀ s)) →
        ContinuousOn V (Ici S) → ContinuousOn R (Ici S) →
        Matched ν γ B A F U V R →
        ∀ g : Item50Energy.H, ‖g‖ < δ/2 → RadiationTrace ν γ (path B V) g →
        ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀, Result T ν γ ε δ g := by
  obtain ⟨δ,hδ,m,hm,hmu,hN',go⟩ :=
    physical_criterion A G Z hν hk hH hq hc he hL hN hg U hU hr B hA γ Wg hw hd hls heps
  refine ⟨δ,hδ,m,hm,hmu,hN',?_⟩
  filter_upwards [go] with S hS
  refine ⟨hS.1,hS.2.1,?_⟩
  intro F c law hu V R hv hR vc rc fit g hsmall htrace
  obtain ⟨a,ha,solve⟩ := hS.2.2 F c law hu V R hv hR vc rc fit
  obtain ⟨b,hb,data⟩ := trace_paths hν hsmall htrace
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro T ht
  obtain ⟨base,B₀,hbase,hB,hlim,hbnd⟩ :=
    data T ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  exact solve T ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩ base B₀ g hbase hB hlim hbnd

#print axioms remaining_time
#print axioms trace_paths
#print axioms physical_from_trace
end HBL.V7.Item50
end
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace HBL.V7.Item50
open Item49 Item50PDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S m μ e C s ν γ : ℝ} {F : Split E S m μ e C}

namespace Transports

/-- Test against a stable transport to a later time and a terminal
transport to an earlier time. Both target times are fixed. -/
def test (k : Transports F) (L R : ℝ) (b c : E →L[ℝ] ℂ) (t : ℝ) : E →L[ℝ] ℂ :=
  b.comp (k.V' R t) + c.comp (k.U' L t)

theorem freeze {a : ℝ → E →L[ℝ] ℂ} {q : ℝ → E} {g z : ℂ}
    (ha : ContinuousAt a s) (hg : HasDerivAt (fun t => a t (q s)) g s)
    (hq : DifferentiableAt ℝ q s) (hd : HasDerivAt (fun t => a t (q t)) z s) :
    HasDerivAt (fun t => a s (q t)) (z - g) s := by
  have hx : HasDerivAt (fun t => a t (q t) - a t (q s)) (a s (deriv q s)) s := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have h : Continuous (fun p : (E →L[ℝ] ℂ) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have ht := (h.tendsto (a s,deriv q s)).comp
      ((ha.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hq.hasDerivAt.tendsto_slope)
    apply ht.congr'
    filter_upwards with t
    simp only [Function.comp_apply,slope_def_module,map_smul,map_sub,sub_self,sub_zero]
  have hd' : HasDerivAt (fun t => a t (q t) - a t (q s)) (z - g) s := hd.sub hg
  rw [hd'.unique hx]
  exact (a s).hasFDerivAt.comp_hasDerivAt s hq.hasDerivAt

variable [CompleteSpace E] {f q : ℝ → E}

theorem primitive {a b : ℝ} (hs : s ∈ Ioo a b) (hf : ContinuousOn f (Icc a b)) :
    HasDerivAt (fun t => ∫ w in a..t, f w) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hf.continuousAt (Icc_mem_nhds hs.1 hs.2))

theorem derivative (k : Transports F) (hc : FlowCont F) (hf : Ct S m f)
    (hq : EqOn q (F.D f) (Ici S)) {L R : ℝ} (hL : S ≤ L) (hl : L < s) (hr : s < R)
    (b c : E →L[ℝ] ℂ) :
    HasDerivAt (fun t => k.test L R b c t (q t))
      (b (F.V R s (f s)) + c (F.U L s (f s))) s := by
  have hs := hL.trans_lt hl
  have hv : ContinuousOn (fun t => F.V R t (f t)) (Icc S R) :=
    FlowCont.action (F.V R) (fun t => C*Real.exp (-e*(R-t))) (hc.srcV R (hs.trans hr).le)
      (by fun_prop) (fun t ht => F.stable t ht.1 R ht.2)
      (hf.1.mono (fun _ ht => ht.1))
  have hu : ContinuousOn (fun t => F.U L t (f t)) (Icc L R) :=
    FlowCont.action (F.U L) (fun t => C*(t/L)^μ)
      (fun x => (hc.srcU L hL x).mono (fun _ ht => ht.1))
      (continuousOn_const.mul ((continuousOn_id.div_const L).rpow_const
        (fun _ _ => Or.inr F.hμ))) (fun t ht => F.terminal L hL t ht.1)
      (hf.1.mono (fun _ ht => hL.trans ht.1))
  have dv : HasDerivAt (fun t => k.V' R t (q t)) (F.V R s (f s)) s := by
    apply (primitive (s := s) ⟨hs,hr⟩ hv).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs hr] with t ht
    rw [hq ht.1,k.stable hc hf ht.1 ht.2]
  have du : HasDerivAt (fun t => k.U' L t (q t)) (F.U L s (f s)) s := by
    apply ((primitive (s := s) ⟨hl,hr⟩ hu).add_const (k.U' L L (F.D f L))).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hl hr] with t ht
    rw [hq (hL.trans ht.1),k.future_interval hc hf hL ht.1,sub_add_cancel]
  exact (b.hasFDerivAt.comp_hasDerivAt s dv).add (c.hasFDerivAt.comp_hasDerivAt s du)

#print axioms freeze
#print axioms primitive
#print axioms derivative
end Transports

variable {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Item41.Spatial E D P} {A : Item41.Factors E D P P}
  {U : ℝ → E →L[ℝ] E} {V f q : ℝ → E}

/-- At each interior time test the two transported projections against
a pair of fixed observations. The dual transport need only be continuous
in operator norm. Its derivative on each regular vector is prescribed
separately and need not extend to a bounded functional. -/
def Generator (ν γ : ℝ) (M : Item41.Spatial E D P) (A : Item41.Factors E D P P)
    (F : Split E S m μ e C) (U : ℝ → E →L[ℝ] E) (V : ℝ → E) : Prop :=
  ∃ k : Transports F, ∀ s > S, ∀ y : Item14.X,
    ∃ L R : ℝ, S ≤ L ∧ L < s ∧ s < R ∧ ∃ b c : E →L[ℝ] ℂ,
      k.test L R b c s = M.e y ∧
      (∀ x, Complex.I * (b (F.V R s x) + c (F.U L s x)) = M.e y x) ∧
      ContinuousAt (k.test L R b c) s ∧
      ∀ x, ContDiff ℝ 2 (M.field x) → ∃ g : ℂ,
        HasDerivAt (fun t => k.test L R b c t x) g s ∧ Complex.I * g =
        Laplacian.laplacian (M.field x) y +
        Complex.I * ((Item14.beta ν / s : ℝ) : ℂ) * Item14.dil (M.field x) y +
        ((Item14.omega ν γ / s : ℝ) : ℂ) * M.field x y +
        M.e y (A.linearPart (V s) x) + M.e y (U s x)

namespace Generator

theorem law (h : Generator ν γ M A F U V) : FlowLaw F := by
  obtain ⟨k,hk⟩ := h
  refine ⟨?_,⟨k⟩⟩
  intro r hr x z hx
  apply M.sepE
  intro y
  obtain ⟨L,R,hL,hl,hu,b,c,_,hi,_⟩ := hk r hr y
  have hv := congrArg (k.V' R r) hx
  have hw := congrArg (k.U' L r) hx
  simp only [map_add,k.vv R r r hr.le le_rfl hu.le,k.vu R r r hr.le hu.le le_rfl,
    add_zero] at hv
  simp only [map_add,k.uv L r r hL hl.le hr.le le_rfl,k.uu L r r hL hl.le le_rfl,
    zero_add] at hw
  rw [← hi x,← hi z,hv,hw]

theorem linear [CompleteSpace E] (h : Generator ν γ M A F U V) (hc : FlowCont F)
    (hf : Ct S m f) (hq : EqOn q (F.D f) (Ici S)) (hs : S < s)
    (hr : ContDiff ℝ 2 (M.field (q s))) (hdq : DifferentiableAt ℝ q s) (y : Item14.X) :
    M.e y (f s - U s (q s)) =
      free ν γ (path M q) s y + M.e y (A.linearPart (V s) (q s)) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨L,R,hL,hl,hu,b,c,he,hi,ha,hg⟩ := hk s hs y
  obtain ⟨g,hder,hsp⟩ := hg (q s) hr
  have hd := Transports.freeze ha hder hdq (k.derivative hc hf hq hL hl hu b c)
  rw [he] at hd
  have hd' : deriv (fun t => path M q t y) s =
      b (F.V R s (f s)) + c (F.U L s (f s)) - g := hd.deriv
  rw [map_sub,free,hd',mul_sub,hi,hsp]
  unfold path
  ring

#print axioms law
#print axioms linear
end Generator
end HBL.V7.Item50
end
/-! The linear differential identity is recovered from the diagonal evolution.
Only smoothness of the nonlinear mild path is required on the interior. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item46 Item49 Original38 Item35 Item50PDE
open Item50Energy (H)

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D P Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace Ω]
  {d₀ ν κ θ M H₀ p N μ C q e J L γ : ℝ} {z : Radiation}
  {V₀ : Op E} {K₀ W : ℝ → Op E}

structure Smooth {S m : ℝ} (ν γ : ℝ) (B : Item41.Spatial E D P)
    (A : Item41.Factors E D P P) (F : Split E S m μ e C)
    (U : ℝ → Op E) (V R : ℝ → E) : Prop where
  base : ∀ s ≥ S+1, Regular (path B V) s
  error : ∀ s ≥ S+1, ∀ y, B.e y (R s) = Item14.normalizedResidual ν γ (path B V) s y
  bootstrap : ∀ x : Paths E S,
    Paths.Represents F x (fun t => source A (Paths.ev S m) R V x t + U t (Paths.ev S m t x)) →
    ∀ s ≥ S+1, Regular (path B (fun t => Paths.ev S m t x)) s ∧
      DifferentiableAt ℝ (fun t => Paths.ev S m t x) s

theorem Smooth.matched {S m : ℝ} {B : Item41.Spatial E D P} {A : Item41.Factors E D P P}
    {F : Split E S m μ e C} {U : ℝ → Op E} {V R : ℝ → E}
    (h : Smooth ν γ B A F U V R) (c : FlowCont F) (gen : Generator ν γ B A F U V) :
    Matched ν γ B A F U V R := by
  intro x hx
  refine ⟨h.base,fun s hs => (h.bootstrap x hx s hs).1,h.error,?_⟩
  intro s hs y
  have hgt : S < s := by linarith
  unfold lin
  rw [Paths.recover c gen.law hx (show s ∈ Ici S from hgt.le)]
  exact gen.linear c hx.1 (q := fun t => Paths.ev S m t x) (fun t ht => hx.2 t ht) hgt
    (h.bootstrap x hx s hs).1.2 (h.bootstrap x hx s hs).2 y

theorem physical_from_generator (A : Item41.Factors E D P P)
    (G : Hessian E Ω d₀ ν κ p z V₀ K₀ W) (Z : Exterior z ν θ M H₀)
    (hν : 1 < ν) (hk : 0 ≤ κ) (hH : 0 ≤ H₀) (hq : 0 ≤ q) (hc : 0 < C)
    (he : 0 < e) (hL : 0 ≤ L)
    (hN : 2 < N) (hg : μ+4*C*q < N-1)
    (U : ℝ → Op E) (hU : ∀ᶠ s in atTop, ‖U s‖ ≤ q/s + J*shortSize ν κ z V₀ K₀ W s)
    {R₀ : Item47.Field} (hr : Item45.errorBound R₀ N)
    (B : Item41.Spatial E D P) (hA : B.Realizes A) (γ : ℝ)
    (Wg : E →L[ℝ] Item50Energy.H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    {Q : Item14.Field → Item50Energy.H → Prop} {K : ℝ}
    (hd : EnergyDomain B Q) (hls : Item50Potential.HLS Q K)
    {ε : ℝ} (heps : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∃ m : ℝ, 1 ≤ m ∧ μ < m ∧ m+1 < N ∧
      ∀ᶠ S : ℝ in atTop, 1 ≤ S ∧ 2*m-μ ≤ e*S ∧
        ∀ F : Split E S m μ e C, FlowCont F →
        ContinuousOn U (Ici S) → ∀ V R : ℝ → E,
        (∀ s ≥ S, ‖V s‖ ≤ L) → (∀ s ≥ S, ‖R s‖ ≤ xNorm (R₀ s)) →
        ContinuousOn V (Ici S) → ContinuousOn R (Ici S) →
        Generator ν γ B A F U V → Smooth ν γ B A F U V R →
        ∀ g : Item50Energy.H, ‖g‖ < δ/2 → RadiationTrace ν γ (path B V) g →
        ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀, Result T ν γ ε δ g := by
  obtain ⟨δ,hδ,m,hm,hmu,hN',go⟩ :=
    physical_from_trace A G Z hν hk hH hq hc he hL hN hg U hU hr B hA γ Wg hw hd hls heps
  refine ⟨δ,hδ,m,hm,hmu,hN',?_⟩
  filter_upwards [go] with S hS
  refine ⟨hS.1,hS.2.1,?_⟩
  intro F c hu V R hv hR vc rc gen hs
  exact hS.2.2 F c gen.law hu V R hv hR vc rc (hs.matched c gen)

#print axioms Smooth.matched
#print axioms physical_from_generator
end HBL.V7.Item50
end
