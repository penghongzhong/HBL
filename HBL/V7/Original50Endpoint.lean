import HBL.V7.Original50Moving

/-! A sharp endpoint comparison, including signed errors. Integrability
of the tail is proved from the pointwise bounds in the forward direction. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.TailTest
variable {F : ℝ → ℝ} {a b c : ℝ}

theorem critical_model {s : ℝ} (hs : 0 < s) (a : ℝ) :
    scaledTail (fun t => a * t^(-(2:ℝ))) s = a := by
  rw [power_integral (by norm_num : (1:ℝ) < 2) hs]
  rw [show (2:ℝ)-1 = 1 by norm_num,div_one,sub_self,Real.rpow_zero,mul_one]

theorem critical_interval (hm : AEStronglyMeasurable F volume)
    (hb : ∀ᶠ t in atTop, a ≤ t^2 * F t ∧ t^2 * F t ≤ b) :
    ∀ᶠ s in atTop, IntegrableOn F (Ioi s) ∧
      a ≤ scaledTail F s ∧ scaledTail F s ≤ b := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop S] with s hs hs'
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) hs
  have hl : ∀ᵐ t ∂volume.restrict (Ioi s),
      a*t^(-(2:ℝ)) ≤ F t ∧ F t ≤ b*t^(-(2:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := hs.trans ht
    rw [Real.rpow_neg ht'.le,Real.rpow_two,← div_eq_mul_inv,← div_eq_mul_inv,
      div_le_iff₀' (pow_pos ht' 2),le_div_iff₀' (pow_pos ht' 2)]
    exact hS t (hs'.trans (le_of_lt ht))
  have hf : IntegrableOn F (Ioi s) := by
    apply (hi.const_mul (|a|+|b|)).mono' hm.restrict
    filter_upwards [hl,ae_restrict_mem measurableSet_Ioi] with t h ht
    have hn := (Real.rpow_pos_of_pos (hs.trans ht) (-(2:ℝ))).le
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_,?_⟩
    · rw [← neg_mul]
      exact (mul_le_mul_of_nonneg_right
        (show -(|a|+|b|) ≤ a by linarith only [neg_abs_le a, abs_nonneg b]) hn).trans h.1
    exact h.2.trans (mul_le_mul_of_nonneg_right
      (show b ≤ |a|+|b| by linarith only [le_abs_self b, abs_nonneg a]) hn)
  rw [← critical_model hs a,← critical_model hs b]
  exact ⟨hf,mul_le_mul_of_nonneg_left
    (integral_mono_ae (hi.const_mul a) hf (hl.mono fun _ h => h.1)) hs.le,
    mul_le_mul_of_nonneg_left (integral_mono_ae hf (hi.const_mul b) (hl.mono fun _ h => h.2)) hs.le⟩

theorem critical_upper (hm : AEStronglyMeasurable F volume)
    (hp : ∀ᶠ t in atTop, 0 ≤ F t)
    (hb : ∀ᶠ t in atTop, F t ≤ b * t^(-(2:ℝ))) :
    ∀ᶠ s in atTop, IntegrableOn F (Ioi s) ∧
      0 ≤ scaledTail F s ∧ scaledTail F s ≤ b := by
  apply critical_interval hm
  filter_upwards [hp,hb,eventually_gt_atTop (0:ℝ)] with t ht h ht'
  rw [Real.rpow_neg ht'.le,Real.rpow_two,← div_eq_mul_inv,le_div_iff₀' (pow_pos ht' 2)] at h
  exact ⟨mul_nonneg (sq_nonneg t) ht,h⟩

theorem critical_two_sided (hm : AEStronglyMeasurable F volume)
    (ha : 0 < a)
    (hb : ∀ᶠ t in atTop, a * t^(-(2:ℝ)) ≤ F t ∧ F t ≤ b * t^(-(2:ℝ))) :
    ∀ᶠ s in atTop, IntegrableOn F (Ioi s) ∧
      0 < scaledTail F s ∧ a ≤ scaledTail F s ∧ scaledTail F s ≤ b := by
  have h := residual_tail (by norm_num : (1:ℝ) < 2) hm ha hb
  rw [show (2:ℝ)-1 = 1 by norm_num,div_one,div_one,sub_self] at h
  filter_upwards [h] with s hs
  rw [Real.rpow_zero,mul_one,mul_one] at hs
  exact ⟨hs.1,ha.trans_le hs.2.1,hs.2⟩

theorem critical_tendsto (hm : AEStronglyMeasurable F volume)
    (hc : Tendsto (fun t => t^2 * F t) atTop (𝓝 c)) :
    (∀ᶠ s in atTop, IntegrableOn F (Ioi s)) ∧
    Tendsto (scaledTail F) atTop (𝓝 c) := by
  have h (x y : ℝ) (hx : x < c) (hy : c < y) :
      ∀ᶠ s in atTop, IntegrableOn F (Ioi s) ∧
        x ≤ scaledTail F s ∧ scaledTail F s ≤ y := by
    apply critical_interval hm
    filter_upwards [hc.eventually (lt_mem_nhds hx),hc.eventually (gt_mem_nhds hy)] with t h1 h2
    exact ⟨h1.le,h2.le⟩
  have h1 := sub_one_lt c
  have h2 := lt_add_one c
  refine ⟨(h _ _ h1 h2).mono fun _ hi => hi.1,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨z,hz,hz'⟩ := exists_between hx
    filter_upwards [h z _ hz' h2] with s hs
    exact hz.trans_le hs.2.1
  intro y hy
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  filter_upwards [h _ z h1 hz] with s hs
  exact hs.2.2.trans_lt hz'

theorem critical_vanish (hm : AEStronglyMeasurable F volume)
    (hc : Tendsto (fun t => t^2 * F t) atTop (𝓝 0)) :
    (∀ᶠ s in atTop, IntegrableOn F (Ioi s)) ∧
    Tendsto (scaledTail F) atTop (𝓝 0) :=
  critical_tendsto hm hc

#print axioms critical_model
#print axioms critical_interval
#print axioms critical_upper
#print axioms critical_two_sided
#print axioms critical_tendsto
#print axioms critical_vanish
end HBL.V7.Item50.TailTest
end

/-! The endpoint converse for eventually nonincreasing functions.
The reverse implications use genuine integrable tails. Otherwise
Lean's convention for an undefined integral could give zero. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.TailTest
variable {F : ℝ → ℝ} {S q c : ℝ}

theorem critical_window (hd : AntitoneOn F (Ici S)) (hq : 1 < q)
    (hi : ∀ᶠ t in atTop, IntegrableOn F (Ioi t)) :
    ∀ᶠ s in atTop,
      (q-1)*((q*s)^2 * F (q*s)) ≤ q*(q*scaledTail F s - scaledTail F (q*s)) ∧
      q*scaledTail F s - scaledTail F (q*s) ≤ (q-1)*q*(s^2 * F s) := by
  have hp := one_pos.trans hq
  filter_upwards [hi,eventually_ge_atTop S,eventually_gt_atTop (0:ℝ)] with s hs hS h0
  have hq' := le_mul_of_one_le_left h0.le hq.le
  have hI : IntegrableOn F (Ioc s (q*s)) := hs.mono_set Ioc_subset_Ioi_self
  have hC (z : ℝ) : IntegrableOn (fun _ => z) (Ioc s (q*s)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hl := setIntegral_mono_on (hC (F (q*s))) hI measurableSet_Ioc
    (fun _ hx => hd (hS.trans hx.1.le) (hS.trans hq') hx.2)
  have hu := setIntegral_mono_on hI (hC (F s)) measurableSet_Ioc
    (fun _ hx => hd hS (hS.trans hx.1.le) hx.1.le)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hq',smul_eq_mul] at hl hu
  have hz : q*scaledTail F s - scaledTail F (q*s) =
      q*s * ∫ x in Ioc s (q*s), F x := by
    rw [← Ioi_sdiff_Ioi,setIntegral_sdiff measurableSet_Ioi hs (Ioi_subset_Ioi hq')]
    unfold scaledTail
    ring
  rw [hz]
  constructor
  · have h := mul_le_mul_of_nonneg_left hl (mul_pos hp h0).le
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  linarith only [mul_le_mul_of_nonneg_left hu (mul_pos hp h0).le]

theorem critical_reverse (hd : AntitoneOn F (Ici S))
    (hi : ∀ᶠ t in atTop, IntegrableOn F (Ioi t))
    (hc : Tendsto (scaledTail F) atTop (𝓝 c)) :
    Tendsto (fun t => t^2 * F t) atTop (𝓝 c) := by
  have choose_q (a b : ℝ) (hab : a < b) : ∃ q : ℝ, 1 < q ∧ q*a < b := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h' := h.mul_const a
    rw [one_mul] at h'
    obtain ⟨q,h1,h2⟩ := ((h'.eventually (gt_mem_nhds hab)).and self_mem_nhdsWithin).exists
    exact ⟨q,h2,h1⟩
  have hz (r : ℝ) (hr : 0 < r) :
      Tendsto (fun s => r*scaledTail F s - scaledTail F (r*s)) atTop (𝓝 (r*c-c)) :=
    (hc.const_mul r).sub (hc.comp (tendsto_id.const_mul_atTop hr))
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    obtain ⟨r,hr,hb'⟩ := choose_q b c hb
    have hp := one_pos.trans hr
    have hp' := sub_pos.mpr hr
    have he : (r-1)*r*b < r*c-c := by
      linarith only [mul_lt_mul_of_pos_left hb' hp']
    filter_upwards [critical_window hd hr hi,
      (hz r hp).eventually (lt_mem_nhds he)] with s h1 h2
    exact lt_of_mul_lt_mul_left (h2.trans_le h1.2) (mul_pos hp' hp).le
  intro b hb
  obtain ⟨r,hr,hb'⟩ := choose_q c b hb
  have hp := one_pos.trans hr
  have hp' := sub_pos.mpr hr
  have he : r*(r*c-c) < (r-1)*b := by
    linarith only [mul_lt_mul_of_pos_left hb' hp']
  have ht : Tendsto (fun s : ℝ => s/r) atTop atTop := tendsto_id.atTop_div_const hp
  have h : ∀ᶠ t in atTop, (r*t)^2 * F (r*t) < b := by
    filter_upwards [critical_window hd hr hi,
      ((hz r hp).const_mul r).eventually (gt_mem_nhds he)] with t h1 h2
    exact lt_of_mul_lt_mul_left (h1.1.trans_lt h2) hp'.le
  filter_upwards [ht.eventually h] with s hs
  simpa only [mul_div_cancel₀ _ hp.ne'] using hs

theorem critical_iff (hm : AEStronglyMeasurable F volume)
    (hd : AntitoneOn F (Ici S)) :
    Tendsto (fun t => t^2 * F t) atTop (𝓝 c) ↔
    (∀ᶠ t in atTop, IntegrableOn F (Ioi t)) ∧ Tendsto (scaledTail F) atTop (𝓝 c) :=
  ⟨critical_tendsto hm,fun h => critical_reverse hd h.1 h.2⟩

theorem critical_reverse_bound (hd : AntitoneOn F (Ici S))
    (hb : ∀ᶠ t in atTop, IntegrableOn F (Ioi t) ∧
      0 ≤ scaledTail F t ∧ scaledTail F t ≤ c) :
    ∀ᶠ t in atTop, t^2 * F t ≤ 4*c := by
  have ht : Tendsto (fun s : ℝ => s/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2)
  have hm : Tendsto (fun s : ℝ => 2*s) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have h : ∀ᶠ t in atTop, (2*t)^2 * F (2*t) ≤ 4*c := by
    filter_upwards [critical_window hd (by norm_num : (1:ℝ)<2) (hb.mono fun _ h => h.1),
      hb,hm.eventually hb] with t h1 h2 h3
    linarith only [h1.1,h2.2.2,h3.2.1]
  filter_upwards [ht.eventually h] with s hs
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hs

theorem critical_bound_iff (hm : AEStronglyMeasurable F volume)
    (hd : AntitoneOn F (Ici S)) (hp : ∀ᶠ t in atTop, 0 ≤ F t) :
    (∃ C, ∀ᶠ t in atTop, t^2 * F t ≤ C) ↔
    (∃ C, ∀ᶠ t in atTop, IntegrableOn F (Ioi t) ∧
      0 ≤ scaledTail F t ∧ scaledTail F t ≤ C) := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,critical_interval hm ?_⟩
    filter_upwards [hp,hC] with t ht h
    exact ⟨mul_nonneg (sq_nonneg t) ht,h⟩
  rintro ⟨C,hC⟩
  exact ⟨4*C,critical_reverse_bound hd hC⟩

#print axioms critical_window
#print axioms critical_reverse
#print axioms critical_iff
#print axioms critical_reverse_bound
#print axioms critical_bound_iff
end HBL.V7.Item50.TailTest
end

/-! The moving packet can be included in the comparison path of the
existing physical Laplacian estimate, without assuming that it vanishes. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50.Moving
open Item50Energy (H)
open Item50Terminal Item50PDE AtOrigin Item35 Item40
variable {T ν γ S m : ℝ} {g : H} {h J : H2}
  {E D P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Item41.Spatial E D P} {V R : ℝ → E} {A : Item41.Factors E D P P}
  {L₀ : Paths E S → ℝ → E} {x : Paths E S}

def Asymptotic (T ν γ : ℝ) (u : Item14.Flow) (g : H) (h J : H2) : Prop :=
  ∃ (U B : ℝ → H) (Z C D₀ : ℝ → H2), Trace T ν γ u g h J U B Z C D₀

theorem corrected_packet
    (hT : 0 < T) (hν : 1 < ν) (hm : 1 ≤ m) (hs : 1 ≤ S)
    (hc : ∀ t ∈ Ico 0 T, S+1 ≤ Item47.clock T ν t)
    (hf : Fits ν γ (S+1) M A V R (Paths.ev S m) L₀ x)
    (heq : equation T (physical T ν γ M V (Paths.ev S m) x))
    (W : E →L[ℝ] H) (hw : ∀ a, Gradient (M.field a) (W a))
    (Y : E →L[ℝ] H2) (hy : ∀ a, Lap (M.field a) (Y a))
    (ht : Asymptotic T ν γ (Item14.lift T ν γ (path M V)) g h J) :
    Asymptotic T ν γ (physical T ν γ M V (Paths.ev S m) x) g h J := by
  obtain ⟨base,B,base₂,C,K,tr⟩ := ht
  have hs' : 1 ≤ S+1 := by linarith
  have he (s : ℝ) (hss : S+1 ≤ s) : s^m * ‖Paths.ev S m s x‖ ≤ ‖x‖ :=
    Paths.upper (one_pos.trans_le hs) s (by linarith) x
  obtain ⟨U,hu,_,hU⟩ := return_gradient hT hν (one_pos.trans_le hm) hs' hc hf he W hw
    base B g (fun t h0 => (tr.actual t h0).fst) tr.gradient
  have hl : Tendsto (fun t => base₂ t - (C t + K t)) (𝓝[<] T) (𝓝 h) := by
    simpa only [← sub_sub] using tr.corrected
  obtain ⟨Z,hz,hZ⟩ := return_lap hT hν hm hs' hc hf he Y hy
    base₂ (fun t => C t + K t) h (fun t h0 => (tr.actual t h0).snd) hl
  refine ⟨U,B,Z,C,K,fun t h0 => ⟨fun _ _ => (heq t h0).1.2.1.contDiffAt,
    hu t h0,hz t h0⟩,tr.core,tr.mass,hU,?_⟩
  simpa only [← sub_sub] using hZ

def Blowup (T ν γ : ℝ) (g : H) (h J : H2) : Prop :=
  ∃ (u : Item14.Flow) (U B : ℝ → H) (Z C K : ℝ → H2),
    equation T u ∧ Trace T ν γ u g h J U B Z C K ∧
    Tendsto (fun t => (T-t)^(1/2+ν)*‖Z t‖) (𝓝[<] T) (𝓝 (3*Real.sqrt 5*Real.pi/8)) ∧
    Tendsto (fun t => ‖Z t‖ - freq T ν t * (3*Real.sqrt 5*Real.pi/8))
      (𝓝[<] T) (𝓝 0) ∧
    Tendsto (fun t => ‖Z t‖) (𝓝[<] T) atTop ∧
    (∀ v : H, ¬ Tendsto U (𝓝[<] T) (𝓝 v)) ∧
    (J ≠ 0 → ∀ z : H2, ¬ Tendsto (fun t => Z t - C t) (𝓝[<] T) (𝓝 z)) ∧
    ∀ L ∈ lapLifetimes u T, L ≤ T

theorem finish {u : Item14.Flow} (hT : 0 < T) (hν : 1 < ν) (he : equation T u)
    (ht : Asymptotic T ν γ u g h J) (ho : ⟪J,groundL⟫ = 0) :
    Blowup T ν γ g h J := by
  obtain ⟨U,B,Z,C,K,tr⟩ := ht
  obtain ⟨_,ha,hz,_,hn,hg,_⟩ := tr.observables hT hν
  refine ⟨u,U,B,Z,C,K,he,tr,ha,tr.orthogonal hT hν ho,hz,hg,hn,?_⟩
  rintro L ⟨_,v,_,hv,hb⟩
  by_contra! hL
  obtain ⟨M₀,hM⟩ := hb T ⟨hT.le,hL⟩
  have ht' : ∀ᶠ t : ℝ in 𝓝[<] T, t ∈ Ico 0 T :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hT) (fun _ h0 => ⟨h0.1.le,h0.2⟩)
  obtain ⟨t,ht0,htM⟩ := (ht'.and (hz.eventually (eventually_gt_atTop M₀))).exists
  obtain ⟨z,hz',hle⟩ := hM t ⟨ht0.1,ht0.2.le⟩
  rw [hv (show t ∈ Ico 0 (min T L) by rwa [min_eq_left hL.le])] at hz'
  have heq : z = Z t := by
    apply Lp.ext
    filter_upwards [hz',(tr.actual t ht0).snd] with y hy hy' using hy.trans hy'.symm
  rw [heq] at hle
  exact htM.not_ge hle

#print axioms corrected_packet
#print axioms finish
end HBL.V7.Item50.Moving
end

/-! Endpoint inversion using the same equation and the same path as
the terminal computation. The evolution and spatial bounds are inputs. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace HBL.V7.Item50.Moving
open Item46 Item49 Item50Terminal Item50PDE AtOrigin Item35
open Item50Energy (H)
universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
theorem endpoint_bound {R : ℝ → E}
    (hr : Tendsto (fun s => s^2 * ‖R s‖) atTop (𝓝 0)) :
    ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ S in atTop, 0 ≤ d S ∧ Bound S 1 R (d S) := by
  obtain ⟨hd,hb⟩ := TailTest.errCap_zero hr (fun s => mul_nonneg (sq_nonneg s) (norm_nonneg _))
  refine ⟨_,hd,?_⟩
  filter_upwards [hb] with S hs
  refine ⟨hs.1,fun t ht => ?_⟩
  rw [show (1:ℝ)+1=2 by norm_num,Real.rpow_two]
  exact hs.2 t ht

structure Endpoint (A : Item41.Factors E D P P) (B : Item41.Spatial E D P)
    (ν γ : ℝ) (g : H) (h J : H2) where
  μ : ℝ
  e : ℝ
  C : ℝ
  b : ℝ
  L : ℝ
  V : ℝ → E
  R : ℝ → E
  U : ℝ → Op E
  hL : 0 ≤ L
  hb : 0 ≤ b
  gap : 4*C*b ≤ 1-μ
  residual : Tendsto (fun s => s^2 * ‖R s‖) atTop (𝓝 0)
  classical : ∀ᶠ S in atTop, ClassicalData ν γ B V R S
  initial : ∀ᶠ T : ℝ in 𝓝[>] 0, Asymptotic T ν γ (Item14.lift T ν γ (path B V)) g h J
  flow : ∀ A₀ : ℝ, ∃ S ≥ A₀, ∃ F : Split E S 1 μ e C, FlowCont F ∧
      ContinuousOn U (Ici S) ∧ (∀ s ≥ S, ∀ y, s*‖U s y‖ ≤ b*‖y‖) ∧
      (∀ s ≥ S, ‖V s‖ ≤ L) ∧ ContinuousOn V (Ici S) ∧ ContinuousOn R (Ici S) ∧
      Generator ν γ B A F U V

theorem Endpoint.produces {A : Item41.Factors E D P P} {B : Item41.Spatial E D P}
    {ν γ : ℝ} {g : H} {h J : H2}
    (p : Endpoint A B ν γ g h J) (hν : 1 < ν) (hA : B.Realizes A)
    (Wg : E →L[ℝ] H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (B.field a) (W₂ a))
    (ho : ⟪J,groundL⟫ = 0) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀, Blowup T ν γ g h J := by
  obtain ⟨d,hd,bd⟩ := endpoint_bound p.residual
  have go := Patch.correct_tail A B hA hν p.hL (le_refl (1:ℝ)) p.hb p.gap
    (Patch.borderline_tail hd) p.U p.V p.R γ p.e
  obtain ⟨start,hstart⟩ := eventually_atTop.mp ((go.and bd).and p.classical)
  obtain ⟨S,hS,F,c,hu,hp,hv,vc,rc,gen⟩ := p.flow start
  obtain ⟨⟨⟨h1,run⟩,hs,hR⟩,bg⟩ := hstart S hS
  obtain ⟨x,_,hf,_,heq⟩ := run F c hu hp hv hs hR vc rc gen bg
  obtain ⟨b,hb,hclock⟩ := Item47.whole_interval hν (S+1)
  obtain ⟨a,ha,hin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp p.initial
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro T hT
  have hhc := hclock T ⟨hT.1,hT.2.trans_le (min_le_right _ _)⟩
  have htr := hin (show T ∈ Ioo 0 a from ⟨hT.1,hT.2.trans_le (min_le_left _ _)⟩)
  exact finish hT.1 hν (heq T hhc)
    (corrected_packet hT.1 hν (le_refl (1:ℝ)) h1 hhc hf (heq T hhc) Wg hw W₂ hw₂ htr) ho

#print axioms endpoint_bound
#print axioms Endpoint.produces
end HBL.V7.Item50.Moving
end

/-! Diagonal thresholds with arbitrary prescribed multiplicative separation.
Only adjacent models are mixed. Neither a common starting time nor uniform
convergence in the model index is required. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.TailTest

structure SparseTimes (q : ℕ → ℝ) where
  time : ℕ → ℝ
  pos : ∀ n, 0 < time n
  gap : ∀ n, max 2 (q n) * time n ≤ time (n+1)
  mono : StrictMono time
  top : Tendsto time atTop atTop

variable {q d : ℕ → ℝ} {F w : ℕ → ℝ → ℝ}

theorem sparse_exists (q : ℕ → ℝ) {P : ℕ → ℝ → Prop}
    (h : ∀ n, ∀ᶠ t in atTop, P n t) :
    ∃ S : SparseTimes q, ∀ n t, S.time n ≤ t → P n t ∧ P (n+1) t := by
  choose B hB using fun n => eventually_atTop.mp ((h n).and (h (n+1)))
  let s : ℕ → ℝ := Nat.rec (max 1 (B 0)) (fun n z => max (B (n+1)) (max 2 (q n) * z))
  have gap (n : ℕ) : max 2 (q n) * s n ≤ s (n+1) := le_max_right _ _
  have grow (n : ℕ) : (n:ℝ)+1 ≤ s n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_add]
      exact le_max_left _ _
    | succ n ih =>
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have hsn : 0 ≤ s n := by linarith only [ih,hn]
      have hg := (mul_le_mul_of_nonneg_right (le_max_left (2:ℝ) (q n)) hsn).trans (gap n)
      rw [Nat.cast_succ]
      linarith only [ih,hn,hg]
  have pos (n : ℕ) : 0 < s n := lt_of_lt_of_le (by positivity : 0 < (n:ℝ)+1) (grow n)
  have hm : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hg := (mul_le_mul_of_nonneg_right (le_max_left (2:ℝ) (q n)) (pos n).le).trans (gap n)
    linarith only [pos n,hg]
  have ht : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun n => (lt_add_one (n:ℝ)).le.trans (grow n)) tendsto_natCast_atTop_atTop
  refine ⟨⟨s,pos,gap,hm,ht⟩,?_⟩
  intro n t hn
  have he : B n ≤ s n := by
    cases n with
    | zero => exact le_max_right _ _
    | succ k => exact le_max_left _ _
  exact hB n t (he.trans hn)

theorem SparseTimes.cover (S : SparseTimes q) (t : ℝ) :
    ∃ n : ℕ, t < S.time (n+1) :=
  ((S.top.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop t)).exists

def SparseTimes.stage (S : SparseTimes q) (t : ℝ) : ℕ :=
  Nat.find (S.cover t)

theorem SparseTimes.next (S : SparseTimes q) (t : ℝ) :
    t < S.time (S.stage t+1) := Nat.find_spec (S.cover t)

theorem SparseTimes.current (S : SparseTimes q) {t : ℝ} (ht : S.time 0 ≤ t) :
    S.time (S.stage t) ≤ t := by
  generalize he : S.stage t = n
  cases n with
  | zero => exact ht
  | succ k =>
    have hl : k < Nat.find (S.cover t) := by
      change k < S.stage t
      rw [he]
      exact Nat.lt_succ_self _
    exact le_of_not_gt (Nat.find_min (S.cover t) hl)

theorem SparseTimes.stage_mono (S : SparseTimes q) : Monotone S.stage := by
  intro s t h
  exact Nat.find_min' (S.cover s) (h.trans_lt (S.next t))

theorem SparseTimes.stage_top (S : SparseTimes q) : Tendsto S.stage atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (S.time n)] with t ht
  by_contra! h
  exact (S.next t).not_ge ((S.mono.monotone h).trans ht)

/-- Even on the larger prescribed multiplicative window, at most one
transition can occur. In particular the assertion holds up to time 2*s. -/
theorem SparseTimes.slow (S : SparseTimes q) {s t : ℝ} (hs : s ≤ t)
    (ht : t ≤ max 2 (q (S.stage s + 1)) * s) :
    S.stage s ≤ S.stage t ∧ S.stage t ≤ S.stage s + 1 := by
  refine ⟨S.stage_mono hs, Nat.find_min' (S.cover t) ?_⟩
  exact (ht.trans_lt (mul_lt_mul_of_pos_left (S.next s)
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _)))).trans_le
    (S.gap (S.stage s + 1))

def adjacent (F w : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (1-w n s) * F n s + w n s * F (n+1) s

def SparseTimes.mix (S : SparseTimes q) (F w : ℕ → ℝ → ℝ) (s : ℝ) : ℝ :=
  adjacent F w (S.stage s) s

theorem adjacent_bound {n : ℕ} {t a b : ℝ}
    (hw : w n t ∈ Icc (0:ℝ) 1)
    (h0 : 0 ≤ F n t ∧ t^2 * F n t ≤ a)
    (h1 : 0 ≤ F (n+1) t ∧ t^2 * F (n+1) t ≤ b) :
    0 ≤ t^2 * adjacent F w n t ∧ t^2 * adjacent F w n t ≤ a+b := by
  have hz := mul_nonneg (sq_nonneg t) h0.1
  have ho := mul_nonneg (sq_nonneg t) h1.1
  have he : t^2 * adjacent F w n t =
      (1-w n t)*(t^2 * F n t) + w n t*(t^2 * F (n+1) t) := by
    unfold adjacent
    ring
  rw [he]
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) hz) (mul_nonneg hw.1 ho),?_⟩
  exact add_le_add ((mul_le_of_le_one_left hz (sub_le_self _ hw.1)).trans h0.2)
    ((mul_le_of_le_one_left ho hw.2).trans h1.2)

theorem SparseTimes.measurable_mix (S : SparseTimes q)
    (hf : ∀ n, Measurable (F n)) (hw : ∀ n, Measurable (w n)) :
    Measurable (S.mix F w) := by
  have hm : Measurable (fun p : ℕ × ℝ => adjacent F w p.1 p.2) := by
    apply measurable_from_prod_countable_right
    intro n
    exact ((measurable_const.sub (hw n)).mul (hf n)).add ((hw n).mul (hf (n+1)))
  exact hm.comp (S.stage_mono.measurable.prodMk measurable_id)

/-- Choice of times is independent of the interpolation weights.
The weights need only be measurable and lie in the unit interval. -/
theorem diagonal_endpoint (q : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hf : ∀ n, Measurable (F n))
    (h : ∀ n, ∀ᶠ t in atTop, 0 ≤ F n t ∧ t^2 * F n t ≤ d n) :
    ∃ S : SparseTimes q, ∀ w : ℕ → ℝ → ℝ,
      (∀ n, Measurable (w n)) → (∀ n t, w n t ∈ Icc (0:ℝ) 1) →
      Tendsto (fun t => t^2 * S.mix F w t) atTop (𝓝 0) ∧
      (∀ᶠ s in atTop, IntegrableOn (S.mix F w) (Ioi s)) ∧
      Tendsto (scaledTail (S.mix F w)) atTop (𝓝 0) := by
  obtain ⟨S,hS⟩ := sparse_exists q h
  refine ⟨S,?_⟩
  intro w hw h01
  have he : ∀ᶠ t in atTop, 0 ≤ t^2 * S.mix F w t ∧
      t^2 * S.mix F w t ≤ d (S.stage t) + d (S.stage t + 1) := by
    filter_upwards [eventually_ge_atTop (S.time 0)] with t ht
    obtain ⟨h0,h1⟩ := hS (S.stage t) t (S.current ht)
    exact adjacent_bound (h01 (S.stage t) t) h0 h1
  have hz := (hd.comp S.stage_top).add ((hd.comp (tendsto_add_atTop_nat 1)).comp S.stage_top)
  rw [zero_add] at hz
  have hm : Tendsto (fun t => t^2 * S.mix F w t) atTop (𝓝 0) :=
    squeeze_zero' (he.mono fun _ h' => h'.1) (he.mono fun _ h' => h'.2) hz
  exact ⟨hm,critical_vanish (S.measurable_mix hf hw).aestronglyMeasurable hm⟩

#print axioms sparse_exists
#print axioms SparseTimes.cover
#print axioms SparseTimes.next
#print axioms SparseTimes.current
#print axioms SparseTimes.stage_mono
#print axioms SparseTimes.stage_top
#print axioms SparseTimes.slow
#print axioms adjacent_bound
#print axioms SparseTimes.measurable_mix
#print axioms diagonal_endpoint
end HBL.V7.Item50.TailTest
end

/-! A bound for the new residual, allowing the derivative of the weight
and a quadratic interpolation error. The switching time is chosen before
the final residual. It may depend on both neighbouring profiles. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.TailTest
variable {E : Type*} [NormedAddCommGroup E]

theorem fixed_correction_jump [NormedSpace ℝ E] (V : ℝ → E) (p : ℕ → E) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      t * ‖(V t + (t^2)⁻¹ • p (n+1)) - (V t + (t^2)⁻¹ • p n)‖) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t⁻¹ * ‖p (n+1)-p n‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const ‖p (n+1)-p n‖
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos ht 2))]
  field_simp

def switchCost (C t r : ℝ) : ℝ := C*(t*r) + C*(t*r)^2

theorem switchCost_zero {r : ℝ → ℝ} (C : ℝ)
    (hr : Tendsto (fun t => t * r t) atTop (𝓝 0)) :
    Tendsto (fun t => switchCost C t (r t)) atTop (𝓝 0) := by
  have h := (hr.const_mul C).add ((hr.pow 2).const_mul C)
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_add] at h
  exact h

theorem switchCost_estimate {C t r a z v : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hv : t*|v| ≤ C) (hz : z ≤ a + |v| * r + C*r^2) :
    t^2 * z ≤ t^2 * a + switchCost C t r := by
  unfold switchCost
  linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg t),
    mul_le_mul_of_nonneg_right hv (mul_nonneg ht hr)]

/-- In applications w is a cutoff, v its time derivative. A formula
for the full equation is needed only through this norm inequality. -/
def SwitchControl {q : ℕ → ℝ} (S : SparseTimes q) (C : ℝ)
    (R V : ℕ → ℝ → E) (Z : ℝ → E) (w v : ℕ → ℝ → ℝ) : Prop :=
  ∀ᶠ t in atTop, ∀ n, S.stage t = n →
    w n t ∈ Icc (0:ℝ) 1 ∧ t*|v n t| ≤ C ∧
      ‖Z t‖ ≤ adjacent (fun k s => ‖R k s‖) w n t +
        |v n t| * ‖V (n+1) t - V n t‖ + C * ‖V (n+1) t - V n t‖^2

theorem diagonal_with {d : ℕ → ℝ} {R V : ℕ → ℝ → E}
    {P : ℕ → ℝ → Prop} (hP : ∀ n, ∀ᶠ t in atTop, P n t)
    (q : ℕ → ℝ) (C : ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hR : ∀ n, ∀ᶠ t in atTop, t^2 * ‖R n t‖ ≤ d n)
    (hV : ∀ n, Tendsto (fun t => t * ‖V (n+1) t - V n t‖) atTop (𝓝 0)) :
    ∃ S : SparseTimes q, (∀ n t, S.time n ≤ t → P n t ∧ P (n+1) t) ∧
      ∀ Z w v, SwitchControl S C R V Z w v →
      Tendsto (fun t => t^2 * ‖Z t‖) atTop (𝓝 0) := by
  let e : ℕ → ℝ := fun n => 1 / ((n+1:ℕ):ℝ)
  have he : Tendsto e atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  have h (n : ℕ) : ∀ᶠ t in atTop,
      t^2 * ‖R n t‖ ≤ d n ∧ switchCost C t ‖V (n+1) t - V n t‖ < e n := by
    have hn : 0 < e n := by unfold e; positivity
    exact (hR n).and ((switchCost_zero (r := fun t => ‖V (n+1) t - V n t‖)
      C (hV n)).eventually (gt_mem_nhds hn))
  obtain ⟨S,hS⟩ := sparse_exists q (fun n => (h n).and (hP n))
  refine ⟨S,?_,?_⟩
  · intro n t ht
    have hs := hS n t ht
    exact ⟨hs.1.2,hs.2.2⟩
  intro Z w v hZ
  have hlim := ((hd.comp S.stage_top).add
    ((hd.comp (tendsto_add_atTop_nat 1)).comp S.stage_top)).add (he.comp S.stage_top)
  rw [zero_add,zero_add] at hlim
  refine squeeze_zero' (Eventually.of_forall fun t => mul_nonneg (sq_nonneg t) (norm_nonneg _))
    ?_ hlim
  filter_upwards [hZ,eventually_ge_atTop (S.time 0)] with t hz ht
  obtain ⟨hw,hv,hz'⟩ := hz (S.stage t) rfl
  obtain ⟨⟨⟨h0,hc⟩,_⟩,⟨h1,_⟩,_⟩ := hS (S.stage t) t (S.current ht)
  have hb := adjacent_bound (F := fun k s => ‖R k s‖) hw ⟨norm_nonneg _,h0⟩ ⟨norm_nonneg _,h1⟩
  exact (switchCost_estimate ((S.pos 0).le.trans ht) (norm_nonneg _) hv hz').trans
    (add_le_add hb.2 hc.le)

theorem diagonal_residual {d : ℕ → ℝ} {R V : ℕ → ℝ → E}
    (q : ℕ → ℝ) (C : ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hR : ∀ n, ∀ᶠ t in atTop, t^2 * ‖R n t‖ ≤ d n)
    (hV : ∀ n, Tendsto (fun t => t * ‖V (n+1) t - V n t‖) atTop (𝓝 0)) :
    ∃ S : SparseTimes q, ∀ Z w v, SwitchControl S C R V Z w v →
      Tendsto (fun t => t^2 * ‖Z t‖) atTop (𝓝 0) := by
  obtain ⟨S,_,hs⟩ := diagonal_with (P := fun _ _ => True)
    (fun _ => Eventually.of_forall fun _ => trivial) q C hd hR hV
  exact ⟨S,hs⟩

theorem diagonal_limits {d : ℕ → ℝ} {R V : ℕ → ℝ → E}
    (q : ℕ → ℝ) (C : ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hR : ∀ n, Tendsto (fun t => t^2 * ‖R n t‖) atTop (𝓝 (d n)))
    (hV : ∀ n, Tendsto (fun t => t * ‖V (n+1) t - V n t‖) atTop (𝓝 0)) :
    ∃ S : SparseTimes q, ∀ Z w v, SwitchControl S C R V Z w v →
      Tendsto (fun t => t^2 * ‖Z t‖) atTop (𝓝 0) := by
  let e : ℕ → ℝ := fun n => 1 / ((n+1:ℕ):ℝ)
  have he : Tendsto e atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  have ht := hd.add he
  rw [zero_add] at ht
  refine diagonal_residual q C ht ?_ hV
  intro n
  have hn := lt_add_of_pos_right (d n) (by unfold e; positivity : 0 < e n)
  filter_upwards [(hR n).eventually (gt_mem_nhds hn)] with t ht'
  exact ht'.le

#print axioms fixed_correction_jump
#print axioms switchCost_zero
#print axioms switchCost_estimate
#print axioms diagonal_with
#print axioms diagonal_residual
#print axioms diagonal_limits
end HBL.V7.Item50.TailTest
end

/-! The quadratic defect for a real time-dependent weight is automatic
for the Hartree polynomial of Item41. It is uniform on a bounded ball. -/
noncomputable section
open Set
namespace HBL.V7.Item50.TailTest
variable {E D P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

def interpolate (w : ℝ) (u v : E) := (1-w) • u + w • v
def interpolationDefect (f : E → E) (w : ℝ) (u v : E) :=
  interpolate w (f u) (f v) - f (interpolate w u v)

theorem interpolate_norm {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (u v : E) :
    ‖interpolate w u v‖ ≤ (1-w)*‖u‖ + w*‖v‖ := by
  unfold interpolate
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hw.2),abs_of_nonneg hw.1]

theorem interpolation_expansion (f : E → E) (w : ℝ) (u v : E) :
    interpolationDefect f w u v =
      interpolate w (Item41.remainder f (interpolate w u v) ((-w) • (v-u)))
        (Item41.remainder f (interpolate w u v) ((1-w) • (v-u))) := by
  let x := interpolate w u v
  have hu : x + (-w) • (v-u) = u := by
    unfold x interpolate
    simp only [neg_smul,sub_smul,one_smul,smul_sub]
    abel
  have hv : x + (1-w) • (v-u) = v := by
    unfold x interpolate
    simp only [sub_smul,one_smul,smul_sub]
    abel
  change (1-w) • f u + w • f v - f x =
    (1-w) • Item41.remainder f x ((-w) • (v-u)) +
    w • Item41.remainder f x ((1-w) • (v-u))
  unfold Item41.remainder
  rw [hu,hv,map_smul,map_smul]
  simp only [sub_smul,neg_smul,one_smul,smul_sub,smul_neg]
  abel

theorem hartree_interpolation (A : Item41.Factors E D P P)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ Icc (0:ℝ) 1, ∀ u v : E,
      ‖u‖ ≤ M → ‖v‖ ≤ M → ‖v-u‖ ≤ 1 →
        ‖interpolationDefect A.N w u v‖ ≤ C*(w*(1-w))*‖v-u‖^2 := by
  obtain ⟨C,hC,h⟩ := A.polynomial_control.remainder_bounds M hM
  refine ⟨C,hC,?_⟩
  intro w hw u v hu hv hsmall
  have h0 := sub_nonneg.mpr hw.2
  have hx : ‖interpolate w u v‖ ≤ M := by
    refine (interpolate_norm hw u v).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hu h0,mul_le_mul_of_nonneg_left hv hw.1]
  have hq : ‖(-w) • (v-u)‖ = w*‖v-u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hw.1]
  have hp : ‖(1-w) • (v-u)‖ = (1-w)*‖v-u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
  have hs : ‖(-w) • (v-u)‖ + ‖(1-w) • (v-u)‖ ≤ 1 := by
    rw [hq,hp]
    linarith only [hsmall]
  have hq' := (h _ _ _ hx hs).1
  rw [add_comm] at hs
  have hp' := (h _ _ _ hx hs).1
  rw [interpolation_expansion]
  refine (interpolate_norm hw _ _).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hq' h0)
    (mul_le_mul_of_nonneg_left hp' hw.1)).trans_eq ?_
  rw [hq,hp]
  ring

theorem hartree_residual_bound (A : Item41.Factors E D P P)
    {M : ℝ} (hM : 0 ≤ M) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ K ≤ C ∧ ∀ w ∈ Icc (0:ℝ) 1, ∀ v' : ℝ, ∀ u v r p B Z : E,
      ‖u‖ ≤ M → ‖v‖ ≤ M → ‖v-u‖ ≤ 1 → ‖B‖ ≤ ‖v-u‖ →
      Z = interpolate w r p + v' • B - interpolationDefect A.N w u v →
      ‖Z‖ ≤ (1-w)*‖r‖ + w*‖p‖ + |v'| * ‖v-u‖ + C*‖v-u‖^2 := by
  obtain ⟨c,hc,h⟩ := hartree_interpolation A hM
  refine ⟨max c K,hc.trans_le (le_max_left _ _),le_max_right _ _,?_⟩
  intro w hw v' u v r p B Z hu hv hs hB hZ
  have hd := h w hw u v hu hv hs
  have he : c * (w * (1-w)) ≤ max c K := by
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_of_le_one_right hc.le ((mul_le_of_le_one_right hw.1
      (sub_le_self _ hw.1)).trans hw.2)
  rw [hZ]
  refine (norm_sub_le _ _).trans (add_le_add ?_
    (hd.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))))
  refine (norm_add_le _ _).trans (add_le_add (interpolate_norm hw r p) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)

#print axioms interpolate_norm
#print axioms interpolation_expansion
#print axioms hartree_interpolation
#print axioms hartree_residual_bound
end HBL.V7.Item50.TailTest
end

/-! For the normalized equation, the time interpolation contributes
the derivative of the weight times the jump and the Hartree defect. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item50.TailTest
variable {E D P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem diagonal_hartree (A : Item41.Factors E D P P)
    {d : ℕ → ℝ} {R V : ℕ → ℝ → E}
    (q : ℕ → ℝ) (K : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ n, ∀ᶠ t in atTop, ‖V n t‖ ≤ M)
    (hd : Tendsto d atTop (𝓝 0))
    (hR : ∀ n, ∀ᶠ t in atTop, t^2 * ‖R n t‖ ≤ d n)
    (hV : ∀ n, Tendsto (fun t => t * ‖V (n+1) t - V n t‖) atTop (𝓝 0)) :
    ∃ S : SparseTimes q, ∀ (Z : ℝ → E) (w v : ℕ → ℝ → ℝ),
      (∀ᶠ t in atTop, ∀ n, S.stage t = n →
        w n t ∈ Icc (0:ℝ) 1 ∧ t*|v n t| ≤ K ∧
        ∃ B : E, ‖B‖ ≤ ‖V (n+1) t - V n t‖ ∧
          Z t = interpolate (w n t) (R n t) (R (n+1) t) + v n t • B -
            interpolationDefect A.N (w n t) (V n t) (V (n+1) t)) →
      Tendsto (fun t => t^2 * ‖Z t‖) atTop (𝓝 0) := by
  obtain ⟨C,_,hK,hb⟩ := hartree_residual_bound A hM K
  have h (n : ℕ) : ∀ᶠ t in atTop, ‖V n t‖ ≤ M ∧ ‖V (n+1) t - V n t‖ ≤ 1 := by
    filter_upwards [hm n,eventually_ge_atTop (1:ℝ),
      (hV n).eventually (gt_mem_nhds one_pos)] with t ht ht' ht''
    exact ⟨ht,(le_mul_of_one_le_left (norm_nonneg _) ht').trans ht''.le⟩
  obtain ⟨S,hS,hZ⟩ := diagonal_with h q C hd hR hV
  refine ⟨S,?_⟩
  intro Z w v he
  apply hZ Z w v
  filter_upwards [he,eventually_ge_atTop (S.time 0)] with t hh ht
  intro n hn
  obtain ⟨hw,hv,B,hB,heq⟩ := hh n hn
  obtain ⟨⟨hu,hs⟩,hu',_⟩ := hS n t (hn ▸ S.current ht)
  exact ⟨hw,hv.trans hK,hb _ hw _ _ _ _ _ B _ hu hu' hs hB heq⟩

#print axioms diagonal_hartree
end HBL.V7.Item50.TailTest
end

/-! Fixed neighbouring outer profiles can have a nonzero limiting
weighted jump. Only its upper bounds have to tend to zero with n. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item50.TailTest
variable {E D P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem switchCost_bound {C t r b : ℝ} (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (h : t*r ≤ b) :
    switchCost C t r ≤ C*b+C*b^2 :=
  add_le_add (mul_le_mul_of_nonneg_left h hC)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht hr) h 2) hC)

theorem diagonal_hartree_bounded (A : Item41.Factors E D P P)
    {d b : ℕ → ℝ} {R V : ℕ → ℝ → E}
    (q : ℕ → ℝ) (K : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ n, ∀ᶠ t in atTop, ‖V n t‖ ≤ M)
    (hd : Tendsto d atTop (𝓝 0))
    (hR : ∀ n, ∀ᶠ t in atTop, t^2 * ‖R n t‖ ≤ d n)
    (hb : Tendsto b atTop (𝓝 0))
    (hV : ∀ n, ∀ᶠ t in atTop, t * ‖V (n+1) t - V n t‖ ≤ b n) :
    ∃ S : SparseTimes q, ∀ (Z : ℝ → E) (w v : ℕ → ℝ → ℝ),
      (∀ᶠ t in atTop, ∀ n, S.stage t = n →
        w n t ∈ Icc (0:ℝ) 1 ∧ t*|v n t| ≤ K ∧
        ∃ B : E, ‖B‖ ≤ ‖V (n+1) t - V n t‖ ∧
          Z t = interpolate (w n t) (R n t) (R (n+1) t) + v n t • B -
            interpolationDefect A.N (w n t) (V n t) (V (n+1) t)) →
      Tendsto (fun t => t^2 * ‖Z t‖) atTop (𝓝 0) := by
  obtain ⟨C,hC,hK,hbound⟩ := hartree_residual_bound A hM K
  have h (n : ℕ) : ∀ᶠ t in atTop,
      ‖V n t‖ ≤ M ∧ t^2 * ‖R n t‖ ≤ d n ∧ b n ≤ t ∧
        t * ‖V (n+1) t - V n t‖ ≤ b n := by
    exact (hm n).and ((hR n).and ((eventually_ge_atTop (b n)).and (hV n)))
  obtain ⟨S,hS⟩ := sparse_exists q h
  refine ⟨S,?_⟩
  intro Z w v he
  have hcost := (hb.const_mul C).add ((hb.pow 2).const_mul C)
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_add] at hcost
  have hlim := ((hd.comp S.stage_top).add
    ((hd.comp (tendsto_add_atTop_nat 1)).comp S.stage_top)).add (hcost.comp S.stage_top)
  rw [zero_add,zero_add] at hlim
  refine squeeze_zero' (Eventually.of_forall fun t => mul_nonneg (sq_nonneg t) (norm_nonneg _))
    ?_ hlim
  filter_upwards [he,eventually_ge_atTop (S.time 0)] with t hh ht
  have ht' := (S.pos 0).trans_le ht
  obtain ⟨hw,hv,B,hB,heq⟩ := hh (S.stage t) rfl
  obtain ⟨⟨hu,h0,htb,hjump⟩,hu',h1,_⟩ := hS (S.stage t) t (S.current ht)
  have hs : ‖V (S.stage t+1) t - V (S.stage t) t‖ ≤ 1 :=
    le_of_mul_le_mul_left ((hjump.trans htb).trans_eq (mul_one t).symm) ht'
  have hz := hbound _ hw _ _ _ _ _ B _ hu hu' hs hB heq
  have hsw := switchCost_estimate ht'.le (norm_nonneg _) (hv.trans hK) hz
  have hmix := adjacent_bound (F := fun k s => ‖R k s‖) hw
    ⟨norm_nonneg _,h0⟩ ⟨norm_nonneg _,h1⟩
  exact hsw.trans (add_le_add hmix.2 (switchCost_bound hC.le ht'.le (norm_nonneg _) hjump))

#print axioms switchCost_bound
#print axioms diagonal_hartree_bounded
end HBL.V7.Item50.TailTest
end

/-! No two-sided evolution on all of E is required here. Only the actual
source family and its differences enter, and K may grow with S. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50.Moving
open Item49 Item50Terminal Item50PDE AtOrigin Item35
open Item50Energy (H)
variable {E D P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A choice of solutions to the linearized, inhomogeneous problem
on sources -R-Q(V,x). Input x and output solve(...) are independent. -/
structure Response (A : Item41.Factors E D P P) (B : Item41.Spatial E D P)
    (ν γ S K : ℝ) (V R : ℝ → E) where
  solve : (ℝ → E) → Paths E S
  lin : Paths E S → ℝ → E
  action : ∀ x : Paths E S, ‖x‖ ≤ 1 →
    let f := source A (Paths.ev S 1) R V x
    Fits ν γ (S+1) B A V R (Paths.ev S 1) lin (solve f) ∧
       ∀ s ≥ S+1, lin (solve f) s = f s
  zero : ∀ d : ℝ, 0 ≤ d → Bound S 1 R d →
    ‖solve (source A (Paths.ev S 1) R V 0)‖ ≤ K*d
  diff : ∀ x y : Paths E S, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    let f := source A (Paths.ev S 1) R V x
    let g := source A (Paths.ev S 1) R V y
    ∀ b : ℝ, 0 ≤ b → (∀ s ≥ S, s^((1:ℝ)+1)*‖f s - g s‖ ≤ b) →
      ‖solve f - solve g‖ ≤ K*b

variable [CompleteSpace E]
  {A : Item41.Factors E D P P} {B : Item41.Spatial E D P}
  {ν γ S K M d : ℝ} {V R : ℝ → E}

theorem uniform_radius (A : Item41.Factors E D P P) (hM : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ S K d : ℝ, 1 ≤ S → 1 ≤ K → 0 ≤ d → K^2*d ≤ ε →
    ∀ V R : ℝ → E, (∀ s ≥ S, ‖V s‖ ≤ M) → Bound S 1 R d →
    ∀ p : Response A B ν γ S K V R,
    ∃ x : Paths E S, ‖x‖ ≤ 2*K*d ∧
      Fits ν γ (S+1) B A V R (Paths.ev S 1) p.lin x ∧
      ∀ s ≥ S+1, R s + p.lin x s + A.Q (V s) (Paths.ev S 1 s x) = 0 := by
  obtain ⟨C,hC,hq⟩ := A.weighted_remainder M hM
  refine ⟨min (1/4) (1/(8*C)), by positivity,?_⟩
  intro S K d hS hK hd hsmall V R hv hR p
  let r := 2*K*d
  have hk := one_pos.trans_le hK
  have hs := one_pos.trans_le hS
  have hr : 0 ≤ r := by unfold r; positivity
  have hr2 : r+r ≤ 1 := by
    have he := mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith) hd
    unfold r
    linarith only [he,hsmall.trans (min_le_left _ _)]
  have h1 : r ≤ 1 := by linarith only [hr,hr2]
  have hm : r+r ≤ S^(1:ℝ) := by rw [Real.rpow_one]; exact hr2.trans hS
  have hl : K*(C*S^((1:ℝ)-1)*(r+r)) ≤ 1/2 := by
    have he := (le_div_iff₀ (by positivity : 0 < 8*C)).mp
      (hsmall.trans (min_le_right _ _))
    rw [sub_self,Real.rpow_zero,mul_one]
    unfold r
    linarith only [he]
  let T := fun x => p.solve (source A (Paths.ev S 1) R V x)
  have hz : ‖T 0‖ ≤ r/2 := (p.zero d hd hR).trans_eq (by unfold r; ring)
  have lip (x y : Paths E S) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖T x - T y‖ ≤ 1/2*‖x-y‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hl (norm_nonneg (x-y)))
    rw [mul_assoc K]
    apply p.diff x y (hx.trans h1) (hy.trans h1) _ (by positivity)
    intro s h
    have hxy := Paths.upper (m := 1) hs s h (x-y)
    rw [map_sub] at hxy
    have hu := (hq hs h (le_refl (1:ℝ)) hm _ _ _ (hv s h)
      ((Paths.upper hs s h x).trans hx) ((Paths.upper hs s h y).trans hy) hxy).2
    unfold source
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact hu
  obtain ⟨x,⟨hx,hx'⟩,_⟩ := ball_contraction T hr hz lip
  obtain ⟨hf,he⟩ := p.action x (hx.trans h1)
  change Fits ν γ (S+1) B A V R (Paths.ev S 1) p.lin (T x) at hf
  rw [hx'] at hf
  refine ⟨x,hx,hf,?_⟩
  intro s h
  have he' : p.lin (T x) s = source A (Paths.ev S 1) R V x s := he s h
  rw [hx'] at he'
  rw [he',source,← add_sub_assoc,add_neg_cancel,zero_sub,neg_add_cancel]

theorem restricted_existence {g : H} {h J : H2}
    (hν : 1 < ν) (hA : B.Realizes A)
    (Wg : E →L[ℝ] H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (B.field a) (W₂ a))
    (ho : ⟪J,groundL⟫ = 0)
    (htr : ∀ᶠ T : ℝ in 𝓝[>] 0, Asymptotic T ν γ (Item14.lift T ν γ (path B V)) g h J)
    (hM : 0 ≤ M) (hb : ∀ᶠ s in atTop, ‖V s‖ ≤ M)
    (hr : Tendsto (fun s => s^2 * ‖R s‖) atTop (𝓝 0))
    (hK : 1 ≤ K)
    (response : ∀ S₀ : ℝ, ∃ S ≥ S₀, Nonempty (Response A B ν γ S K V R)) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀, Blowup T ν γ g h J := by
  obtain ⟨ε,hε,run⟩ := uniform_radius (B := B) (ν := ν) (γ := γ) A hM
  obtain ⟨e,he,hg⟩ := endpoint_bound hr
  have hk := he.const_mul (K^2)
  rw [mul_zero] at hk
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp
    (((eventually_ge_atTop (1:ℝ)).and hb).and (hg.and (hk.eventually (gt_mem_nhds hε))))
  obtain ⟨S,hS,⟨p⟩⟩ := response s₀
  obtain ⟨⟨hs,_⟩,⟨hd,hR⟩,hδ⟩ := hs₀ S hS
  obtain ⟨x,_,hf,hres⟩ := run S K (e S) hs hK hd hδ.le V R
    (fun s h => (hs₀ s (hS.trans h)).1.2) hR p
  obtain ⟨b,hb',hclock⟩ := Item47.whole_interval hν (S+1)
  obtain ⟨a,ha,hin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp htr
  refine ⟨min a b,lt_min ha hb',?_⟩
  intro T hT
  have hc := hclock T ⟨hT.1,hT.2.trans_le (min_le_right _ _)⟩
  have ht := hin (show T ∈ Ioo 0 a from ⟨hT.1,hT.2.trans_le (min_le_left _ _)⟩)
  have heq := to_physical hν hc hA hf hres
  exact finish hT.1 hν heq
    (corrected_packet hT.1 hν (le_refl (1:ℝ)) hs hc hf heq Wg hw W₂ hw₂ ht) ho

#print axioms uniform_radius
#print axioms restricted_existence
end HBL.V7.Item50.Moving
end
