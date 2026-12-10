import HBL.V7.Original50Construction

/-! The actual Cartesian Laplacian of the same corrected field.
The second derivative gains one factor of frequency, still dominated
by the weight on the normalized path. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace HBL.V7.Item50
open Item14 Item50Terminal Item50PDE

abbrev H2 := MeasureTheory.Lp ℂ 2 (volume : Measure Item14.X)

def Lap (f : Item14.Field) (z : H2) : Prop :=
  ∀ᵐ y : Item14.X, z y = Laplacian.laplacian f y

theorem lap_square (v : H2) : (∫ y : Item14.X, ‖v y‖ ^ 2) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem ground_lap_mem :
    MemLp (Laplacian.laplacian Item50Bubble.ground) 2 (volume : Measure Item14.X) := by
  change MemLp (Laplacian.laplacian Item14.ground) 2 (volume : Measure Item14.X)
  apply (memLp_two_iff_integrable_sq_norm
    Item14.ground_laplacian_continuous.aestronglyMeasurable).mpr
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Item14.X)) (r := 10)
    (by norm_num [Item14.X])
  apply (hi.const_mul (9 : ℝ)).congr
  filter_upwards with x
  have h := eq_neg_of_add_eq_zero_left (ground_stationary_all x)
  rw [ground_hartree_all] at h
  rw [h, norm_neg, norm_mul, Complex.norm_ofNat, norm_pow, ground_norm,
    mul_pow, ← pow_mul, show (5:ℕ)*2 = 2*5 by decide, pow_mul,
    HBL.Modulation.Monopole.bubble_sq, show -(10:ℝ)/2 = -(5:ℝ) by norm_num,
    Real.rpow_neg (by positivity), show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast,inv_pow]
  ring

theorem wave_lap_scale (f : Item14.Field) (hf : ContDiff ℝ 2 f) (k θ : ℝ) (y : Item14.X) :
    Laplacian.laplacian (wave f k θ) y =
      phase θ * (Real.sqrt k : ℂ) * (k : ℂ)^2 * Laplacian.laplacian f (k • y) := by
  have he : wave f k θ = scaled k θ f := by
    funext z
    unfold wave scaled phase
    rw [smul_eq_mul, Complex.real_smul, mul_comm Complex.I, ← mul_assoc]
  rw [he, lap_scale _ _ _ hf]

theorem wave_lap_add (f g : Item14.Field) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (k θ : ℝ) (y : Item14.X) :
    Laplacian.laplacian (wave (f+g) k θ) y =
      Laplacian.laplacian (wave f k θ) y + Laplacian.laplacian (wave g k θ) y := by
  have hfg : ContDiff ℝ 2 (f + g) := hf.add hg
  rw [wave_lap_scale (f + g) hfg, hf.contDiffAt.laplacian_add hg.contDiffAt,
    wave_lap_scale f hf, wave_lap_scale g hg, mul_add]

theorem wave_lap_norm (f : Item14.Field) (hf : ContDiff ℝ 2 f) (v : H2) (hv : Lap f v)
    (k θ : ℝ) (hk : 0 < k) :
    ∃ u : H2, Lap (wave f k θ) u ∧ ‖u‖ = k * ‖v‖ := by
  have hm : StronglyMeasurable (fun y : Item14.X => v (k • y)) :=
    (Lp.stronglyMeasurable v).comp_measurable
      (show Measurable (fun y : Item14.X => k • y) by fun_prop)
  have he : MemLp (fun y : Item14.X => v (k • y)) 2 (volume : Measure Item14.X) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    have hi : Integrable (fun y => ‖v y‖^2) := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v v
    exact hi.comp_smul hk.ne'
  have hs : ∀ᵐ y : Item14.X, v (k • y) = Laplacian.laplacian f (k • y) := by
    apply ae_of_ae_map (f := fun y : Item14.X => k • y)
      (p := fun y => v y = Laplacian.laplacian f y) (by fun_prop)
    rw [Measure.map_addHaar_smul volume hk.ne']
    exact Measure.ae_smul_measure hv _
  let a := phase θ * (Real.sqrt k : ℂ) * (k : ℂ)^2
  let u : H2 := (he.const_mul a).toLp _
  have hu : ∀ᵐ y : Item14.X, u y = a * v (k • y) := (he.const_mul a).coeFn_toLp
  refine ⟨u,?_,?_⟩
  · unfold Lap
    filter_upwards [hu,hs] with y hy hy'
    rw [hy,hy',wave_lap_scale f hf]
  · have hd : ∀ᵐ y : Item14.X, ‖u y‖^2 = k^5 * ‖v (k • y)‖^2 := by
      filter_upwards [hu] with y hy
      rw [hy]
      unfold a
      simp only [norm_mul,norm_pow,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos hk,mul_pow,Real.sq_sqrt hk.le]
      ring
    have eq : ‖u‖^2 = (k*‖v‖)^2 := by
      rw [← lap_square u,integral_congr_ae hd,integral_const_mul,
        Measure.integral_comp_smul_of_nonneg volume (fun y => ‖v y‖^2) k (hR := hk.le),
        show Module.finrank ℝ Item14.X = 3 by simp [Item14.X],smul_eq_mul,lap_square v]
      field_simp
    exact (sq_eq_sq₀ (norm_nonneg u) (mul_nonneg hk.le (norm_nonneg v))).mp eq

theorem make_lap_path (T ν γ : ℝ) (hν : 1 < ν) :
    ∃ B : ℝ → H2, ∀ t ∈ Ico 0 T, Lap (Core T ν γ t) (B t) := by
  have hg : ContDiff ℝ 2 Item50Bubble.ground := Item14.ground_smooth
  have each (t : ℝ) : ∃ v : H2, t ∈ Ico 0 T → Lap (Core T ν γ t) v := by
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨ha,hk⟩ := scale_formula hν ht.2
      have hp : 0 < freq T ν t := hk.symm ▸ inv_pos.mpr ha
      obtain ⟨u,hu,_⟩ := wave_lap_norm _ hg (ground_lap_mem.toLp _)
        ground_lap_mem.coeFn_toLp _ (γ*Real.log (T-t)) hp
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose B hb using each
  exact ⟨B,hb⟩

#print axioms lap_square
#print axioms ground_lap_mem
#print axioms wave_lap_scale
#print axioms wave_lap_add
#print axioms wave_lap_norm
#print axioms make_lap_path

variable {E D P X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T ν γ S m : ℝ} {M : Item41.Spatial E D P} {A : Item41.Factors E D P P}
    {V R : ℝ → E} {ev : ℝ → X →L[ℝ] E} {L : X → ℝ → E} {x : X}

theorem physical_lap_add (hν : 1 < ν)
    (hc : ∀ t ∈ Ico 0 T, S ≤ Item47.clock T ν t)
    (hf : Fits ν γ S M A V R ev L x) (t : ℝ) (ht : t ∈ Ico 0 T)
    (y : Item14.X) :
    Laplacian.laplacian (physical T ν γ M V ev x t) y =
      Laplacian.laplacian (lift T ν γ (path M V) t) y +
        Laplacian.laplacian (lift T ν γ (path M (fun s => ev s x)) t) y := by
  have h1 := (hf.base _ (hc t ht)).2
  have h2 := (hf.variation _ (hc t ht)).2
  rw [physical, path_add, wave_eq _ _ _ _ _ hν ht.2,
    wave_eq (path M V) _ _ _ _ hν ht.2,
    wave_eq (path M (fun s => ev s x)) _ _ _ _ hν ht.2]
  exact wave_lap_add _ _ h1 h2 _ _ y

theorem realized_lap (hν : 1 < ν)
    (hc : ∀ t ∈ Ico 0 T, S ≤ Item47.clock T ν t)
    (hf : Fits ν γ S M A V R ev L x)
    (W : E →L[ℝ] H2) (hw : ∀ a : E, Lap (M.field a) (W a)) :
    ∃ c : ℝ → H2, ∀ t ∈ Ico 0 T,
      Lap (lift T ν γ (path M (fun s => ev s x)) t) (c t) ∧
      ‖c t‖ = freq T ν t * ‖W (ev (Item47.clock T ν t) x)‖ := by
  have each (t : ℝ) : ∃ v : H2, t ∈ Ico 0 T →
      Lap (lift T ν γ (path M (fun s => ev s x)) t) v ∧
      ‖v‖ = freq T ν t * ‖W (ev (Item47.clock T ν t) x)‖ := by
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨ha,hk⟩ := scale_formula hν ht.2
      have hp : 0 < freq T ν t := hk.symm ▸ inv_pos.mpr ha
      have hq := (hf.variation _ (hc t ht)).2
      obtain ⟨u,h1,h2⟩ := wave_lap_norm _ hq _ (hw (ev (Item47.clock T ν t) x))
        _ (γ*Real.log (T-t)) hp
      refine ⟨u,fun _ => ⟨?_,h2⟩⟩
      rw [wave_eq _ _ _ _ _ hν ht.2]
      exact h1
    · exact ⟨0,fun h => (ht h).elim⟩
  choose c h using each
  exact ⟨c,h⟩

theorem lap_rate (hν : 1 < ν) {s : ℝ} (hs : 0 < s) (W : E →L[ℝ] H2) (v : E)
    {b : ℝ} (hb : s^m * ‖v‖ ≤ b) :
    PhysicalReturn.lam ν s * ‖W v‖ ≤
      (2*ν)^Original38.exponent ν * (‖W‖*b) * s^(-(m-Original38.exponent ν)) := by
  have hp : 0 < 2*ν := by linarith
  have hm := Real.rpow_pos_of_pos hs m
  have h : ‖W v‖ ≤ ‖W‖*b / s^m := by
    rw [le_div_iff₀ hm, mul_comm]
    apply (mul_le_mul_of_nonneg_left (W.le_opNorm _) hm.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg W)
  unfold PhysicalReturn.lam
  rw [Real.mul_rpow hp.le hs.le, neg_sub, Real.rpow_sub hs]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤
    (2*ν)^Original38.exponent ν * s^Original38.exponent ν)).trans
  exact le_of_eq (by ring)

theorem return_lap (hT : 0 < T) (hν : 1 < ν) (hm : 1 ≤ m) (hS : 1 ≤ S)
    (hc : ∀ t ∈ Ico 0 T, S ≤ Item47.clock T ν t)
    (hf : Fits ν γ S M A V R ev L x)
    (he : ∀ s ≥ S, s^m * ‖ev s x‖ ≤ ‖x‖)
    (W : E →L[ℝ] H2) (hw : ∀ a : E, Lap (M.field a) (W a))
    (base B : ℝ → H2) (g : H2)
    (hb : ∀ t ∈ Ico 0 T, Lap (lift T ν γ (path M V) t) (base t))
    (hg : Tendsto (fun t => base t - B t) (𝓝[<] T) (𝓝 g)) :
    ∃ U : ℝ → H2, (∀ t ∈ Ico 0 T, Lap (physical T ν γ M V ev x t) (U t)) ∧
      Tendsto (fun t => U t - B t) (𝓝[<] T) (𝓝 g) := by
  obtain ⟨c,hd⟩ := realized_lap hν hc hf W hw
  have hlim : Tendsto c (𝓝[<] T) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hm' : 0 < m - Original38.exponent ν := by
      linarith [(Original38.exponent_range hν).2.2]
    have hu := ((tendsto_rpow_neg_atTop hm').const_mul
      ((2*ν)^Original38.exponent ν * (‖W‖*‖x‖))).comp (Item47.clock_limit hν T)
    rw [mul_zero] at hu
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
    filter_upwards [self_mem_nhdsWithin,hi.eventually (lt_mem_nhds hT)] with t ht hp
    have h : t ∈ Ico 0 T := ⟨le_of_lt hp,ht⟩
    have hs := one_pos.trans_le (hS.trans (hc t h))
    rw [(hd t h).2]
    exact lap_rate hν hs W _ (he _ (hc t h))
  refine ⟨fun t => base t + c t,?_,?_⟩
  · intro t ht
    have h0 := hb t ht
    have h1 := (hd t ht).1
    unfold Lap at h0 h1 ⊢
    filter_upwards [Lp.coeFn_add (base t) (c t),h0,h1] with y h hb' hc'
    rw [h,Pi.add_apply,hb',hc',physical_lap_add hν hc hf t ht]
  · simpa only [add_sub_right_comm,add_zero] using hg.add hlim

#print axioms physical_lap_add
#print axioms realized_lap
#print axioms lap_rate
#print axioms return_lap
end HBL.V7.Item50
end

/-! A scalar test of the linear flow suffices for regularity of the mild
correction. The state space may use higher spatial regularity. We never
differentiate the correction as a path with values in that space. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace HBL.V7.Item50
open Item49 Item50PDE

namespace ScalarTest
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Along any sequence the normalized increments of a family of
observations are uniformly bounded, by pointwise differentiability. -/
theorem quotients {a : Z → E →L[ℝ] ℂ} {z : Z}
    (ha : ∀ v : E, DifferentiableAt ℝ (fun y => a y v) z)
    (u : ℕ → Z) (hu : Tendsto u atTop (𝓝 z)) :
    ∃ K : ℝ, ∀ n, ‖‖u n - z‖⁻¹ • (a (u n) - a z)‖ ≤ K := by
  let L := fun n => ‖u n - z‖⁻¹ • (a (u n) - a z)
  apply banach_steinhaus (g := L)
  intro v
  obtain ⟨C,hC,h⟩ := (ha v).isBigO_sub.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually h.bound)
  obtain ⟨B,hB⟩ := ((Set.finite_Iio N).image (fun n => ‖L n v‖)).bddAbove
  refine ⟨max B C,fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hB (show ‖L n v‖ ∈ (fun k => ‖L k v‖) '' Iio N from ⟨n,hn,rfl⟩)).trans
      (le_max_left _ _)
  · apply le_max_of_le_right
    change ‖‖u n - z‖⁻¹ • (a (u n) v - a z v)‖ ≤ C
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases hz : u n = z
    · simpa only [hz,sub_self,norm_zero,inv_zero,zero_mul] using hC.le
    · rw [inv_mul_le_iff₀ (norm_sub_pos_iff.mpr hz),mul_comm _ C]
      exact hN n hn

/-- The interaction of two increments is of smaller order. The moving
vector is only continuous, and the observations are tested one vector
at a time. -/
theorem cross {a : Z → E →L[ℝ] ℂ} {q : Z → E} {z : Z}
    (ha : ∀ v : E, DifferentiableAt ℝ (fun y => a y v) z)
    (hq : ContinuousAt q z) :
    HasFDerivAt (fun y => (a y - a z) (q y - q z)) (0 : Z →L[ℝ] ℂ) z := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [sub_self,zero_apply,sub_zero]
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  obtain ⟨K,hK⟩ := quotients ha u hu
  have ht : Tendsto (fun n => K * ‖q (u n) - q z‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,norm_zero,mul_zero] using
      (((hq.tendsto.comp hu).sub_const (q z)).norm.const_mul K)
  change Tendsto (fun n => ‖u n - z‖⁻¹ * ‖(a (u n) - a z) (q (u n) - q z)‖) atTop (𝓝 0)
  refine squeeze_zero (fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (fun n => ?_) ht
  have h := (‖u n - z‖⁻¹ • (a (u n) - a z)).le_opNorm (q (u n) - q z)
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (hK n) (norm_nonneg _)))
  rw [smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]

theorem freeze {a : ℝ → E →L[ℝ] ℂ} {q : ℝ → E} {s : ℝ} {g z : ℂ}
    (ha : ∀ v : E, DifferentiableAt ℝ (fun t => a t v) s)
    (hq : ContinuousAt q s)
    (hg : HasDerivAt (fun t => a t (q s)) g s)
    (hd : HasDerivAt (fun t => a t (q t)) z s) :
    HasDerivAt (fun t => a s (q t)) (z - g) s := by
  have h0 : HasDerivAt (fun t => (a t - a s) (q t - q s)) 0 s :=
    (cross ha hq).hasDerivAt
  have h := ((hd.sub hg).sub h0).add_const (a s (q s))
  rw [sub_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  simp only [Pi.sub_apply,sub_apply,map_sub]
  abel

#print axioms quotients
#print axioms cross
#print axioms freeze
end ScalarTest

section
variable {E D P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S m μ e C s ν γ : ℝ} {F : Split E S m μ e C}
  {M : Item41.Spatial E D P} {A : Item41.Factors E D P P}
  {U : ℝ → E →L[ℝ] E} {V R f q : ℝ → E}

/-- Joint differentiability follows by applying the same increment
estimate to spatial evaluations and the time-dependent vector. -/
theorem ScalarTest.joint (sp : ∀ v : E, ContDiff ℝ 2 (M.field v))
    (hq : ContinuousAt q s) (y : Item14.X)
    (ht : DifferentiableAt ℝ (fun t => M.e y (q t)) s) :
    Item14.JointRegular (path M q) s y := by
  let a := fun z : ℝ × Item14.X => M.e z.2
  let b := fun z : ℝ × Item14.X => q z.1
  have ha (v : E) : DifferentiableAt ℝ (fun z => a z v) (s,y) :=
    ((sp v).differentiable (by norm_num) y).comp (f := Prod.snd) (s,y) differentiableAt_snd
  have hb : ContinuousAt b (s,y) := hq.comp (f := Prod.fst) continuousAt_fst
  have h0 := (ScalarTest.cross ha hb).differentiableAt
  have h1 : DifferentiableAt ℝ (fun z => a (s,y) (b z)) (s,y) :=
    ht.comp (f := Prod.fst) (s,y) differentiableAt_fst
  have h := ((h1.add (ha (b (s,y)))).sub_const (a (s,y) (b (s,y)))).add h0
  have heq : (fun z => a z (b z)) =
      (fun z => a (s,y) (b z) + a z (b (s,y)) - a (s,y) (b (s,y)) +
        (a z - a (s,y)) (b z - b (s,y))) := by
    funext z
    rw [sub_apply,map_sub,map_sub]
    abel
  change DifferentiableAt ℝ (fun z => a z (b z)) (s,y)
  rw [heq]
  exact h

theorem Generator.observed (h : Generator ν γ M A F U V)
    (sp : ∀ v : E, ContDiff ℝ 2 (M.field v)) (hc : FlowCont F)
    (hf : Ct S m f) (hq : EqOn q (F.D f) (Ici S)) (hs : S < s) (y : Item14.X) :
    Item14.JointRegular (path M q) s y ∧
    M.e y (f s - U s (q s)) =
      free ν γ (path M q) s y + M.e y (A.linearPart (V s) (q s)) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨L,R',hL,hl,hu,b,c,he,hi,_,hg⟩ := hk s hs y
  obtain ⟨g,hder,hsp⟩ := hg (q s) (sp _)
  have ha (v : E) : DifferentiableAt ℝ (fun t => k.test L R' b c t v) s :=
    (hg v (sp v)).choose_spec.1.differentiableAt
  have hcont : ContinuousAt q s := ((hc.cont hf).continuousAt (Ici_mem_nhds hs)).congr
    (hq.symm.eventuallyEq_of_mem (Ici_mem_nhds hs))
  have hd := ScalarTest.freeze ha hcont hder (k.derivative hc hf hq hL hl hu b c)
  rw [he] at hd
  refine ⟨ScalarTest.joint sp hcont y hd.differentiableAt,?_⟩
  have hd' : deriv (fun t => path M q t y) s =
      b (F.V R' s (f s)) + c (F.U L s (f s)) - g := hd.deriv
  rw [map_sub,free,hd',mul_sub,hi,hsp]
  unfold path
  ring

#print axioms ScalarTest.joint
#print axioms Generator.observed

end

variable {E D P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S m μ e C ν γ : ℝ}

structure ClassicalData (ν γ : ℝ) (B : Item41.Spatial E D P)
    (V R : ℝ → E) (S : ℝ) : Prop where
  sp : ∀ v : E, ContDiff ℝ 2 (B.field v)
  base : ∀ s ≥ S+1, Regular (path B V) s
  error : ∀ s ≥ S+1, ∀ y, B.e y (R s) = Item14.normalizedResidual ν γ (path B V) s y

theorem ClassicalData.matched {B : Item41.Spatial E D P} {A : Item41.Factors E D P P}
    {F : Split E S m μ e C} {U : ℝ → E →L[ℝ] E} {V R : ℝ → E}
    (h : ClassicalData ν γ B V R S) (c : FlowCont F) (gen : Generator ν γ B A F U V) :
    Matched ν γ B A F U V R := by
  intro x hx
  have ho := fun s (hs : S < s) => gen.observed h.sp c hx.1
    (q := fun t => Paths.ev S m t x) (fun t ht => hx.2 t ht) hs
  refine ⟨h.base,?_,h.error,?_⟩
  · intro s hs
    exact ⟨fun y => (ho s (by linarith) y).1,h.sp _⟩
  · intro s hs y
    have hgt : S < s := by linarith
    unfold lin
    rw [Paths.recover c gen.law hx (show s ∈ Ici S from hgt.le)]
    exact (ho s hgt y).2

#print axioms ClassicalData.matched
end HBL.V7.Item50
end

/-! The self-similar radiation trace uses two spatial derivatives only.
No estimate on the Euler derivative in time is needed to return a
transient to physical coordinates. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item47
open Item35 Item40 PhysicalReturn

theorem ss_rates {ν q s : ℝ} (hν : 1 < ν) (hs : 1 ≤ s)
    {f : ℝ → ℂ} (hf : valid f) :
    let u := back ν s (Item36.profile f q ν s)
    valid u ∧
    hNorm u 1 = Item36.tau ν s ^ q * hNorm f 1 ∧
    hNorm u 2 = Item36.tau ν s ^ (q-1/2) * hNorm f 2 := by
  have hv : 0 < ν := by linarith
  have hp : 0 < s := by linarith
  have ht : 0 < Item36.tau ν s := by unfold Item36.tau; positivity
  have hr : Item36.Regular f := ⟨fun r h => (hf.1 r h).1,fun r h => (hf.1 r h).2⟩
  have hd := (Item36.dilation_derivs (a := Item36.tau ν s ^ (q+ν/2))
    hr (Real.rpow_pos_of_pos ht ν)).1
  have he := Item36.scale_norm (q := q) hr hf.2 hν hs
  have hpr : valid (Item36.profile f q ν s) :=
    ⟨fun r h => ⟨hd.d r h,hd.dd r h⟩,fun j hj => (he j hj).1⟩
  obtain ⟨hl,_,h₁,h₂⟩ := scaling hν hs hpr
  refine ⟨back_valid hν hs hpr,h₁.trans ?_,h₂.trans ?_⟩
  · simpa using (he 1 (.inl rfl)).2
  · have hl' : lam ν s = Item36.tau ν s ^ (-(1:ℝ)/2-ν) := by
      rw [hl,← (Original38.physical_scale hν hp).2,inv_inv]
      unfold Item36.tau
      rw [neg_div]
    rw [hl',(he 2 (.inr rfl)).2,← mul_assoc,← Real.rpow_add ht]
    congr 2
    push_cast
    ring

theorem ss_decays_sharp {ν q : ℝ} (hν : 1 < ν) (hq : 1/2 < q)
    {f : ℝ → ℂ} (hf : valid f) :
    Decays (fun s => back ν s (Item36.profile f q ν s)) := by
  refine ⟨?_,?_⟩
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    exact (ss_rates (q := q) hν hs hf).1
  have hv : 0 < ν := by linarith
  have ht : Tendsto (Item36.tau ν) atTop (𝓝 0) := by
    exact (tendsto_rpow_neg_atTop (show 0 < 1/(2*ν) by positivity)).comp
      (tendsto_id.atTop_mul_const' (by positivity : 0 < 2*ν) |>.congr fun s => mul_comm s _)
  have he (p C : ℝ) (hp : 0 < p) :
      Tendsto (fun s => Item36.tau ν s ^ p * C) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using (ht.rpow_const (p := p) (Or.inr hp.le)).mul_const C
  have h := (he q (hNorm f 1) (by linarith)).add (he (q-1/2) (hNorm f 2) (by linarith))
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => Real.sqrt_nonneg _
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  obtain ⟨_,h1,h2⟩ := ss_rates (q := q) hν hs hf
  exact (xNorm_add _).trans (add_le_add h1.le h2.le)

theorem ss_decays {ν q : ℝ} (hν : 1 < ν) (hq : ν/2 ≤ q)
    {f : ℝ → ℂ} (hf : valid f) :
    Decays (fun s => back ν s (Item36.profile f q ν s)) :=
  ss_decays_sharp hν (by linarith) hf

theorem ss_decays_iff {ν q : ℝ} (hν : 1 < ν)
    {f : ℝ → ℂ} (hf : valid f) (h2 : 0 < hNorm f 2) :
    Decays (fun s => back ν s (Item36.profile f q ν s)) ↔ 1/2 < q := by
  refine ⟨fun h => ?_,fun hq => ss_decays_sharp hν hq hf⟩
  by_contra! hq
  obtain ⟨s,hs,hd⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (h.2.eventually (gt_mem_nhds h2))).exists
  have hn : 0 < ν := by linarith
  have hp : 0 < s := by linarith
  have ht : 0 < Item36.tau ν s := by unfold Item36.tau; positivity
  have ht' : Item36.tau ν s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (neg_nonpos.mpr (by positivity))
  have hw : 1 ≤ Item36.tau ν s ^ (q-1/2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht' (by linarith)
  let u := back ν s (Item36.profile f q ν s)
  have hu : 0 ≤ energy u 1 := by
    unfold energy
    apply integral_nonneg
    intro r
    unfold density
    split <;> positivity
  have hle : hNorm f 2 ≤ xNorm u := by
    calc
      _ ≤ Item36.tau ν s ^ (q-1/2) * hNorm f 2 := le_mul_of_one_le_left h2.le hw
      _ = hNorm u 2 := (ss_rates (q := q) hν hs hf).2.2.symm
      _ ≤ xNorm u := Real.sqrt_le_sqrt (le_add_of_nonneg_left hu)
  exact (not_lt.mpr hle) hd

/-- The far-field exponent threshold for the spatial return is 7/2.
There is no third derivative in this sufficient criterion. -/
theorem ss_valid_of_spatial {f : ℝ → ℂ} {d C : ℝ}
    (hr : Item36.Regular f) (hc : ContinuousOn (deriv (deriv f)) (Ioi 0))
    (hd : 7/2 < d) (hC : 0 < C)
    (he : ∀ r : ℝ, 0 < r → ‖f r‖ ≤ C*(r+1)^(-d) ∧
      ‖deriv f r‖ ≤ C*(r+1)^(1-d) ∧
      ‖deriv (deriv f) r‖ * r ≤ C*(r+1)^(3-d)) :
    valid f := by
  refine ⟨fun r h => ⟨hr.d r h,hr.dd r h⟩,
    Item36.of_symbol (p := d-3) (C := C) (by linarith) ⟨hr,hc,?_⟩⟩
  intro r h
  obtain ⟨a,b,c⟩ := he r h
  have hp : 1 ≤ r+1 := by linarith
  rw [show -(d-3) = 3-d by ring]
  refine ⟨a.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) hC.le),?_,c⟩
  apply (mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ r+1)).trans
  rw [mul_assoc,← Real.rpow_add_one (by linarith : r+1 ≠ 0)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) hC.le

theorem ss_valid_of_osc {f : ℝ → ℂ} {d C : ℝ}
    (hf : Item36.OscSymbol f d C) (hd : 7/2 < d) (hC : 0 < C) : valid f := by
  apply ss_valid_of_spatial hf.toRegular
    (fun r hr => (hf.ddd r hr).continuousAt.continuousWithinAt) hd hC
  intro r hr
  obtain ⟨a,b,c,_⟩ := hf.estimates r hr
  exact ⟨a,b,c⟩

theorem ss_valid_of_log {f : ℝ → ℂ} {d C : ℝ} {L : ℕ}
    (hf : Item36.LogOscSymbol f d C L) (hd : 7/2 < d) (hC : 0 < C) : valid f := by
  let ε := (d - 7/2)/2
  obtain ⟨D,hD,hlog⟩ := Item35.absorb_log L ε (by unfold ε; linarith)
  apply ss_valid_of_spatial (d := d-ε) (C := C*D) hf.toRegular
    (fun r hr => (hf.ddd r hr).continuousAt.continuousWithinAt)
    (by unfold ε; linarith) (by positivity)
  intro r hr
  have he (a b : ℝ) (hab : b = a+ε) :
      C*(r+1)^a*(1+Real.log (r+1))^L ≤ C*D*(r+1)^b := by
    refine (mul_le_mul_of_nonneg_left (hlog (r+1) (by linarith))
      (by positivity : 0 ≤ C*(r+1)^a)).trans ?_
    rw [hab, Real.rpow_add (by linarith : 0 < r+1)]
    exact le_of_eq (by ring)
  obtain ⟨u,v,w,_⟩ := hf.estimates r hr
  exact ⟨u.trans (he _ _ (by ring)),v.trans (he _ _ (by ring)),
    w.trans (he _ _ (by ring))⟩

theorem ss_unsubtracted_log {ν q C : ℝ} {L : ℕ} {f : ℝ → ℂ}
    (hν : 1 < ν) (hq : ν/2 ≤ q)
    (hf : Item36.LogOscSymbol f (2*q+5/2) C L) (hC : 0 < C) :
    Decays (fun s => back ν s (Item36.profile f q ν s)) :=
  ss_decays hν hq (ss_valid_of_log hf (by linarith) hC)

inductive ReturnTerm (ν : ℝ) : Field → Prop
| old {F : Field} (h : Transient ν F) : ReturnTerm ν F
| ss (q : ℝ) (f : ℝ → ℂ) (hq : 1/2 < q) (hf : valid f) :
    ReturnTerm ν (fun s => back ν s (Item36.profile f q ν s))
| phase {F : Field} (z : ℝ → ℂ) (hz : ∀ s, ‖z s‖ = 1) (h : ReturnTerm ν F) :
    ReturnTerm ν (oscillate z F)

theorem ReturnTerm.decays {ν : ℝ} (hν : 1 < ν) {F : Field} (h : ReturnTerm ν F) :
    Decays F := by
  induction h with
  | old h => exact h.decays hν
  | ss q f hq hf => exact ss_decays_sharp hν hq hf
  | phase z hz _ ih => exact ih.oscillate hz

#print axioms ss_rates
#print axioms ss_decays_sharp
#print axioms ss_decays
#print axioms ss_decays_iff
#print axioms ss_valid_of_spatial
#print axioms ss_valid_of_osc
#print axioms ss_valid_of_log
#print axioms ss_unsubtracted_log
#print axioms ReturnTerm.decays
end HBL.V7.Item47
end

/-! The one-dimensional energies of item 35 control the actual gradient
and Laplacian of the same complex field on the punctured space. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace HBL.V7.Item50
open Item35 Item40 Item50Terminal
open Item50Energy (H X)
namespace AtOrigin

def rad (f : ℝ → ℂ) (x : X) := f ‖x‖
def polar := (3:ℝ) * (volume : Measure X).real (Metric.ball 0 1)
def cost := Real.sqrt (16 * polar)

theorem polar_pos : 0 ≤ polar := by
  unfold polar
  exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg

theorem polar_eq (F : ℝ → ℝ) :
    (∫ x : X, F ‖x‖) = polar * ∫ r in Ioi (0:ℝ), r^2 * F r := by
  have hd : Module.finrank ℝ X = 3 := by simp [X]
  simpa [hd,smul_eq_mul,nsmul_eq_mul,polar,mul_assoc] using
    (integral_fun_norm_addHaar (μ := (volume : Measure X)) F)

variable {f : ℝ → ℂ}

theorem radial_grad (hf : valid f) (x : X) (hx : x ≠ 0) :
    ‖grad (rad f) x‖^2 = ‖deriv f ‖x‖‖^2 := by
  have hh := norm_pos_iff.mpr hx
  have hn := Item19.cartesian_radial_hasFDerivAt (fun r => r) x hx differentiableAt_id
  simp only [deriv_id'',one_div] at hn
  have h := (hf.1 _ hh).1.hasDerivAt.hasFDerivAt.comp x hn
  have he (i : Fin 3) : grad (rad f) x i = (‖x‖⁻¹ * x i) • deriv f ‖x‖ := by
    change fderiv ℝ (f ∘ fun y : X => ‖y‖) x (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,
      EuclideanSpace.inner_basisFun_real]
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [he,norm_smul, Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,inv_pow]
  rw [← Finset.sum_mul,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq,
    inv_mul_cancel₀ (pow_ne_zero _ hh.ne'),one_mul]

theorem radial_lap (hf : valid f) (x : X) (hx : x ≠ 0)
    (hc : ContDiffAt ℝ 2 (rad f) x) :
    Laplacian.laplacian (rad f) x =
      deriv (deriv f) ‖x‖ + (2 / ‖x‖ : ℝ) • deriv f ‖x‖ := by
  have hp := norm_pos_iff.mpr hx
  have ht (a : ℂ →L[ℝ] ℝ) :
      a (Laplacian.laplacian (rad f) x) =
      a (deriv (deriv f) ‖x‖ + (2 / ‖x‖ : ℝ) • deriv f ‖x‖) := by
    have h (r : ℝ) (hr : 0 < r) :
        HasDerivAt (a ∘ f) (a (deriv f r)) r :=
      a.hasFDerivAt.comp_hasDerivAt _ (hf.1 r hr).1.hasDerivAt
    have h2 : HasDerivAt (deriv (a ∘ f)) (a (deriv (deriv f) ‖x‖)) ‖x‖ := by
      apply (a.hasFDerivAt.comp_hasDerivAt _ (hf.1 _ hp).2.hasDerivAt).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hp] with r hr using (h r hr).deriv
    change (a ∘ Laplacian.laplacian (rad f)) x = _
    rw [← hc.laplacian_CLM_comp_left]
    change Laplacian.laplacian (fun z : X => (a ∘ f) ‖z‖) x = _
    rw [Item19.cartesian_laplacian_radial _ (fun r hr => (h r hr).differentiableAt) _ hx
      h2.differentiableAt,h2.deriv,(h _ hp).deriv,map_add,map_smul,smul_eq_mul]
  exact Complex.ext (ht Complex.reCLM) (ht Complex.imCLM)

theorem radial_lap_bound (hf : valid f) :
    (∫ r in Ioi (0:ℝ), r^2 *
      ‖deriv (deriv f) r + (2 / r : ℝ) • deriv f r‖^2) ≤ 8 * energy f 2 := by
  unfold energy
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun r =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) ((hf.2 2 (Or.inr rfl)).const_mul _) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  have hp : 0 < r := hr
  have ht : r * ‖deriv (deriv f) r + (2 / r : ℝ) • deriv f r‖ ≤
      ‖deriv (deriv f) r‖ * r + 2 * ‖deriv f r‖ := by
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp.le).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2 / r)]
    exact le_of_eq (by field_simp)
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) ht 2).trans
  simp only [Item35.density,show (2:ℕ) ≠ 1 by decide, ↓reduceIte]
  nlinarith [sq_nonneg (‖deriv (deriv f) r‖ * r - 2 * ‖deriv f r‖),
    sq_nonneg (‖deriv (deriv f) r‖ * r)]

def Off (v : Item14.Field) := ∀ x : X, x ≠ 0 → ContDiffAt ℝ 2 v x

structure Pair (v : Item14.Field) (g : H) (h : H2) : Prop where
  smooth : Off v
  fst : Gradient v g
  snd : Lap v h

theorem Pair.sub {u v : Item14.Field} {g g' : H} {h h' : H2}
    (hu : Pair u g h) (hv : Pair v g' h') :
    Pair (u-v) (g-g') (h-h') := by
  refine ⟨fun x hx => (hu.smooth x hx).sub (hv.smooth x hx),?_,?_⟩
  · have ha := hu.fst
    have hb := hv.fst
    unfold Gradient at ha hb ⊢
    filter_upwards [ha,hb,Lp.coeFn_sub g g',Measure.ae_ne (volume : Measure X) 0]
      with x a b c hx
    rw [c,Pi.sub_apply,a,b]
    have h1 := ((hu.smooth x hx).differentiableAt (by norm_num)).hasFDerivAt
    have h2 := ((hv.smooth x hx).differentiableAt (by norm_num)).hasFDerivAt
    ext i
    change _ - _ = fderiv ℝ (u-v) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
    rw [(h1.sub h2).fderiv]
    rfl
  · have ha := hu.snd
    have hb := hv.snd
    unfold Lap at ha hb ⊢
    filter_upwards [ha,hb,Lp.coeFn_sub h h',Measure.ae_ne (volume : Measure X) 0]
      with x a b c hx
    rw [c,Pi.sub_apply,a,b,(hu.smooth x hx).laplacian_sub (hv.smooth x hx)]

theorem radial_pair {u : Item14.Field} {g : H} {h : H2} (hp : Pair u g h)
    (hf : valid f) (he : ∀ x : X, x ≠ 0 → u x = f ‖x‖) :
    ‖g‖ + ‖h‖ ≤ cost * xNorm f := by
  have idn (x : X) (hx : x ≠ 0) : u =ᶠ[𝓝 x] rad f := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using he y hy
  have hg : ‖g‖^2 = polar * energy f 1 := by
    rw [← Item50Mass.square]
    have h1 := hp.fst
    unfold Gradient at h1
    have hs : (∫ x : X, ‖g x‖^2) = ∫ x : X, (fun r => ‖deriv f r‖^2) ‖x‖ := by
      apply integral_congr_ae
      filter_upwards [h1,Measure.ae_ne (volume : Measure X) 0] with x hx hx0
      rw [hx,show grad u x = grad (rad f) x from by
        unfold grad
        rw [(idn x hx0).fderiv_eq (𝕜 := ℝ)]]
      exact radial_grad hf x hx0
    rw [hs,polar_eq (fun r => ‖deriv f r‖^2)]
    simp [energy,Item35.density,mul_pow,mul_comm]
  have hl : ‖h‖^2 ≤ polar * (8 * energy f 2) := by
    rw [← lap_square]
    have h1 := hp.snd
    unfold Lap at h1
    have hs : (∫ x : X, ‖h x‖^2) = ∫ x : X,
        (fun r => ‖deriv (deriv f) r + (2 / r : ℝ) • deriv f r‖^2) ‖x‖ := by
      apply integral_congr_ae
      filter_upwards [h1,Measure.ae_ne (volume : Measure X) 0] with x hx hx0
      rw [hx,(laplacian_congr_nhds (idn x hx0)).eq_of_nhds,
        radial_lap hf x hx0 ((hp.smooth x hx0).congr_of_eventuallyEq (idn x hx0).symm)]
    rw [hs,polar_eq (fun r => ‖deriv (deriv f) r + (2 / r : ℝ) • deriv f r‖^2)]
    exact mul_le_mul_of_nonneg_left (radial_lap_bound hf) polar_pos
  have en (j : ℕ) : 0 ≤ energy f j := by
    apply integral_nonneg
    intro r
    change (0:ℝ) ≤ Item35.density f j r
    unfold Item35.density
    split <;> positivity
  have h0 := polar_pos
  apply le_of_sq_le_sq _ (by unfold cost xNorm; positivity)
  rw [mul_pow,cost,xNorm,Real.sq_sqrt (by positivity),Real.sq_sqrt (add_nonneg (en 1) (en 2))]
  nlinarith [mul_nonneg h0 (en 1),sq_nonneg (‖g‖ - ‖h‖)]

#print axioms polar_pos
#print axioms polar_eq
#print axioms radial_grad
#print axioms radial_lap
#print axioms radial_lap_bound
#print axioms Pair.sub
#print axioms radial_pair
end AtOrigin
end HBL.V7.Item50
end

/-! Simultaneous endpoint convergence on a single scalar terminal
representative. Both L² vectors are computed from the same physical path. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace HBL.V7.Item50
open Item50Energy (H X)
open Item50Terminal Item50PDE AtOrigin Item35 Item40

theorem regular_wave {f : Item14.Field} (hf : ContDiff ℝ 2 f) (k θ : ℝ) :
    ContDiff ℝ 2 (wave f k θ) := by
  let L : X →L[ℝ] X := k • ContinuousLinearMap.id ℝ X
  exact (hf.comp L.contDiff).const_smul (Real.sqrt k) |>.const_smul (Complex.exp ((θ:ℂ)*Complex.I))

theorem core_regular (T ν γ t : ℝ) : ContDiff ℝ 2 (Core T ν γ t) :=
  regular_wave (f := Item50Bubble.ground) Item14.ground_smooth _ _

structure TerminalData (w : ℝ → ℂ) (g : H) (h : H2) : Prop where
  finite : valid w
  pair : Pair (rad w) g h

def ShapeAt (ν γ : ℝ) (v : Item14.Flow) (w : ℝ → ℂ) (F : Item47.Field) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∀ T t : ℝ, t < T → Item47.clock T ν t = s →
    ∀ y : X, y ≠ 0 → Item14.lift T ν γ v t y =
      Core T ν γ t y + w ‖y‖ + F s ‖y‖

variable {T ν γ S m : ℝ} {g : H} {h : H2} {w : ℝ → ℂ} {F : Item47.Field}
  {E D P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Item41.Spatial E D P} {V R : ℝ → E}

theorem data_pair (hν : 1 < ν) (hc : ∀ t ∈ Ico 0 T, S ≤ Item47.clock T ν t)
    (hs : ∀ s ≥ S, ContDiff ℝ 2 (M.field (V s)))
    (W : E →L[ℝ] H) (hw : ∀ a, Gradient (M.field a) (W a))
    (Z : E →L[ℝ] H2) (hz : ∀ a, Lap (M.field a) (Z a)) :
    ∃ (U : ℝ → H) (D₀ : ℝ → H2), ∀ t ∈ Ico 0 T,
      Pair (Item14.lift T ν γ (path M V) t) (U t) (D₀ t) := by
  have h0 (t : ℝ) : ∃ (u : H) (d : H2), t ∈ Ico 0 T →
      Pair (Item14.lift T ν γ (path M V) t) u d := by
    by_cases ht : t ∈ Ico 0 T
    · have hsp := hs _ (hc t ht)
      obtain ⟨ha,hk⟩ := scale_formula hν ht.2
      have hp : 0 < freq T ν t := hk.symm ▸ inv_pos.mpr ha
      obtain ⟨u,hg,_⟩ := wave_isometry _ (hsp.differentiable (by norm_num))
        _ (hw (V (Item47.clock T ν t))) _ (γ*Real.log (T-t)) hp
      obtain ⟨d,hd,_⟩ := wave_lap_norm _ hsp _ (hz (V (Item47.clock T ν t)))
        _ (γ*Real.log (T-t)) hp
      refine ⟨u,d,fun _ => ?_⟩
      rw [wave_eq _ _ _ _ _ hν ht.2]
      exact ⟨fun _ _ => (regular_wave hsp _ _).contDiffAt,hg,hd⟩
    · exact ⟨0,0,fun hm => (ht hm).elim⟩
  choose u d hu using h0
  exact ⟨u,d,hu⟩

theorem two_limits {v : Item14.Flow} {U B : ℝ → H} {Z C : ℝ → H2}
    (hT : 0 < T) (hν : 1 < ν)
    (hp : ∀ t ∈ Ico 0 T, Pair (Item14.lift T ν γ v t) (U t) (Z t))
    (hb : ∀ t ∈ Ico 0 T, Pair (Core T ν γ t) (B t) (C t))
    (hw : TerminalData w g h) (hr : ShapeAt ν γ v w F) (hd : Item47.Decays F) :
    Tendsto (fun t => U t - B t) (𝓝[<] T) (𝓝 g) ∧
    Tendsto (fun t => Z t - C t) (𝓝[<] T) (𝓝 h) := by
  have hl := Item47.clock_limit hν T
  have hh : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[<] T, ‖U t-B t-g‖ + ‖Z t-C t-h‖ ≤
      cost * xNorm (F (Item47.clock T ν t)) := by
    filter_upwards [self_mem_nhdsWithin,hh.eventually (lt_mem_nhds hT),
      hl.eventually hr,hl.eventually hd.1] with t ht h0 hi hv
    have ht' : t ∈ Ico 0 T := ⟨le_of_lt h0,ht⟩
    refine radial_pair (((hp t ht').sub (hb t ht')).sub hw.pair) hv ?_
    intro y hy
    rw [Pi.sub_apply,Pi.sub_apply,hi T t ht'.2 rfl y hy,rad]
    abel
  have hz := (hd.2.comp hl).const_mul cost
  rw [mul_zero] at hz
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (he.mono fun _ hle => (le_add_of_nonneg_right (norm_nonneg _)).trans hle) hz
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (he.mono fun _ hle => (le_add_of_nonneg_left (norm_nonneg _)).trans hle) hz

#print axioms regular_wave
#print axioms core_regular
#print axioms data_pair
#print axioms two_limits
end HBL.V7.Item50
end

/-! From a prescribed radial decomposition to actual L² derivative
limits. The same correction and the same time are used in both norms. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.V7.Item50
open Item50Energy (H X)
open Item50Terminal Item50PDE AtOrigin Item35 Item40

structure Along (T ν γ : ℝ) (u : Item14.Flow) (g : H) (h : H2)
    (U B : ℝ → H) (Z C : ℝ → H2) : Prop where
  actual : ∀ t ∈ Ico 0 T, Pair (u t) (U t) (Z t)
  bubble : ∀ t ∈ Ico 0 T, Pair (Core T ν γ t) (B t) (C t)
  gradLim : Tendsto (fun t => U t-B t) (𝓝[<] T) (𝓝 g)
  lapLim : Tendsto (fun t => Z t-C t) (𝓝[<] T) (𝓝 h)

def TwoNorm (T ν γ ε δ : ℝ) (w : ℝ → ℂ) (g : H) (h : H2) : Prop :=
  TerminalData w g h ∧
  ∃ (u : Item14.Flow) (U B : ℝ → H) (Z C : ℝ → H2) (W : H),
    Gradient Item50Bubble.ground W ∧ W ≠ 0 ∧ equation T u ∧
    Along T ν γ u g h U B Z C ∧
    (∀ t ∈ Ico 0 T, Radial (u t) ∧
      Pair (u t - Core T ν γ t) (U t-B t) (Z t-C t) ∧
      ‖U t - B t‖ + ‖Z t - C t‖ < δ ∧ ‖U t‖ ≤ ‖W‖ + δ ∧
      |Item50Potential.energy (u t) (U t) - Item50Potential.energy Item50Bubble.ground W| < ε) ∧
    (∀ v : H, ¬ Tendsto U (𝓝[<] T) (𝓝 v)) ∧
    (∀ L : ℝ, T ≤ L → ContinuousOn U (Ico 0 L) → L = T) ∧
    ∀ φ : X → ℝ, Continuous φ → ∀ K : ℝ, (∀ y, |φ y| ≤ K) →
      Tendsto (fun t => ∫ y, φ y * ‖U t y‖^2) (𝓝[<] T)
        (𝓝 (φ 0 * ‖W‖^2 + ∫ y, φ y * ‖g y‖^2))

variable {T ν γ S m ε δ : ℝ} {g : H} {h : H2} {w : ℝ → ℂ} {F : Item47.Field}
  {E D P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Item41.Spatial E D P} {V R : ℝ → E} {A : Item41.Factors E D P P}
  {L₀ : Paths E S → ℝ → E} {x : Paths E S}

theorem corrected_limits
    (hT : 0 < T) (hν : 1 < ν) (hm : 1 ≤ m) (hs : 1 ≤ S)
    (hc : ∀ t ∈ Ico 0 T, S+1 ≤ Item47.clock T ν t)
    (hf : Fits ν γ (S+1) M A V R (Paths.ev S m) L₀ x)
    (heq : equation T (physical T ν γ M V (Paths.ev S m) x))
    (W : E →L[ℝ] H) (hw : ∀ a, Gradient (M.field a) (W a))
    (Y : E →L[ℝ] H2) (hy : ∀ a, Lap (M.field a) (Y a))
    (ht : TerminalData w g h) (hr : ShapeAt ν γ (path M V) w F)
    (hd : Item47.Decays F) :
    ∃ (U B : ℝ → H) (Z C : ℝ → H2),
      Along T ν γ (physical T ν γ M V (Paths.ev S m) x) g h U B Z C := by
  have hs' : 1 ≤ S+1 := by linarith
  have he (s : ℝ) (hss : S+1 ≤ s) : s^m * ‖Paths.ev S m s x‖ ≤ ‖x‖ :=
    Paths.upper (one_pos.trans_le hs) s (by linarith) x
  obtain ⟨base,base₂,hbase⟩ := data_pair (V := V) hν hc
    (fun s h0 => (hf.base s h0).2) W hw Y hy
  obtain ⟨W₀,_,hW₀⟩ := Item50Bubble.profile.2
  obtain ⟨B,hB⟩ := make_path _ Item50Bubble.profile.1 W₀ hW₀ T ν γ hν
  obtain ⟨C,hC⟩ := make_lap_path T ν γ hν
  have hb (t : ℝ) (h0 : t ∈ Ico 0 T) : Pair (Core T ν γ t) (B t) (C t) :=
    ⟨fun _ _ => (core_regular T ν γ t).contDiffAt,hB t h0,hC t h0⟩
  obtain ⟨h1,h2⟩ := two_limits hT hν hbase hb ht hr hd
  obtain ⟨U,hu,_,hU⟩ := return_gradient hT hν (one_pos.trans_le hm) hs' hc hf he W hw
    base B g (fun t h0 => (hbase t h0).fst) h1
  obtain ⟨Z,hz,hZ⟩ := return_lap hT hν hm hs' hc hf he Y hy
    base₂ C h (fun t h0 => (hbase t h0).snd) h2
  exact ⟨U,B,Z,C,fun t h0 => ⟨fun _ _ => (heq t h0).1.2.1.contDiffAt,
    hu t h0,hz t h0⟩,hb,hU,hZ⟩

theorem close_at_time {Q : Item14.Field → H → Prop}
    {U B : ℝ → H} {Z C : ℝ → H2}
    (hT : 0 < T) (hν : 1 < ν) (ht : TerminalData w g h)
    (hQ : EnergyDomain M Q) (hd : Radius Q ε δ)
    (heq : equation T (physical T ν γ M V (Paths.ev S m) x))
    (ha : Along T ν γ (physical T ν γ M V (Paths.ev S m) x) g h U B Z C)
    (hs : ∀ t ∈ Ico 0 T, ‖U t - B t‖ + ‖Z t - C t‖ < δ) :
    TwoNorm T ν γ ε δ w g h := by
  obtain ⟨W,hwn,hwg⟩ := Item50Bubble.profile.2
  have hB := fun t ht' => (ha.bubble t ht').fst
  have hterm := terminal (γ := γ) hT hν _ Item50Bubble.profile.1 W hwn hwg B
    (fun t => U t - B t) g hB ha.gradLim
  simp only [add_sub_cancel] at hterm
  refine ⟨ht,_,U,B,Z,C,W,hwg,hwn,heq,ha,?_,hterm.2.1,
    fun _ hl hj => maximal hT hterm.2.1 hl hj,hterm.2.2⟩
  intro t h0
  have hsmall := (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t h0).le
  refine ⟨?_,(ha.actual t h0).sub (ha.bubble t h0),hs t h0,
    (hterm.1 t h0).trans (add_le_add le_rfl hsmall),?_⟩
  · rw [physical,wave_eq _ _ _ _ _ hν h0.2]
    intro y z hz
    unfold wave corrected path
    rw [hQ.radial _ (freq T ν t • y) (freq T ν t • z) (by rw [norm_smul,norm_smul,hz])]
  · obtain ⟨ha',hk⟩ := scale_formula hν h0.2
    have hk' : 0 < freq T ν t := hk.symm ▸ inv_pos.mpr ha'
    let v := V (Item47.clock T ν t) + Paths.ev S m (Item47.clock T ν t) x
    let θ := γ*Real.log (T-t)
    have eid : physical T ν γ M V (Paths.ev S m) x t = wave (M.field v) (freq T ν t) θ :=
      wave_eq _ _ _ _ _ hν h0.2
    have hu := (ha.actual t h0).fst
    rw [eid] at hu ⊢
    obtain ⟨h1,h2,h3⟩ := hQ.closed v _ θ hk' (U t) (B t) hu (hB t h0)
    exact hd W hwg _ θ hk' _ _ _ (hB t h0) h1 h2 h3 hsmall

#print axioms corrected_limits
#print axioms close_at_time
end HBL.V7.Item50
end

/-! Shortening the lifetime by translation leaves the scale, phase and
terminal field unchanged. The two derivative errors are small uniformly. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.V7.Item50
open Item50PDE Item50Terminal Item50Energy AtOrigin Item35

def shift (a T t : ℝ) : ℝ := a-(T-t)

theorem shift_limit (a T : ℝ) :
    Tendsto (shift a T) (𝓝[<] T) (𝓝[<] a) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := (remaining_time T).mono_right nhdsWithin_le_nhds
    have hh := (tendsto_const_nhds (x := a)).sub h
    rw [sub_zero] at hh
    exact hh
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_lt_self a (sub_pos.mpr (show t < T from ht))

theorem shift_core (a T ν γ t : ℝ) : Core a ν γ (shift a T t) = Core T ν γ t := by
  simp only [Core, freq, Item47.clock,shift,sub_sub_cancel]

theorem shift_lift (a T ν γ t : ℝ) (v : Item14.Flow) :
    Item14.lift a ν γ v (shift a T t) = Item14.lift T ν γ v t := by
  simp only [Item14.lift,Item14.scale,Item14.clock,Item14.angle,shift,sub_sub_cancel]

theorem shorten {a ν γ δ : ℝ} {g : H} {h : H2} {v : Item14.Flow}
    {U B : ℝ → H} {Z C : ℝ → H2}
    (ha : 0 < a) (hp : Along a ν γ (Item14.lift a ν γ v) g h U B Z C)
    (hl : ‖g‖ + ‖h‖ < δ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a ∧ ∀ T ∈ Ioo 0 b,
      Along T ν γ (Item14.lift T ν γ v) g h (U ∘ shift a T) (B ∘ shift a T)
        (Z ∘ shift a T) (C ∘ shift a T) ∧
      ∀ t ∈ Ico 0 T, ‖U (shift a T t) - B (shift a T t)‖ +
        ‖Z (shift a T t) - C (shift a T t)‖ < δ := by
  have ht := hp.gradLim.norm.add hp.lapLim.norm
  obtain ⟨r,hr,small⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (ht.eventually (gt_mem_nhds hl))
  refine ⟨min a (a-r),lt_min ha (sub_pos.mpr hr),min_le_left _ _,?_⟩
  intro T hT
  have h1 := hT.2.trans_le (min_le_left _ _)
  have h2 := hT.2.trans_le (min_le_right _ _)
  have hi (t : ℝ) (h : t ∈ Ico 0 T) :
      shift a T t ∈ Ico 0 a ∧ shift a T t ∈ Ioo r a := by
    obtain ⟨h3,h4⟩ := h
    unfold shift
    constructor <;> constructor <;> linarith
  refine ⟨⟨?_,?_,hp.gradLim.comp (shift_limit a T),hp.lapLim.comp (shift_limit a T)⟩,?_⟩
  · intro t ht'
    have hu := hp.actual _ (hi t ht').1
    rw [shift_lift] at hu
    exact hu
  · intro t ht'
    have hb := hp.bubble _ (hi t ht').1
    rw [shift_core] at hb
    exact hb
  · exact fun t ht' => small (hi t ht').2

#print axioms shift_limit
#print axioms shift_core
#print axioms shift_lift
#print axioms shorten
end HBL.V7.Item50
end

/-! The end-to-end theorem assumes profile data and properties of the
linear flow only. No regularity of an unknown solution or correction is
included in its inputs. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item46 Item49 Original38 Item35 Item50PDE AtOrigin

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D P Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace Ω]
  {d₀ ν κ θ M H₀ p N μ C q e J L γ : ℝ} {z : Radiation}
  {V₀ : Op E} {K₀ W : ℝ → Op E}

theorem two_norm_from_profile (A : Item41.Factors E D P P)
    (G : Hessian E Ω d₀ ν κ p z V₀ K₀ W) (Z : Exterior z ν θ M H₀)
    (hν : 1 < ν) (hk : 0 ≤ κ) (hH : 0 ≤ H₀) (hq : 0 ≤ q) (hc : 0 < C)
    (he : 0 < e) (hL : 0 ≤ L)
    (hN : 2 < N) (hg : μ+4*C*q < N-1)
    (U : ℝ → Op E) (hU : ∀ᶠ s in atTop, ‖U s‖ ≤ q/s + J*shortSize ν κ z V₀ K₀ W s)
    {R₀ : Item47.Field} (hr : Item45.errorBound R₀ N)
    (B : Item41.Spatial E D P) (hA : B.Realizes A) (γ : ℝ)
    (Wg : E →L[ℝ] Item50Energy.H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a, Lap (B.field a) (W₂ a))
    {Q : Item14.Field → Item50Energy.H → Prop}
    (hd : EnergyDomain B Q) {δ ε : ℝ} (hRad : Radius Q ε δ) :
    ∃ m : ℝ, 1 ≤ m ∧ μ < m ∧ m+1 < N ∧
      ∀ᶠ S : ℝ in atTop, 1 ≤ S ∧ 2*m-μ ≤ e*S ∧
        ∀ F : Split E S m μ e C, FlowCont F →
        ContinuousOn U (Ici S) → ∀ V R : ℝ → E,
        (∀ s ≥ S, ‖V s‖ ≤ L) → (∀ s ≥ S, ‖R s‖ ≤ xNorm (R₀ s)) →
        ContinuousOn V (Ici S) → ContinuousOn R (Ici S) →
        Generator ν γ B A F U V → ClassicalData ν γ B V R S →
        ∀ (w : ℝ → ℂ) (g : Item50Energy.H) (h : H2),
          TerminalData w g h → ∀ d : ℝ, cost*xNorm w < d → d ≤ δ →
          ∀ (n : ℕ) (f : Fin n → Item47.Field), (∀ i, Item47.ReturnTerm ν (f i)) →
          ShapeAt ν γ (path B V) w (∑ i, f i) →
          ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀, TwoNorm T ν γ ε d w g h := by
  obtain ⟨m,hm,hmu,hN',go⟩ := construct A G Z hν hk hH hq hc he hL hN hg U hU hr B hA γ
  refine ⟨m,hm,hmu,hN',?_⟩
  filter_upwards [go 1 one_pos] with S hS
  refine ⟨hS.1,hS.2.1,?_⟩
  intro F c hu V R hv hR vc rc gen bg w g h data d hsmall hd' n f hterms hshape
  have ht := (radial_pair data.pair data.finite (fun _ _ => rfl)).trans_lt hsmall
  have hsum := Item47.decays_sum Finset.univ f (fun i _ => (hterms i).decays hν)
  obtain ⟨x,_,hf,_,heq⟩ := hS.2.2 F c gen.law hu V R hv hR vc rc (bg.matched c gen)
  obtain ⟨b,hb,hclock⟩ := Item47.whole_interval hν (S+1)
  let a := b/2
  have ha : a ∈ Ioo 0 b := ⟨half_pos hb,half_lt_self hb⟩
  obtain ⟨U₀,B₀,Z₀,C₀,hpath⟩ := corrected_limits ha.1 hν hm hS.1
    (hclock a ha) hf (heq a (hclock a ha)) Wg hw W₂ hw₂ data hshape hsum
  obtain ⟨T₀,hT₀,hTa,hgo⟩ := shorten (v := corrected B V (Paths.ev S m) x) ha.1 hpath ht
  have rd : Radius Q ε d := by
    intro z hz k θ hk' u z₁ z₂ h₁ h₂ h₃ h₄ h₅
    exact hRad z hz k θ hk' u z₁ z₂ h₁ h₂ h₃ h₄ (h₅.trans hd')
  refine ⟨T₀,hT₀,?_⟩
  intro T hT
  have ht' : T ∈ Ioo 0 b := ⟨hT.1,hT.2.trans (hTa.trans_lt ha.2)⟩
  obtain ⟨ha',hs'⟩ := hgo T hT
  exact close_at_time hT.1 hν data hd rd (heq T (hclock T ht')) ha' hs'

#print axioms two_norm_from_profile
end HBL.V7.Item50
end

/-! A quantitative criterion with all the data chosen before the exact
solution is constructed. A separate problem is to provide such a family. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item46 Item49 Original38 Item35 Item50PDE AtOrigin
open Item50Energy (H)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {ν γ : ℝ}

/-- This is a condition on the approximate orbit and the linear equation.
The order and constants can vary with the required tolerance. -/
structure LinearData (Ω : Type*) [MeasurableSpace Ω]
    (A : Item41.Factors E D P P) (B : Item41.Spatial E D P) (ν γ N : ℝ)
    (V : ℝ → E) (R₀ : Item47.Field) where
  d₀ : ℝ
  κ : ℝ
  θ : ℝ
  M : ℝ
  H₀ : ℝ
  p : ℝ
  μ : ℝ
  C : ℝ
  q : ℝ
  e : ℝ
  J : ℝ
  L : ℝ
  z : Radiation
  V₀ : Op E
  K₀ : ℝ → Op E
  W : ℝ → Op E
  U : ℝ → Op E
  G : Hessian E Ω d₀ ν κ p z V₀ K₀ W
  ext : Exterior z ν θ M H₀
  hk : 0 ≤ κ
  hH : 0 ≤ H₀
  hq : 0 ≤ q
  hc : 0 < C
  he : 0 < e
  hL : 0 ≤ L
  hN : 2 < N
  gap : μ + 4*C*q < N-1
  small : ∀ᶠ s in atTop, ‖U s‖ ≤ q/s + J*shortSize ν κ z V₀ K₀ W s
  R : ℝ → E
  supply : ∀ m : ℝ, 1 ≤ m → μ < m → m+1 < N →
    ∀ a : ℝ, ∃ S ≥ a, ∃ F : Split E S m μ e C, FlowCont F ∧
      ContinuousOn U (Ici S) ∧ (∀ s ≥ S, ‖V s‖ ≤ L) ∧ (∀ s ≥ S, ‖R s‖ ≤ xNorm (R₀ s)) ∧
      ContinuousOn V (Ici S) ∧ ContinuousOn R (Ici S) ∧
      Generator ν γ B A F U V ∧ ClassicalData ν γ B V R S

structure ProfileData (Ω : Type*) [MeasurableSpace Ω]
    (A : Item41.Factors E D P P) (B : Item41.Spatial E D P) (ν γ d : ℝ) where
  N : ℝ
  V : ℝ → E
  R₀ : Item47.Field
  linear : LinearData Ω A B ν γ N V R₀
  error : Item45.errorBound R₀ N
  w : ℝ → ℂ
  g : H
  h : H2
  terminal : TerminalData w g h
  size : cost * xNorm w < d
  n : ℕ
  f : Fin n → Item47.Field
  terms : ∀ i, Item47.ReturnTerm ν (f i)
  form : ShapeAt ν γ (path B V) w (∑ i, f i)

theorem quantitative_criterion (Ω : Type*) [MeasurableSpace Ω]
    (A : Item41.Factors E D P P) (B : Item41.Spatial E D P)
    (hν : 1 < ν) (hA : B.Realizes A)
    (Wg : E →L[ℝ] H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (B.field a) (W₂ a))
    {Q : Item14.Field → H → Prop} {K : ℝ}
    (hd : EnergyDomain B Q) (hls : Item50Potential.HLS Q K)
    (family : ∀ᶠ d : ℝ in 𝓝[>] 0, Nonempty (ProfileData Ω A B ν γ d)) :
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ∈ Ioo 0 d₀,
      ∃ (w : ℝ → ℂ) (g : H) (h : H2) (T₀ : ℝ), 0 < T₀ ∧
        ∀ T ∈ Ioo 0 T₀, TwoNorm T ν γ ε d w g h := by
  intro ε hε
  obtain ⟨δ,hδ,hRad⟩ := radius_exists hls hε
  obtain ⟨a,ha,hfam⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp family
  refine ⟨min a δ,lt_min ha hδ,?_⟩
  intro d hd'
  have hds := hd'.2.trans_le (min_le_right _ _)
  obtain ⟨p⟩ := hfam (show d ∈ Ioo 0 a from ⟨hd'.1,hd'.2.trans_le (min_le_left _ _)⟩)
  let l := p.linear
  obtain ⟨m,hm,hμ,hN,go⟩ := two_norm_from_profile A l.G l.ext hν l.hk l.hH l.hq l.hc
    l.he l.hL l.hN l.gap l.U l.small p.error B hA γ Wg hw W₂ hw₂ hd hRad
  obtain ⟨b,hb⟩ := eventually_atTop.mp go
  obtain ⟨S,hs,F,c,hu,hv,hr,vc,rc,gen,bg⟩ := l.supply m hm hμ hN b
  exact ⟨p.w,p.g,p.h,(hb S hs).2.2 F c hu p.V l.R hv hr vc rc gen bg
    p.w p.g p.h p.terminal d p.size hds.le p.n p.f p.terms p.form⟩

#print axioms quantitative_criterion
end HBL.V7.Item50
end

/-! A route to the criterion from the pre-elimination identities of item 47.
Only the coefficient vector that actually cancels the low rows is required
to have linear data. Its background must give the prescribed physical field. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item35 Item40 Item50PDE AtOrigin
open Item50Energy (H)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {ν γ d : ℝ}

structure CoefficientData (X I Ω : Type*) [Finite I] [MeasurableSpace Ω]
    (A : Item41.Factors E D P P) (B : Item41.Spatial E D P) (ν γ d : ℝ) where
  N : ℝ
  hN : 2 < N
  sys : Item40.System X I
  c : sys.Coefficients
  row : X → ℂ → Item47.Field
  zero : ∀ x, row x 0 = 0
  frontier : ∀ x ∈ sys.frontier (N+2), ∀ b : ℂ, b ≠ 0 → Term ν (sys.ord x) (row x b)
  candidate : (X → ℂ) → Item47.Field
  res : Item47.Field → Item47.Field
  η : Item47.Field → Item47.Field
  w : ℝ → ℂ
  g : H
  h : H2
  terminal : TerminalData w g h
  size : cost * xNorm w < d
  rows : ∀ u, (∀ x ∉ sys.low (N+2), u x = 0) → ∃ b σ L M K J n f,
    Item47.Expansion (ν := ν) (N := N) sys c row u (res (candidate u)) (η (candidate u))
      w b σ L M K J n f
  realize : ∀ u, (∀ x ∉ sys.low (N+2), u x = 0) →
    (∀ x ∈ sys.low (N+2), sys.equation (N+2) c u x = 0) →
    ∃ v, Nonempty (LinearData Ω A B ν γ N v (res (candidate u))) ∧
      ∀ᶠ s : ℝ in atTop, (∀ y : Item14.X, y ≠ 0 → B.field (v s) y = candidate u s ‖y‖) ∧
        ∀ T t : ℝ, t < T → Item47.clock T ν t = s → ∀ y : Item14.X, y ≠ 0 →
          Item14.lift T ν γ (path B v) t y = Core T ν γ t y + η (candidate u) s ‖y‖

omit [CompleteSpace E] in
theorem CoefficientData.assemble {X I Ω : Type*} [Finite I] [MeasurableSpace Ω]
    {A : Item41.Factors E D P P} {B : Item41.Spatial E D P} (hν : 1 < ν)
    (p : CoefficientData X I Ω A B ν γ d) :
    Nonempty (ProfileData Ω A B ν γ d) := by
  have hn : 2 < p.N := p.hN
  have he : 0 < xNorm p.w + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  obtain ⟨u,hu,hz,_,_,herr,_⟩ := Item47.original47_corrected hν (by linarith : 0 ≤ p.N)
    (m := 1) (by linarith) he p.sys p.c p.row p.zero p.frontier p.candidate
    p.res p.η p.w p.terminal.finite (by linarith) p.rows
  have hs := Item47.support_of_run p.sys p.c hu
  obtain ⟨_,_,_,_,_,_,n,f,h⟩ := p.rows u hs
  obtain ⟨v,⟨l⟩,hform⟩ := p.realize u hs hz
  refine ⟨⟨p.N,v,_,l,herr,p.w,p.g,p.h,p.terminal,p.size,n,f,
    fun i => Item47.ReturnTerm.old (h.transients i),?_⟩⟩
  filter_upwards [hform] with s hs'
  intro T t ht he y hy
  rw [hs'.2 T t ht he y hy,h.radiation,Pi.add_apply,add_assoc]

theorem coefficient_criterion (X I Ω : Type*) [Finite I] [MeasurableSpace Ω]
    (A : Item41.Factors E D P P) (B : Item41.Spatial E D P)
    (hν : 1 < ν) (hA : B.Realizes A)
    (Wg : E →L[ℝ] H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (B.field a) (W₂ a))
    {Q : Item14.Field → H → Prop} {K : ℝ}
    (hd : EnergyDomain B Q) (hls : Item50Potential.HLS Q K)
    (family : ∀ᶠ d : ℝ in 𝓝[>] 0, Nonempty (CoefficientData X I Ω A B ν γ d)) :
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ∈ Ioo 0 d₀,
      ∃ (w : ℝ → ℂ) (g : H) (h : H2) (T₀ : ℝ), 0 < T₀ ∧
        ∀ T ∈ Ioo 0 T₀, TwoNorm T ν γ ε d w g h := by
  apply quantitative_criterion Ω A B hν hA Wg hw W₂ hw₂ hd hls
  filter_upwards [family] with d hd'
  exact hd'.elim fun p => p.assemble hν

#print axioms CoefficientData.assemble
#print axioms coefficient_criterion
end HBL.V7.Item50
end
