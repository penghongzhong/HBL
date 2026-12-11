import HBL.V7.Original50Criterion
import HBL.V7.R28SixModuleLedger

/-! Final environment only. Reuse the historical construction, exact PDE
return and Haar derivative transport. Replace the old two-strong-trace
conclusion by the prescribed relative second-derivative rate.
No global linear propagator, profile realization or exact solution is
asserted without its construction hypotheses. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace HBL.V7.Item50
open Item50PDE Item50Terminal
open Item50Energy (H)

theorem actual_ground_lap_norm (G : H2) (hG : Lap Item14.ground G) :
    ‖G‖ = R28.rateConstant := by
  have he : (∫ y : Item14.X, ‖G y‖^2) =
      ∫ y : Item14.X, ‖R28.bubbleLapProfile y‖^2 := by
    apply integral_congr_ae
    filter_upwards [hG] with y hy
    rw [hy, R28.bubbleLapProfile_sq]
    have h := eq_neg_of_add_eq_zero_left (Item14.ground_stationary_all y)
    rw [Item14.ground_hartree_all] at h
    rw [h, norm_neg, norm_mul, Complex.norm_ofNat, norm_pow, Item14.ground_norm,
      mul_pow, ← pow_mul, show (5:ℕ)*2 = 2*5 by decide, pow_mul,
      HBL.Modulation.Monopole.bubble_sq, inv_pow]
    ring
  rw [lap_square, R28.bubbleLapProfile_energy] at he
  exact (sq_eq_sq₀ (norm_nonneg G) R28.rateConstant_pos.le).mp he

/-- We keep the same physical PDE, radiality, bounded energy norm
and prescribed leading rate. Strong radiation traces and energy proximity
are no longer demanded. This is a classical-path endpoint predicate;
the mild Sobolev realization of the actual approximate orbit is separate. -/
def FixedRateResult (T : ℝ) : Prop :=
  ∃ (u : Item14.Flow) (U : ℝ → H) (Z : ℝ → H2),
    equation T u ∧
    (∀ t ∈ Ico 0 T, Radial (u t) ∧ Gradient (u t) (U t) ∧ Lap (u t) (Z t)) ∧
    (∃ K : ℝ, ∀ t ∈ Ico 0 T, ‖U t‖ ≤ K) ∧
    Tendsto (fun t => (T-t)^2 * ‖Z t‖) (𝓝[<] T) (𝓝 R28.rateConstant)

private theorem freq_fixed (T t : ℝ) (ht : t < T) :
    freq T (3/2) t = ((T-t)^2)⁻¹ := by
  rw [(scale_formula (by norm_num : 1 < (3/2:ℝ)) ht).2, lengthScale,
    show (1/2+3/2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]

section
variable {E D P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T S m Bnd : ℝ} {M : Item41.Spatial E D P}
    {A : Item41.Factors E D P P} {V R : ℝ → E}
    {L₀ : Paths E S → ℝ → E} {x : Paths E S}

private theorem correction_decay (hS : 1 ≤ S) (hm : 1 ≤ m)
    (W : E →L[ℝ] H2) (x : Paths E S) :
    Tendsto (fun s => W (Paths.ev S m s x)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hu := (tendsto_rpow_neg_atTop (show 0 < m by linarith)).const_mul (‖W‖*‖x‖)
  rw [mul_zero] at hu
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [eventually_ge_atTop S] with s hs
  have hp := one_pos.trans_le (hS.trans hs)
  have he : ‖Paths.ev S m s x‖ ≤ ‖x‖ * s^(-m) := by
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hp m),mul_comm]
    exact Paths.upper (one_pos.trans_le hS) s hs x
  calc
    _ ≤ ‖W‖ * ‖Paths.ev S m s x‖ := W.le_opNorm _
    _ ≤ ‖W‖ * (‖x‖*s^(-m)) := mul_le_mul_of_nonneg_left he (norm_nonneg W)
    _ = _ := by ring

/-- The historical exact-PDE construction is consumed here directly.
Only normalized Laplacian convergence and a uniform normalized state
bound are used. No TwoNorm, Along, ShapeAt, or strong physical trace. -/
theorem connect_prescribed_rate
    (hT : 0 < T) (hS : 1 ≤ S) (hm : 1 ≤ m)
    (hc : ∀ t ∈ Ico 0 T, S+1 ≤ Item47.clock T (3/2) t)
    (hf : Fits (3/2) 0 (S+1) M A V R (Paths.ev S m) L₀ x)
    (heq : equation T (physical T (3/2) 0 M V (Paths.ev S m) x))
    (Wg : E →L[ℝ] H) (hwg : ∀ a : E, Gradient (M.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (M.field a) (W₂ a))
    (G : H2) (hG : Lap Item14.ground G)
    (hV : Tendsto (fun s => W₂ (V s)) atTop (𝓝 G))
    (hb : ∀ s ≥ S, ‖V s‖ ≤ Bnd) (hrad : ∀ a : E, Radial (M.field a)) :
    FixedRateResult T := by
  have hν : (1:ℝ) < 3/2 := by norm_num
  let p := physical T (3/2) 0 M V (Paths.ev S m) x
  have each (t : ℝ) : ∃ U : H, ∃ Z : H2, t ∈ Ico 0 T →
      Radial (p t) ∧ Gradient (p t) U ∧ Lap (p t) Z ∧
      ‖U‖ ≤ ‖Wg‖*(Bnd+‖x‖) ∧
      ‖Z‖ = freq T (3/2) t *
        ‖W₂ (V (Item47.clock T (3/2) t) + Paths.ev S m (Item47.clock T (3/2) t) x)‖ := by
    by_cases ht : t ∈ Ico 0 T
    · let s := Item47.clock T (3/2) t
      let a := V s + Paths.ev S m s x
      let k := freq T (3/2) t
      let θ := (0:ℝ)*Real.log (T-t)
      have hs : S ≤ s := by have h := hc t ht; dsimp [s]; linarith
      have hk : 0 < k := by
        obtain ⟨hpos,he⟩ := scale_formula hν ht.2
        change 0 < freq T (3/2) t
        rw [he]
        exact inv_pos.mpr hpos
      have hr : ContDiff ℝ 2 (M.field a) := by
        change ContDiff ℝ 2 (corrected M V (Paths.ev S m) x s)
        rw [path_add, Pi.add_apply]
        exact (hf.base s (hc t ht)).2.add (hf.variation s (hc t ht)).2
      have he : p t = wave (M.field a) k θ :=
        wave_eq _ _ _ _ _ hν ht.2
      obtain ⟨U,hU,hUn⟩ := wave_isometry _ (hr.differentiable (by norm_num)) (Wg a) (hwg a) k θ hk
      obtain ⟨Z,hZ,hZn⟩ := wave_lap_norm _ hr (W₂ a) (hw₂ a) k θ hk
      have ha : ‖a‖ ≤ Bnd+‖x‖ := by
        have hh := Paths.upper (m := m) (one_pos.trans_le hS) s hs x
        have h1 : 1 ≤ s^m := Real.one_le_rpow (hS.trans hs) (by linarith)
        have hq : ‖Paths.ev S m s x‖ ≤ ‖x‖ :=
          (le_mul_of_one_le_left (norm_nonneg _) h1).trans hh
        exact (norm_add_le _ _).trans (add_le_add (hb s hs) hq)
      have hu : ‖U‖ ≤ ‖Wg‖*(Bnd+‖x‖) := by
        rw [hUn]
        exact (Wg.le_opNorm a).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg Wg))
      refine ⟨U,Z,fun _ => ⟨?_,?_,?_,hu,hZn⟩⟩
      · rw [he]
        intro y z hyz
        unfold wave
        rw [hrad a (k • y) (k • z) (by rw [norm_smul,norm_smul,hyz])]
      · rw [he]
        exact hU
      · rw [he]
        exact hZ
    · exact ⟨0,0,fun h => (ht h).elim⟩
  choose U Z h using each
  refine ⟨p,U,Z,heq,fun t ht => ⟨(h t ht).1,(h t ht).2.1,(h t ht).2.2.1⟩,
    ⟨‖Wg‖*(Bnd+‖x‖),fun t ht => (h t ht).2.2.2.1⟩,?_⟩
  have hq := correction_decay hS hm W₂ x
  have hsum : Tendsto (fun s => W₂ (V s+Paths.ev S m s x)) atTop (𝓝 G) := by
    simpa only [map_add,add_zero] using hV.add hq
  have hlim := hsum.norm.comp (Item47.clock_limit hν T)
  rw [actual_ground_lap_norm G hG] at hlim
  apply hlim.congr'
  have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hi.eventually (lt_mem_nhds hT)] with t ht hp
  have ht' : t ∈ Ico 0 T := ⟨le_of_lt hp,ht⟩
  change ‖W₂ (V (Item47.clock T (3/2) t) + Paths.ev S m (Item47.clock T (3/2) t) x)‖ =
    (T-t)^2 * ‖Z t‖
  rw [(h t ht').2.2.2.2, freq_fixed T t ht'.2, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (sub_pos.mpr ht'.2).ne'),one_mul]
end

section
universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D P Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace Ω]
    {N : ℝ} {V : ℝ → E} {R₀ : Item47.Field}

/-- A single realized approximate orbit suffices. The remaining analytic
input is exactly LinearData for that orbit and its true residual,
not a family of approximate profiles indexed by arbitrarily small
radiation tolerance. This theorem is a conditional construction
criterion, not the unconditional existence theorem. -/
theorem final_single_profile
    (A : Item41.Factors E D P P) (B : Item41.Spatial E D P)
    (hA : B.Realizes A)
    (d : LinearData Ω A B (3/2) 0 N V R₀) (hr : Item45.errorBound R₀ N)
    (Wg : E →L[ℝ] H) (hwg : ∀ a : E, Gradient (B.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (B.field a) (W₂ a))
    (G : H2) (hG : Lap Item14.ground G)
    (hV : Tendsto (fun s => W₂ (V s)) atTop (𝓝 G))
    (hrad : ∀ a : E, Radial (B.field a)) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀, FixedRateResult T := by
  have hν : (1:ℝ) < 3/2 := by norm_num
  obtain ⟨m,hm,hmu,hN,go⟩ := construct A d.G d.ext hν d.hk d.hH d.hq d.hc
    d.he d.hL d.hN d.gap d.U d.small hr B hA 0
  obtain ⟨a,ha⟩ := eventually_atTop.mp (go 1 one_pos)
  obtain ⟨S,hs,F,c,hu,hv,hR,vc,rc,gen,bg⟩ := d.supply m hm hmu hN a
  obtain ⟨x,_,hf,_,heq⟩ := (ha S hs).2.2 F c gen.law hu V d.R hv hR vc rc (bg.matched c gen)
  obtain ⟨b,hb,hclock⟩ := Item47.whole_interval hν (S+1)
  refine ⟨b,hb,?_⟩
  intro T ht
  exact connect_prescribed_rate ht.1 (ha S hs).1 hm (hclock T ht) hf
    (heq T (hclock T ht)) Wg hwg W₂ hw₂ G hG hV hv hrad
end

#print axioms actual_ground_lap_norm
#print axioms connect_prescribed_rate
#print axioms final_single_profile

end HBL.V7.Item50
end
