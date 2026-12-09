import HBL.TypeIIDynamicSelection.GalerkinTubeCriterion
import HBL.TypeIIDynamicSelection.GalerkinRadialDifferences
import HBL.TypeIIDynamicSelection.DynamicMassRadius

/-! A physical mass radius is tracked on each finite Galerkin flow. Flux
controls its speed, so the concentration rate in the limiting solution is
deduced without prescribing a power law for the bubble width. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.GalerkinFluxBlowup
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticStrichartzLimit
open QuadraticGalerkinHierarchy QuadraticGalerkinSequence GalerkinHorizon GalerkinConsistency
open GalerkinDataBlowup GalerkinLimit GalerkinRadialDifferences QuadraticBubbleCoordinate
open QuadraticGalerkinTerminalOrbit DynamicMassRadius

/-- All observables use the same physical primitive as the energy tube. -/
structure FluxTracking (F e : ℕ → ℝ → ℝ → ℂ) (ρ : ℕ → ℝ → ℝ)
    (τ : ℕ → ℝ) (K a c C : ℝ) : Prop where
  cont : ∀ n, ContinuousOn (ρ n) (Icc a (τ n))
  pos : ∀ n t, t∈Ioo a (τ n) → 0<ρ n t
  regular : ∀ n t, t∈Ioo a (τ n) → Continuous (F n t) ∧
    DifferentiableAt ℝ (fun p : ℝ × ℝ => massInside (F n) p.1 p.2) (t, ρ n t) ∧
    DifferentiableAt ℝ (ρ n) t
  balance : ∀ n t, t∈Ioo a (τ n) → HasDerivAt (fun s => massInside (F n) s (ρ n t))
    (-2 * effectiveFlux (F n) (e n) t (ρ n t)) t
  level : ∀ n t, t∈Ioo a (τ n) → massInside (F n) t (ρ n t) = K*(ρ n t)^2
  transverse_ne : ∀ n t, t∈Ioo a (τ n) → transverse K (F n) t (ρ n t) ≠ 0
  flux : ∀ n t, t∈Ioo a (τ n) →
    c*Real.sqrt (ρ n t) ≤ effectiveFlux (F n) (e n) t (ρ n t) / transverse K (F n) t (ρ n t) ∧
    effectiveFlux (F n) (e n) t (ρ n t) / transverse K (F n) t (ρ n t) ≤ C*Real.sqrt (ρ n t)

/-- Eventual bounds on every fixed preterminal slice. Finite terminal radii
may be positive, and no relation to T−τ_n is required. -/
theorem finite_width_window {F e : ℕ → ℝ → ℝ → ℂ} {ρ : ℕ → ℝ → ℝ} {τ : ℕ → ℝ}
    {K a T t c C : ℝ} (track : FluxTracking F e ρ τ K a c C)
    (hτ : Tendsto τ atTop (𝓝 T)) (hzero : Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0))
    (hc : 0<c) (hC : 0<C) (ht : t∈Ioo a T) :
    ∀ᶠ n in atTop, ρ n t ∈ Icc ((c/2)^2*(T-t)^2) ((2*C)^2*(T-t)^2) := by
  have lim (b:ℝ) : Tendsto (fun n => Real.sqrt (ρ n (τ n))+b*(τ n-t)) atTop (𝓝 (b*(T-t))) := by
    simpa only [zero_add] using hzero.add ((hτ.sub_const t).const_mul b)
  have hp := sub_pos.mpr ht.2
  have lo : (c/2)*(T-t)<c*(T-t) := by nlinarith [mul_pos hc hp]
  have hi : C*(T-t)<(2*C)*(T-t) := by nlinarith [mul_pos hC hp]
  filter_upwards [hτ.eventually (Ioi_mem_nhds ht.2),(tendsto_order.mp (lim c)).1 _ lo,
    (lim C).eventually_lt_const hi] with n hn hl hh
  have st : t∈Ioo a (τ n) := ⟨ht.1,hn⟩
  have sub : Ioo t (τ n) ⊆ Ioo a (τ n) := fun x h => ⟨ht.1.trans h.1,h.2⟩
  have win := mass_radius_window (show t<τ n from hn) ((track.cont n).mono (Icc_subset_Icc_left ht.1.le))
    (fun x h => track.pos n x (sub h)) (fun x h => track.regular n x (sub h))
    (fun x h => track.balance n x (sub h)) (fun x h => track.level n x (sub h))
    (fun x h => track.transverse_ne n x (sub h)) (fun x h => track.flux n x (sub h))
  have p := Real.sq_sqrt (track.pos n t st).le
  constructor
  · have h := (sq_le_sq₀ (mul_nonneg (by positivity) hp.le) (Real.sqrt_nonneg _)).2 (hl.le.trans win.1)
    simpa only [mul_pow,p] using h
  · have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hp.le)).2 (win.2.trans hh.le)
    simpa only [mul_pow,p] using h

/-- Extract a center from a compact interval of widths. Once the center has
been selected the primitive is tested at a fixed radius in the weak limit. -/
theorem detect_on_compact_width {A : ℕ → RayL2} {q : RayL2} {w : ℕ → ℝ} {l u : ℝ}
    (hw : WeakTo A q) (hl : 0<l) (bounds : ∀ᶠ n in atTop, w n ∈ Icc l u)
    (tube : ∀ᶠ n in atTop, ∀ h : 0<(w n)⁻¹, ‖A n-ground h‖≤1/64) :
    (∃ r : ℝ, 0<r ∧ 1/2≤probe (energyPrimitive q) r) ∧
    ∀ r : ℝ, 0<r → 1/2≤probe (energyPrimitive q) r → l/16≤r ∧ r≤16*u := by
  obtain ⟨x,hx,j,hj,conv⟩ := isCompact_Icc.tendsto_subseq' bounds.frequently
  have hp : 0<x := hl.trans_le hx.1
  have ix : Tendsto (fun n => (w (j n))⁻¹*x) atTop (𝓝 1) := by
    simpa only [Function.comp_apply,inv_mul_cancel₀ hp.ne'] using (conv.inv₀ hp.ne').mul_const x
  have atRadius (r:ℝ) := (primitive_at_of_weak hw r).norm.div_const (Real.sqrt r)
  constructor
  · refine ⟨x,hp,le_of_tendsto_of_tendsto tendsto_const_nhds ((atRadius x).comp hj.tendsto_atTop) ?_⟩
    filter_upwards [hj.tendsto_atTop.eventually bounds,hj.tendsto_atTop.eventually tube,
      (tendsto_order.mp ix).1 _ (by norm_num : (1/2:ℝ)<1),ix.eventually_lt_const (by norm_num : (1:ℝ)<2)]
      with n hn hq h1 h2
    exact (detection_near_ground (inv_pos.mpr (hl.trans_le hn.1)) (hq _) h1.le h2.le).1
  · intro r hr hprobe
    by_contra outside
    have out : r<l/16 ∨ 16*u<r := by
      by_cases hr' : l/16≤r
      · exact Or.inr (lt_of_not_ge (fun hr2 => outside ⟨hr',hr2⟩))
      · exact Or.inl (lt_of_not_ge hr')
    have below : probe (energyPrimitive q) r≤3/8 := by
      apply le_of_tendsto_of_tendsto (atRadius r) tendsto_const_nhds
      filter_upwards [bounds,tube] with n hn hq
      have p := hl.trans_le hn.1
      have mul := inv_mul_cancel₀ p.ne'
      apply (detection_near_ground (inv_pos.mpr p) (hq _) (d:=w n) (by rw [mul]; norm_num)
        (by rw [mul]; norm_num)).2 r hr
      rcases out with low|high
      · exact Or.inl (by linarith [hn.1])
      · exact Or.inr (by linarith [hn.2])
    linarith
/-- On each fixed time slice, a detection estimate can be verified
separately from the evolution of the physical mass radius. -/
def WidthDetection (A : ℕ → ℝ → RayL2) (ρ : ℕ → ℝ → ℝ) (t₀ T b B : ℝ) : Prop :=
  ∀ t ∈ Ioo t₀ T, ∀ k : ℕ → ℕ, StrictMono k → ∀ q : RayL2,
    WeakTo (fun n => A (k n) t) q → ∀ l u : ℝ, 0<l →
    (∀ᶠ n in atTop, ρ (k n) t ∈ Icc l u) →
    (∃ r : ℝ, 0<r ∧ 1/2≤probe (energyPrimitive q) r) ∧
    ∀ r : ℝ, 0<r → 1/2≤probe (energyPrimitive q) r → b*l≤r ∧ r≤B*u

set_option maxHeartbeats 3600000 in
/-- Extraction of the physical solution on the whole open time
interval. The retained subsequence converges weakly on every time slice. -/
theorem physical_limit_of_bounded_orbits {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {t₀ T M : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (hM : 0≤M)
    (ball : ∀ n t, t∈Ioo t₀ (τ n) → ‖fields m τ z n t‖≤M)
    :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ Q : ℝ → RayL2,
      (∀ t, ‖Q t‖≤M ∧ PositiveRay (Q t)) ∧ satisfiesHartree Q t₀ T ∧
      (∀ v : RayL2, ContinuousOn (fun t => ⟪v,Q t⟫_ℂ) (Ioo t₀ T)) ∧
      (sampledBound (fields m τ z) t₀ T → ContinuousOn Q (Ioo t₀ T) ∧ localStrichartz Q t₀ T) ∧
      ∀ t ∈ Ioo t₀ T, WeakTo (fun n => fields m τ z (k n) t) (Q t) := by
  let A := fields m τ z
  let V := restrictTime A t₀ τ
  have inside (n : ℕ) {t : ℝ} (h : t∈Ioo t₀ (τ n)) : V n t=A n t := by simp [V,restrictTime,h]
  have hwin (a b : ℝ) (ha : t₀<a) (hb : b<T) : ∀ᶠ n in atTop, EqOn (V n) (A n) (Icc a b) := by
    filter_upwards [hτ.eventually (Ioi_mem_nhds hb)] with n hn t h
    exact inside n ⟨ha.trans_le h.1,h.2.trans_lt hn⟩
  have cp : incrementConsistent V t₀ T := by
    apply restrict_consistent hτ (orbit_consistent hm τ z ?_)
    intro a b ha _ hb
    refine ⟨M,hM,?_⟩
    filter_upwards [hτ.eventually (Ioi_mem_nhds hb)] with n hn t h
    exact ball n t ⟨ha.trans_le h.1,h.2.trans_lt hn⟩
  have bV (n : ℕ) (t : ℝ) : ‖V n t‖≤M := by
    by_cases h : t∈Ioo t₀ (τ n)
    · exact inside n h ▸ ball n t h
    · simpa [V,restrictTime,h] using hM
  have pV (n : ℕ) (t : ℝ) : PositiveRay (V n t) := by
    by_cases h : t∈Ioo t₀ (τ n)
    · rw [inside n h]; exact orbit_positive _ _ _ t
    · simp only [V,restrictTime,h,ite_false]
      filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure ℝ))] with r hr using fun _ => hr
  have reg (a b : ℝ) (ha : t₀<a) (_hab : a<b) (hb : b<T) : ∀ᶠ n in atTop, ContinuousOn (V n) (Icc a b) := by
    filter_upwards [hwin a b ha hb] with n hn using (orbit_continuous _ _ _).continuousOn.congr hn
  obtain ⟨k,hk,Q,hQ,joint⟩ := extract_consistent cp bV pV
  have cp' : incrementConsistent (fun n => V (k n)) t₀ T := fun φ hφ hcomp hs a b ha hab hb ε he =>
    hk.tendsto_atTop.eventually (cp φ hφ hcomp hs a b ha hab hb ε he)
  have reg' := fun a b ha hab hb => hk.tendsto_atTop.eventually (reg a b ha hab hb)
  have pde := hartree_of_consistency cp' (fun n => bV (k n)) reg' joint
  have weak (v : RayL2) : ContinuousOn (fun t => ⟪v,Q t⟫_ℂ) (Ioo t₀ T) := fun t h =>
    (inner_continuousAt_of_joint (Qn:=fun n => V (k n)) h joint v).continuousWithinAt
  have regular (measurements : sampledBound (fields m τ z) t₀ T) :
      ContinuousOn Q (Ioo t₀ T) ∧ localStrichartz Q t₀ T := by
    have space : localStrichartz Q t₀ T := by
      apply localStrichartz_of_samples (A:=fun n => V (k n)) joint reg'
      intro a b ha hab hb
      obtain ⟨K,hK,bd⟩ := measurements a b ha hab hb
      refine ⟨K,hK,fun j => ?_⟩
      have localEstimate : ∀ᶠ n in atTop, (∫⁻ t in Icc a b,(sampledSixth (V n t) j)^(1/3:ℝ))≤K := by
        filter_upwards [bd j,hwin a b ha hb] with n hn he
        have eq := (ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))).mono (fun t h =>
          congrArg (fun q : RayL2 => (sampledSixth q j)^(1/3:ℝ)) (he h))
        exact (lintegral_congr_ae eq).le.trans hn
      exact hk.tendsto_atTop.eventually localEstimate
    have cont := QuadraticStrongSolution.solution_continuousOn (Q:=Q) (M:=M+1)
      (by linarith) (fun t _ => by linarith [(hQ t).1]) space pde weak (fun t _ => (hQ t).2)
    exact ⟨cont,space⟩
  refine ⟨k,hk,Q,hQ,pde,weak,regular,?_⟩
  intro t hi
  have hw := joint t hi id (fun _ => t) tendsto_id tendsto_const_nhds
  have ew : ∀ᶠ n in atTop, V (k n) t = A (k n) t := by
    filter_upwards [(hτ.comp hk.tendsto_atTop).eventually (Ioi_mem_nhds hi.2)] with n hn
    exact inside _ ⟨hi.1,hn⟩
  exact fun v => (hw v).congr' (ew.mono fun _ h => congrArg (fun q : RayL2 => ⟪v,q⟫_ℂ) h)

theorem strong_limit_of_sampled_orbits {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {t₀ T M : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (hM : 0≤M)
    (ball : ∀ n t, t∈Ioo t₀ (τ n) → ‖fields m τ z n t‖≤M)
    (measurements : sampledBound (fields m τ z) t₀ T) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ Q : ℝ → RayL2,
      (∀ t, ‖Q t‖≤M ∧ PositiveRay (Q t)) ∧ ContinuousOn Q (Ioo t₀ T) ∧
      satisfiesHartree Q t₀ T ∧ localStrichartz Q t₀ T ∧
      ∀ t ∈ Ioo t₀ T, WeakTo (fun n => fields m τ z (k n) t) (Q t) := by
  obtain ⟨k,hk,Q,hQ,pde,_,regular,weak⟩ := physical_limit_of_bounded_orbits z hm hτ hM ball
  exact ⟨k,hk,Q,hQ,(regular measurements).1,pde,(regular measurements).2,weak⟩

set_option maxHeartbeats 3600000 in
/-- A physical mass clock and spatial localization imply strong solution
existence and a quadratic rate for its measured concentration scale. -/
theorem quadratic_of_flux_detection {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {e : ℕ → ℝ → ℝ → ℂ}
    {t₀ T K c C M b B : ℝ} (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T))
    (ht : t₀<T) (hc : 0<c) (hcC : c≤C)
    (hzero : Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0))
    (track : FluxTracking (fun n t r => energyPrimitive (fields m τ z n t) r) e ρ τ K t₀ c C)
    (hM : 0≤M) (hb : 0<b) (hbB : b≤B)
    (ball : ∀ n t, t∈Ioo t₀ (τ n) → ‖fields m τ z n t‖≤M)
    (detection : WidthDetection (fields m τ z) ρ t₀ T b B)
    (measurements : sampledBound (fields m τ z) t₀ T) : existenceWithQuadraticRate := by
  obtain ⟨k,hk,Q,hQ,cont,pde,space,weak⟩ := strong_limit_of_sampled_orbits z hm hτ hM ball measurements
  have hC := hc.trans_le hcC
  let L := (c/2)^2
  let U := (2*C)^2
  have hL : 0<L := by dsimp [L]; positivity
  have hLU : L≤U := by
    dsimp [L,U]
    apply (sq_le_sq₀ (by positivity) (by positivity)).2
    linarith
  have rate : quadraticRate Q T := by
    have cmp := mul_le_mul hbB hLU hL.le (hb.le.trans hbB)
    refine ⟨b*L,B*U,mul_pos hb hL,cmp,?_⟩
    filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht) :
      Ioi t₀ ∈ 𝓝[<] T)] with t htT h0
    have hi : t∈Ioo t₀ T := ⟨h0,htT⟩
    have pos2 : 0<(T-t)^2 := sq_pos_of_pos (sub_pos.mpr hi.2)
    have wb := hk.tendsto_atTop.eventually (finite_width_window track hτ hzero hc hC hi)
    obtain ⟨witness,out⟩ := detection t hi k hk (Q t) (weak t hi) _ _ (mul_pos hL pos2) wb
    refine ⟨witness,fun r hr h => ?_⟩
    obtain ⟨low,high⟩ := out r hr h
    constructor
    · calc (b*L)*(T-t)^2 = b*(L*(T-t)^2) := by ring
           _ ≤ r := low
    · calc r ≤ B*(U*(T-t)^2) := high
           _ = (B*U)*(T-t)^2 := by ring
  obtain ⟨t₁,h₁,h₂⟩ := exists_between ht
  exact ⟨t₁,T,h₂,Q,fun t _ => (hQ t).2,cont.mono (fun _ h => ⟨h₁.trans_le h.1,h.2⟩),
    (fun t h => pde t ⟨h₁.trans h.1,h.2⟩),(fun a b ha => space a b (h₁.trans ha)),
    ⟨M,fun t _ => (hQ t).1⟩,quadratic_rate_no_strong_limit rate,rate⟩

theorem quadratic_of_flux_tracking {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {e : ℕ → ℝ → ℝ → ℂ}
    {t₀ T K c C : ℝ} (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T))
    (ht : t₀<T) (hc : 0<c) (hcC : c≤C)
    (hzero : Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0))
    (track : FluxTracking (fun n t r => energyPrimitive (fields m τ z n t) r) e ρ τ K t₀ c C)
    (tube : ∀ n t, t∈Ioo t₀ (τ n) → ∀ h : 0<(ρ n t)⁻¹, ‖fields m τ z n t-ground h‖≤1/64)
    (measurements : sampledBound (fields m τ z) t₀ T) : existenceWithQuadraticRate := by
  let M := Real.sqrt Real.pi+1
  have hM : 0≤M := by dsimp [M]; positivity
  apply quadratic_of_flux_detection (b:=1/16) (B:=16) z hm hτ ht hc hcC hzero track hM
    (by norm_num) (by norm_num) _ _ measurements
  · intro n t h
    have hl := inv_pos.mpr (track.pos n t h)
    have bd : ‖fields m τ z n t‖ ≤ ‖fields m τ z n t-ground hl‖ + ‖ground hl‖ := by
      calc
        _ = ‖(fields m τ z n t-ground hl) + ground hl‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    change ‖fields m τ z n t‖≤Real.sqrt Real.pi+1
    linarith [tube n t h hl,ground_bound hl]
  · intro t ht' k hk q hw l u hl bounds
    have tb : ∀ᶠ n in atTop, ∀ h : 0<(ρ (k n) t)⁻¹, ‖fields m τ z (k n) t-ground h‖≤1/64 := by
      filter_upwards [(hτ.comp hk.tendsto_atTop).eventually (Ioi_mem_nhds ht'.2)] with n hn
      exact tube _ _ ⟨ht'.1,hn⟩
    obtain ⟨witness,out⟩ := detect_on_compact_width hw hl bounds tb
    refine ⟨witness,?_⟩
    intro r hr h
    obtain ⟨low,high⟩ := out r hr h
    exact ⟨by linarith,high⟩

#print axioms quadratic_of_flux_detection
#print axioms finite_width_window
#print axioms detect_on_compact_width
#print axioms quadratic_of_flux_tracking
end HBL.TypeIIDynamicSelection.GalerkinFluxBlowup
