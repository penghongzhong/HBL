import HBL.TypeIIDynamicSelection.GalerkinTubeCriterion
import HBL.TypeIIDynamicSelection.GalerkinRadialDifferences

/-! Quadratic concentration for the original Hartree equation from a
preterminal energy tube and fixed-scale primitive differences. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.GalerkinSampledTube
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticGalerkinHierarchy
open QuadraticGalerkinSequence GalerkinHorizon GalerkinConsistency GalerkinDataBlowup
open GalerkinBlowup GalerkinRadialDifferences QuadraticBubbleCoordinate QuadraticGalerkinTerminalOrbit

set_option maxHeartbeats 2400000 in
/-- A condition on finite terminal coefficient vectors yields the original strong
energy solution, its finite singular time and the two-sided quadratic rate. -/
theorem quadratic_of_sampled_tube {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {t₀ T : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ht : t₀<T) (hend : ∀ n, τ n≤T)
    (tube : ∀ n t, t∈Ioo t₀ (τ n) → ∀ h : 0<((T-t)^2)⁻¹,
      ‖fields m τ z n t-ground h‖≤1/64)
    (measurements : sampledBound (fields m τ z) t₀ T) : existenceWithQuadraticRate := by
  let A := fields m τ z
  let V := restrictTime A t₀ τ
  let M := Real.sqrt Real.pi+1
  have hM : 0≤M := by dsimp [M]; positivity
  have ball (n : ℕ) (t : ℝ) (h : t∈Ioo t₀ (τ n)) : ‖A n t‖≤M := by
    have hl := inv_pos.mpr (pow_pos (sub_pos.mpr (h.2.trans_le (hend n))) 2)
    have bd : ‖fields m τ z n t‖ ≤ ‖fields m τ z n t-ground hl‖ + ‖ground hl‖ := by
      calc
        _ = ‖(fields m τ z n t-ground hl) + ground hl‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    change ‖fields m τ z n t‖≤Real.sqrt Real.pi+1
    linarith [tube n t h hl,ground_bound hl]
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
  have positive : ∀ᶠ t in 𝓝[<] T, 0<(T-t)^2 := by
    filter_upwards [self_mem_nhdsWithin] with t h using pow_pos (sub_pos.mpr h) _
  have lim : Tendsto (fun t : ℝ => (T-t)^2) (𝓝[<] T) (𝓝 0) := by
    have ct : Continuous (fun t : ℝ => (T-t)^2) := by fun_prop
    simpa using (ct.tendsto T).mono_left (nhdsWithin_le_nhds (s:=Iio T))
  have extract := existence_from_probes_with_regularity (A:=V) (c:=1/16) (C:=16)
    ht hM (by norm_num) (by norm_num) positive lim cp bV pV reg
  have upgrade : ∀ (k : ℕ → ℕ), StrictMono k → ∀ Q : ℝ → RayL2,
      (∀ s ∈ Ioo t₀ T, ∀ j : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto j atTop atTop →
        Tendsto y atTop (𝓝 s) → WeakTo (fun n => V (k (j n)) (y n)) (Q s)) →
      localStrichartz Q t₀ T := by
    intro k hk Q joint
    apply localStrichartz_of_samples (A:=fun n => V (k n)) joint
      (fun a b ha hab hb => hk.tendsto_atTop.eventually (reg a b ha hab hb))
    intro a b ha hab hb
    obtain ⟨K,hK,bd⟩ := measurements a b ha hab hb
    refine ⟨K,hK,fun j => ?_⟩
    have localEstimate : ∀ᶠ n in atTop, (∫⁻ t in Icc a b,(sampledSixth (V n t) j)^(1/3:ℝ))≤K := by
      filter_upwards [bd j,hwin a b ha hb] with n hn he
      have eq := (ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))).mono (fun t h =>
        congrArg (fun q : RayL2 => (sampledSixth q j)^(1/3:ℝ)) (he h))
      exact (lintegral_congr_ae eq).le.trans hn
    exact hk.tendsto_atTop.eventually localEstimate
  obtain ⟨t₁,_,hlt,Q,bd,cont,law,space,sing,rate⟩ := extract upgrade (by
    filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht) :
      Ioi t₀ ∈ 𝓝[<] T)] with t htT h0
    have hl := pow_pos (sub_pos.mpr (show t<T from htT)) 2
    filter_upwards [hτ.eventually (Ioi_mem_nhds (show t<T from htT))] with n hn
    rw [inside n ⟨h0,hn⟩]
    apply detection_near_ground (inv_pos.mpr hl) (tube n t ⟨h0,hn⟩ _)
    all_goals rw [inv_mul_cancel₀ hl.ne']; norm_num)
  refine ⟨t₁,T,hlt,Q,fun t _ => (bd t).2,cont,law,space,⟨M,fun t _ => (bd t).1⟩,
    sing,1/16,16,by norm_num,by norm_num,?_⟩
  exact rate.mono fun t hr => ⟨⟨(T-t)^2,hr.1⟩,hr.2⟩

#print axioms quadratic_of_sampled_tube
end HBL.TypeIIDynamicSelection.GalerkinSampledTube
