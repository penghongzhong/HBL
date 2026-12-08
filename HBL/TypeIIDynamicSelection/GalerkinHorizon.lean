import HBL.TypeIIDynamicSelection.GalerkinBlowup

/-! Only estimates up to each moving finite endpoint are used in the
compactness argument. On each fixed interior window the cut orbit eventually
coincides identically with the original one. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.GalerkinHorizon
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit GalerkinConsistency GalerkinBlowup

open Classical in
def restrictTime (A : ℕ → ℝ → RayL2) (t₀ : ℝ) (Tn : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  if t∈Ioo t₀ (Tn n) then A n t else 0

theorem restrict_consistent {A : ℕ → ℝ → RayL2} {t₀ T : ℝ} {Tn : ℕ → ℝ}
    (hT : Tendsto Tn atTop (𝓝 T)) (h : incrementConsistent A t₀ T) :
    incrementConsistent (restrictTime A t₀ Tn) t₀ T := by
  intro φ hφ hc hs a b ha hab hb ε he
  filter_upwards [h φ hφ hc hs a b ha hab hb ε he,hT.eventually (Ioi_mem_nhds hb)] with n hn hnT
  have eq (s : ℝ) (hs' : s∈Icc a b) : restrictTime A t₀ Tn n s=A n s :=
    ite_eq_left ⟨ha.trans_le hs'.1,hs'.2.trans_lt hnT⟩
  intro u hu v hv
  rw [eq _ hv,eq _ hu]
  have ie : (∫t in u..v, testedRHS φ (restrictTime A t₀ Tn n t))=∫t in u..v, testedRHS φ (A n t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact congrArg (testedRHS φ) (eq t (uIcc_subset_Icc hu hv ht))
  rw [ie]; exact hn u hu v hv

set_option maxHeartbeats 2400000 in
theorem concentration_from_finite_windows {A : ℕ → ℝ → RayL2} {t₀ T M c C : ℝ} {length : ℝ → ℝ}
    {ends : ℕ → ℝ} (ht : t₀<T) (hT : Tendsto ends atTop (𝓝 T)) (hM : 0≤M) (hc : 0<c) (hcC : c≤C)
    (poslen : ∀ᶠ t in 𝓝[<] T, 0<length t) (hlen : Tendsto length (𝓝[<] T) (𝓝 0))
    (cons : incrementConsistent A t₀ T)
    (ball : ∀ n t, t∈Ioo t₀ (ends n) → ‖A n t‖≤M)
    (pos : ∀ n t, t∈Ioo t₀ (ends n) → PositiveRay (A n t))
    (reg : ∀ n, Continuous (A n))
    (spacetime : ∀ a b : ℝ, t₀<a → a<b → b<T → ∃ K : ℝ≥0∞, K<⊤ ∧
      ∀ᶠ n in atTop, AEMeasurable (fun t => radialGradientSixth (A n t)) (volume.restrict (Icc a b)) ∧
        (∫⁻ t in Icc a b, (radialGradientSixth (A n t))^(1/3:ℝ)) ≤ K)
    (det : ∀ᶠ t in 𝓝[<] T, ∀ᶠ n in atTop,
      1/2≤probe (energyPrimitive (A n t)) (length t) ∧ ∀ r : ℝ, 0<r →
        (r<c*length t ∨ C*length t<r) → probe (energyPrimitive (A n t)) r≤3/8) :
    ∃ t₁ : ℝ, t₀<t₁ ∧ t₁<T ∧ ∃ Q : ℝ → RayL2,
      (∀ t, ‖Q t‖≤M ∧ PositiveRay (Q t)) ∧ ContinuousOn Q (Ico t₁ T) ∧
      satisfiesHartree Q t₁ T ∧ localStrichartz Q t₁ T ∧
      (∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z)) ∧
      ∀ᶠ t in 𝓝[<] T,
        (0<length t ∧ 1/2≤probe (energyPrimitive (Q t)) (length t)) ∧
        ∀ r : ℝ, 0<r → 1/2≤probe (energyPrimitive (Q t)) r → c*length t≤r ∧ r≤C*length t := by
  let V := restrictTime A t₀ ends
  have inside (n : ℕ) {t : ℝ} (h : t∈Ioo t₀ (ends n)) : V n t=A n t := ite_eq_left h
  have hwin (a b : ℝ) (ha : t₀<a) (hb : b<T) : ∀ᶠ n in atTop, EqOn (V n) (A n) (Icc a b) := by
    filter_upwards [hT.eventually (Ioi_mem_nhds hb)] with n hn t h
    exact inside n ⟨ha.trans_le h.1,h.2.trans_lt hn⟩
  apply existence_from_consistent_probes (A:=V) ht hM hc hcC poslen hlen (restrict_consistent hT cons)
  · intro n t
    by_cases hh : t∈Ioo t₀ (ends n)
    · exact inside n hh ▸ ball n t hh
    · simpa [V,restrictTime,hh] using hM
  · intro n t
    by_cases hh : t∈Ioo t₀ (ends n)
    · exact inside n hh ▸ pos n t hh
    · simp only [V,restrictTime,hh,ite_false]
      filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure ℝ))] with r hr using fun _ => hr
  · intro a b ha _ hb
    filter_upwards [hwin a b ha hb] with n hn using (reg n).continuousOn.congr hn
  · intro a b ha hab hb
    obtain ⟨K,hK,bd⟩ := spacetime a b ha hab hb
    refine ⟨K,hK,?_⟩
    filter_upwards [bd,hwin a b ha hb] with n hn he
    have eq := (ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))).mono (fun t h => he h)
    have er : (fun t => radialGradientSixth (V n t)) =ᵐ[volume.restrict (Icc a b)] (fun t => radialGradientSixth (A n t)) := eq.mono (fun t h => congrArg radialGradientSixth h)
    refine ⟨hn.1.congr er.symm,?_⟩
    exact (lintegral_congr_ae (er.mono (fun t h => congrArg (fun x : ℝ≥0∞ => x^(1/3:ℝ)) h))).le.trans hn.2
  · filter_upwards [det,self_mem_nhdsWithin,
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht) : Ioi t₀ ∈ 𝓝[<] T)] with t hd htT h0
    filter_upwards [hd,hT.eventually (Ioi_mem_nhds (show t<T from htT))] with n hn hend
    simpa only [inside n ⟨h0,hend⟩] using hn

#print axioms concentration_from_finite_windows
end HBL.TypeIIDynamicSelection.GalerkinHorizon
