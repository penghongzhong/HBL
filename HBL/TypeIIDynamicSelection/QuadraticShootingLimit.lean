import HBL.TypeIIDynamicSelection.QuadraticFiniteFlowSelection
import HBL.TypeIIDynamicSelection.QuadraticWeakTube
import HBL.TypeIIDynamicSelection.QuadraticStrichartzLimit

/-! Select the finite-end physical trajectories and pass to the same solution
in the weak Hartree law, the local critical spacetime bound and the observable
rate. Hypotheses on each partial flow are used only up to its first contact. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticShootingLimit
open HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticWeakTube
open HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.QuadraticOrbitExtraction
open HBL.TypeIIDynamicSelection.QuadraticStrichartzLimit
open HBL.TypeIIDynamicSelection.QuadraticFiniteFlowSelection

/-- Local backwards-continuation and sign properties of a one-parameter
physical flow, with time measured backwards from its own endpoint. -/
structure ShootingFlow (L : ℝ) where
  domain : Set (ℝ × ℝ)
  mode : ℝ × ℝ → ℝ
  trajectory : ℝ → ℝ → RayL2
  open_domain : IsOpen domain
  continuous_mode : ContinuousOn mode domain
  initial : ∀ q ∈ Icc (-1:ℝ) 1, (q,0) ∈ domain ∧ mode (q,0) = q
  continuation : ∀ q ∈ Icc (-1:ℝ) 1, ∀ u ∈ Icc 0 L,
    (∀ s ∈ Ico 0 u, (q,s) ∈ domain ∧ |mode (q,s)| < 1) → (q,u) ∈ domain
  transverse : ∀ q ∈ Icc (-1:ℝ) 1, ∀ u ∈ Ico 0 L, (q,u) ∈ domain →
    (∀ s ∈ Ico 0 u, (q,s) ∈ domain ∧ |mode (q,s)| < 1) →
    (mode (q,u) = 1 → ∃ v > 0, HasDerivAt (fun s => mode (q,s)) v u) ∧
    (mode (q,u) = -1 → ∃ v > 0, HasDerivAt (fun s => -mode (q,s)) v u)

set_option maxHeartbeats 2000000 in
/-- No sequence of successful trajectories is given. The topological selection
precedes extraction. The PDE is assumed only where the partial trajectory
exists; the quantitative spacetime estimates are on finite windows. -/
theorem exists_weakly_continuous_rate_from_finite_flows {t₀ T M : ℝ} {Tn : ℕ → ℝ}
    (ht : t₀ < T) (hends : ∀ n, t₀ < Tn n) (hT : Tendsto Tn atTop (𝓝 T)) (hM : 0 ≤ M)
    (F : (n : ℕ) → ShootingFlow (Tn n-t₀))
    (hPDE : ∀ n q, q ∈ Icc (-1:ℝ) 1 → ∀ t ∈ Ioo t₀ (Tn n), (q,Tn n-t) ∈ (F n).domain →
      ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
        HasDerivAt (fun x => testedField φ ((F n).trajectory q x))
          (testedRHS φ ((F n).trajectory q t)) t)
    (henergy : ∀ n q, q ∈ Icc (-1:ℝ) 1 → ∀ t ∈ Ioo t₀ (Tn n),
      trapped (F n).domain (F n).mode (Tn n-t) q →
      ‖(F n).trajectory q t‖ ≤ M ∧ (∀ᵐ r : ℝ, r ≤ 0 → (F n).trajectory q t r = 0))
    (htube : ∀ᶠ t in 𝓝[<] T, ∀ᶠ n in atTop, ∀ q ∈ Icc (-1:ℝ) 1, t ∈ Ioo t₀ (Tn n) →
      trapped (F n).domain (F n).mode (Tn n-t) q →
      bubbleTube ((F n).trajectory q t) ((T-t)^2)⁻¹ (1/8))
    (hspace : ∀ a b : ℝ, t₀ < a → a < b → b < T → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ n in atTop, ∀ q ∈ Icc (-1:ℝ) 1, trapped (F n).domain (F n).mode (Tn n-t₀) q →
        AEMeasurable (fun t => radialGradientSixth ((F n).trajectory q t)) (volume.restrict (Icc a b)) ∧
        (∫⁻ t in Icc a b, (radialGradientSixth ((F n).trajectory q t))^(1/3 : ℝ)) ≤ C) :
    ∃ Q : ℝ → RayL2, (∀ t, ‖Q t‖ ≤ M ∧ ∀ᵐ r : ℝ, r ≤ 0 → Q t r = 0) ∧
      satisfiesHartree Q t₀ T ∧ localStrichartz Q t₀ T ∧
      (∀ w : RayL2, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Ioo t₀ T)) ∧
      quadraticRate Q T ∧ ∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z) := by
  classical
  have hsel (n : ℕ) : ∃ q ∈ Icc (-1:ℝ) 1, trapped (F n).domain (F n).mode (Tn n-t₀) q :=
    exists_trapped_finite_flow (sub_pos.mpr (hends n))
    (F n).open_domain (F n).continuous_mode (F n).initial (F n).continuation (F n).transverse
  choose q hq hstay using hsel
  let A (n : ℕ) := (F n).trajectory (q n)
  have hp (n : ℕ) (t : ℝ) (ht' : t ∈ Ioo t₀ (Tn n)) :
      trapped (F n).domain (F n).mode (Tn n-t) (q n) := by
    intro x hx
    exact hstay n x ⟨hx.1,hx.2.trans (sub_le_sub_left ht'.1.le _)⟩
  have hs (n : ℕ) : satisfiesHartree (A n) t₀ (Tn n) := by
    intro t ht' φ hφ hc hs0
    change HasDerivAt (fun x => testedField φ (A n x)) (testedRHS φ (A n t)) t
    exact hPDE n _ (hq n) t ht' ((hp n t ht' _ ⟨(sub_pos.mpr ht'.2).le,le_rfl⟩).1) φ hφ hc hs0
  have hb (n : ℕ) (t : ℝ) (ht' : t ∈ Ioo t₀ (Tn n)) :
      ‖A n t‖ ≤ M ∧ (∀ᵐ r : ℝ, r ≤ 0 → A n t r = 0) := henergy n _ (hq n) t ht' (hp n t ht')
  obtain ⟨k,hk,Q,hQ,hsol,hj⟩ := exists_weak_hartree_limit (Qn:=A) hM hT hs
    (fun n t ht' => (hb n t ht').1) (fun n t ht' => (hb n t ht').2)
  have hstr : localStrichartz Q t₀ T := localStrichartz_of_joint_weak_energy (Qn := fun i => A (k i)) hj (by
    intro a b ha hab hb'
    obtain ⟨C,hC,hbd⟩ := hspace a b ha hab hb'
    refine ⟨C,hC,?_⟩
    filter_upwards [hk.tendsto_atTop.eventually hbd] with i hi using hi _ (hq (k i)) (hstay (k i)))
  have hqt : ∀ᶠ t in 𝓝[<] T, bubbleTube (Q t) ((T-t)^2)⁻¹ (1/8) := by
    filter_upwards [htube,self_mem_nhdsWithin,
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht) : Ioi t₀ ∈ 𝓝[<] T)] with t htk htT ht0
    apply bubbleTube_of_weak_limit (hj t ⟨ht0,htT⟩ id (fun _ => t) tendsto_id tendsto_const_nhds)
    have hend := (hT.comp hk.tendsto_atTop).eventually (Ioi_mem_nhds (show t < T from htT))
    filter_upwards [hk.tendsto_atTop.eventually htk,hend] with i hi hiT
    exact hi _ (hq (k i)) ⟨ht0,hiT⟩ (hp _ _ ⟨ht0,hiT⟩)
  exact ⟨Q,hQ,hsol,hstr,(fun w t ht' => (inner_continuousAt_of_joint (Qn:=fun i => A (k i)) ht' hj w).continuousWithinAt),
    quadratic_tube_rate_and_nonextension hqt⟩

theorem exists_rate_from_finite_flows {t₀ T M : ℝ} {Tn : ℕ → ℝ}
    (ht : t₀ < T) (hends : ∀ n, t₀ < Tn n) (hT : Tendsto Tn atTop (𝓝 T)) (hM : 0 ≤ M)
    (F : (n : ℕ) → ShootingFlow (Tn n-t₀))
    (hPDE : ∀ n q, q ∈ Icc (-1:ℝ) 1 → ∀ t ∈ Ioo t₀ (Tn n), (q,Tn n-t) ∈ (F n).domain →
      ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
        HasDerivAt (fun x => testedField φ ((F n).trajectory q x))
          (testedRHS φ ((F n).trajectory q t)) t)
    (henergy : ∀ n q, q ∈ Icc (-1:ℝ) 1 → ∀ t ∈ Ioo t₀ (Tn n),
      trapped (F n).domain (F n).mode (Tn n-t) q →
      ‖(F n).trajectory q t‖ ≤ M ∧ (∀ᵐ r : ℝ, r ≤ 0 → (F n).trajectory q t r = 0))
    (htube : ∀ᶠ t in 𝓝[<] T, ∀ᶠ n in atTop, ∀ q ∈ Icc (-1:ℝ) 1, t ∈ Ioo t₀ (Tn n) →
      trapped (F n).domain (F n).mode (Tn n-t) q →
      bubbleTube ((F n).trajectory q t) ((T-t)^2)⁻¹ (1/8))
    (hspace : ∀ a b : ℝ, t₀ < a → a < b → b < T → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ n in atTop, ∀ q ∈ Icc (-1:ℝ) 1, trapped (F n).domain (F n).mode (Tn n-t₀) q →
        AEMeasurable (fun t => radialGradientSixth ((F n).trajectory q t)) (volume.restrict (Icc a b)) ∧
        (∫⁻ t in Icc a b, (radialGradientSixth ((F n).trajectory q t))^(1/3 : ℝ)) ≤ C) :
    ∃ Q : ℝ → RayL2, (∀ t, ‖Q t‖ ≤ M ∧ ∀ᵐ r : ℝ, r ≤ 0 → Q t r = 0) ∧
      satisfiesHartree Q t₀ T ∧ localStrichartz Q t₀ T ∧
      quadraticRate Q T ∧ ∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z) := by
  obtain ⟨Q,he,hp,hs,_,hr,hn⟩ := exists_weakly_continuous_rate_from_finite_flows
    ht hends hT hM F hPDE henergy htube hspace
  exact ⟨Q,he,hp,hs,hr,hn⟩

#print axioms exists_weakly_continuous_rate_from_finite_flows
#print axioms exists_rate_from_finite_flows
end HBL.TypeIIDynamicSelection.QuadraticShootingLimit
