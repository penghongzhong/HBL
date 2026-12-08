import HBL.TypeIIDynamicSelection.QuadraticShootingLimit
import HBL.TypeIIDynamicSelection.QuadraticStrongSolution

/-! Passage from partial exact flows and their uniform estimates to the full
strong radial Hartree solution with the observable quadratic rate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticFiniteFlowExistence
open TerminalMassRigidity QuadraticTypeII QuadraticWeakTube QuadraticWeakLimit
open QuadraticShootingLimit QuadraticFiniteFlowSelection

theorem existence_from_finite_flows {t₀ T M : ℝ} {Tn : ℕ → ℝ}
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
    existenceWithQuadraticRate := by
  obtain ⟨Q,hQ,sol,space,weak,rate,sing⟩ := exists_weakly_continuous_rate_from_finite_flows
    ht hends hT hM F hPDE henergy htube hspace
  obtain ⟨t₁,h₁,h₂⟩ := exists_between ht
  have inc : Ico t₁ T ⊆ Ioo t₀ T := fun t h => ⟨h₁.trans_le h.1,h.2⟩
  have cont := QuadraticStrongSolution.solution_continuousOn (Q:=Q) (M:=M+1)
    (by linarith) (fun t _ => by linarith [(hQ t).1]) space sol weak (fun t _ => (hQ t).2)
  refine ⟨t₁,T,h₂,Q,fun t _ => (hQ t).2,cont.mono inc,?_,?_,⟨M,fun t _ => (hQ t).1⟩,sing,rate⟩
  · exact fun t h => sol t ⟨h₁.trans h.1,h.2⟩
  · exact fun a b ha hab hb => space a b (h₁.trans ha) hab hb

#print axioms existence_from_finite_flows
end HBL.TypeIIDynamicSelection.QuadraticFiniteFlowExistence
