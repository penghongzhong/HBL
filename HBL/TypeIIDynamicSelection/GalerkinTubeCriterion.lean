import HBL.TypeIIDynamicSelection.GalerkinDataBlowup
import HBL.TypeIIDynamicSelection.QuadraticGalerkinSpacetime
import HBL.TypeIIDynamicSelection.QuadraticGalerkinTerminalOrbit

/-! Two quantitative preterminal estimates suffice. The uniform bound on the
critical energy, all weak equations, time regularity, and both inequalities
for the radius of the limiting solution are deduced. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.GalerkinTubeCriterion
open TerminalMassRigidity QuadraticTypeII QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open GalerkinDataBlowup QuadraticBubbleCoordinate QuadraticGalerkinTerminalOrbit QuadraticGalerkinSpacetime

/-- A numerical time integral bound on each interior interval. Each integrand
is measurable for every resolution by the finite dimensional equation. -/
def interiorBound (A : ℕ → ℝ → RayL2) (t₀ T : ℝ) : Prop :=
  ∀ a b : ℝ, t₀<a → a<b → b<T → ∃ K : ℝ≥0∞, K<⊤ ∧ ∀ᶠ n in atTop,
    (∫⁻ t in Icc a b, (radialGradientSixth (A n t))^(1/3:ℝ))≤K

theorem quadratic_of_uniform_tube {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {t₀ T : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ht : t₀<T) (hend : ∀ n, τ n≤T)
    (tube : ∀ n t, t∈Ioo t₀ (τ n) → ∀ h : 0<((T-t)^2)⁻¹,
      ‖fields m τ z n t-ground h‖≤1/64)
    (localBound : interiorBound (fields m τ z) t₀ T) :
    existenceWithQuadraticRate := by
  apply quadratic_of_terminal_data (c:=1/16) (C:=16) (M:=Real.sqrt Real.pi+1) z hm hτ ht
    (by positivity) (by norm_num) (by norm_num)
  constructor
  · intro n t h
    have hl := inv_pos.mpr (pow_pos (sub_pos.mpr (h.2.trans_le (hend n))) 2)
    have bd := norm_le_norm_sub_add (fields m τ z n t) (ground hl)
    linarith [tube n t h hl,ground_bound hl]
  · intro a b ha hab hb
    obtain ⟨K,hK,h⟩ := localBound a b ha hab hb
    exact ⟨K,hK,h.mono fun n hn => ⟨(orbit_spacetime_bound (m n) (τ n) (z n) a b).1,hn⟩⟩
  · filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht) :
      Ioi t₀ ∈ 𝓝[<] T)] with t htT h0
    have hl := pow_pos (sub_pos.mpr (show t<T from htT)) 2
    filter_upwards [hτ.eventually (Ioi_mem_nhds (show t<T from htT))] with n hn
    apply detection_near_ground (inv_pos.mpr hl) (tube n t ⟨h0,hn⟩ _)
    all_goals rw [inv_mul_cancel₀ hl.ne']; norm_num

#print axioms quadratic_of_uniform_tube
end HBL.TypeIIDynamicSelection.GalerkinTubeCriterion
