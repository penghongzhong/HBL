import HBL.TypeIIDynamicSelection.GalerkinLevelWindows
import HBL.TypeIIDynamicSelection.NestedFiniteLifespans

/-! Finite-dimensional lifespans at every prescribed positive mass level,
including the normalized mass of the stationary Hartree ground state. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.HartreeWeightedLifespans
open DynamicMassRadius LocalMassClock GalerkinCommonHorizon GalerkinLevelWindows
open WeightedHartreeHorizon HartreeMeasuredBlowup

def stage (K T M : ℝ) := NestedFiniteLifespans.stageHorizon (WitnessAt K T M)

theorem restriction (K T M : ℝ) : NestedFiniteLifespans.Downward (WitnessAt K T M) := by
  intro k j h g w hj hg hgh
  obtain ⟨n,hn,l,hl,hcap,z,d,B,clock,energy,tail,sampling⟩ := w
  have cb : 1/((k:ℝ)+1)≤1/((j:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hj 1
  have sub : T-h≤T-g := by linarith
  refine ⟨n,hj.trans hn,l,hl,hcap.trans cb,z,d,B,clockOn_restrict clock sub (by linarith),
    fun t ht => energy t ⟨sub.trans ht.1,ht.2⟩,tail,?_⟩
  intro q hq
  apply le_trans _ (sampling q (hq.trans hj))
  exact lintegral_mono_set (Icc_subset_Icc_left sub)

theorem lifespan_eq_iInf (K T M : ℝ) : lifespanAt K T M=⨅ k, stage K T M k :=
  NestedFiniteLifespans.common_eq_iInf _ (restriction K T M)

theorem strong_blowup_of_uniform_lower_bound {K T M b : ℝ} (hK : 0<K)
    (hb : 0<b) (uniform : ∀ k, b≤stage K T M k) :
    ∃ a : ℝ, a<T ∧ measuredBlowupAt (Real.sqrt K) a T := by
  apply strong_blowup_of_positive_lifespan_at hK
  rw [lifespan_eq_iInf]
  exact hb.trans_le (le_ciInf uniform)

/-- Each finite optimum is strictly positive. Either the singular solution
exists with both measured rates, or the optimized lifespans shrink to zero. -/
theorem finite_stages_or_strong_blowup {K : ℝ} (hK : 0<K) :
    ∃ M : ℝ, ∀ T : ℝ, (∀ k : ℕ, 0<stage K T M k) ∧ Antitone (stage K T M) ∧
      ((∃ a : ℝ, a<T ∧ measuredBlowupAt (Real.sqrt K) a T) ∨
        Tendsto (stage K T M) atTop (𝓝 0)) := by
  obtain ⟨M,all⟩ := exists_uniform_weighted_stages_at_level hK
  refine ⟨M,?_⟩
  intro T
  let P := WitnessAt K T M
  have pos (k : ℕ) : 0<stage K T M k := by
    obtain ⟨h,hh,w⟩ := all T k
    have bnd : BddAbove (NestedFiniteLifespans.stageTimes P k) := by
      refine ⟨1,?_⟩
      intro x hx
      rcases hx with e|⟨s,_⟩
      · rw [e]; exact zero_le_one
      · exact s.2
    exact hh.1.trans_le (le_csSup bnd
      (show h∈NestedFiniteLifespans.stageTimes P k from Or.inr ⟨hh,w⟩))
  refine ⟨pos,NestedFiniteLifespans.stageHorizon_antitone P (restriction K T M),?_⟩
  by_cases hp : 0<lifespanAt K T M
  · exact Or.inl (strong_blowup_of_positive_lifespan_at hK hp)
  · have nonneg : 0≤lifespanAt K T M := by
      rw [lifespan_eq_iInf]
      exact le_ciInf (fun k => (pos k).le)
    have eq := le_antisymm (le_of_not_gt hp) nonneg
    have lim : Tendsto (stage K T M) atTop (𝓝 (lifespanAt K T M)) :=
      NestedFiniteLifespans.stageHorizon_tendsto P (restriction K T M)
    exact Or.inr (eq ▸ lim)

theorem ground_level_alternative :
    ∃ M : ℝ, ∀ T : ℝ, (∀ k : ℕ, 0<stage massFraction T M k) ∧
      Antitone (stage massFraction T M) ∧
      ((∃ a : ℝ, a<T ∧ measuredBlowupAt (Real.sqrt massFraction) a T) ∨
        Tendsto (stage massFraction T M) atTop (𝓝 0)) := by
  apply finite_stages_or_strong_blowup
  unfold massFraction
  linarith [Real.pi_lt_four]

#print axioms lifespan_eq_iInf
#print axioms strong_blowup_of_uniform_lower_bound
#print axioms finite_stages_or_strong_blowup
#print axioms ground_level_alternative
end HBL.TypeIIDynamicSelection.HartreeWeightedLifespans
