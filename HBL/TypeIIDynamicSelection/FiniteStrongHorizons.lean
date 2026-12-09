import HBL.TypeIIDynamicSelection.GalerkinStrongWindows
import HBL.TypeIIDynamicSelection.NestedFiniteLifespans

/-! The joint strong horizon is the monotone limit of the largest
admissible lengths of individual finite tests on the same Galerkin orbit. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.FiniteStrongHorizons
open GalerkinStrongWindows

def stageTimes (T M : ℝ) (budget : ℕ→ℝ≥0∞) (k : ℕ) : Set ℝ :=
  insert 0 {h | h∈Ioc 0 1 ∧ StrongWitness T M budget k h}

def stageHorizon (T M : ℝ) (budget : ℕ→ℝ≥0∞) (k : ℕ) : ℝ := sSup (stageTimes T M budget k)

private theorem ne (T M : ℝ) (budget : ℕ→ℝ≥0∞) (k : ℕ) :
    (stageTimes T M budget k).Nonempty := ⟨0,mem_insert _ _⟩
private theorem upper (T M : ℝ) (budget : ℕ→ℝ≥0∞) (k : ℕ) :
    1∈upperBounds (stageTimes T M budget k) := by
  intro h hh
  rcases hh with e|⟨hs,_⟩
  · rw [e]; norm_num
  · exact hs.2

theorem stageHorizon_bounds (T M : ℝ) (budget : ℕ→ℝ≥0∞) (k : ℕ) :
    0≤stageHorizon T M budget k ∧ stageHorizon T M budget k≤1 :=
  ⟨le_csSup ⟨1,upper T M budget k⟩ (mem_insert _ _),
    csSup_le (ne T M budget k) (upper T M budget k)⟩


private theorem restricts (T M : ℝ) (budget : ℕ→ℝ≥0∞) :
    NestedFiniteLifespans.Downward (StrongWitness T M budget) := fun w hj hg hgh =>
  strong_witness_restrict w hj hg hgh

theorem stageHorizon_antitone (T M : ℝ) (budget : ℕ→ℝ≥0∞) : Antitone (stageHorizon T M budget) :=
  NestedFiniteLifespans.stageHorizon_antitone _ (restricts T M budget)

theorem commonStrongHorizon_eq_iInf (T M : ℝ) (budget : ℕ→ℝ≥0∞) :
    commonStrongHorizon T M budget=⨅ k,stageHorizon T M budget k :=
  NestedFiniteLifespans.common_eq_iInf _ (restricts T M budget)

theorem stageHorizon_tendsto (T M : ℝ) (budget : ℕ→ℝ≥0∞) :
    Tendsto (stageHorizon T M budget) atTop (𝓝 (commonStrongHorizon T M budget)) :=
  NestedFiniteLifespans.stageHorizon_tendsto _ (restricts T M budget)

theorem positive_stages :
    ∃ M : ℝ, ∀ (budget : ℕ→ℝ≥0∞) (T : ℝ) (k : ℕ), 0<stageHorizon T M budget k := by
  obtain ⟨M,all⟩ := all_finite_strong_stages_realized
  refine ⟨M,?_⟩
  intro budget T k
  obtain ⟨g,hg,h₁,w⟩ := all budget T k
  exact hg.trans_le (le_csSup ⟨1,upper T M budget k⟩
    (show g∈stageTimes T M budget k from Or.inr ⟨⟨hg,h₁⟩,w⟩))

#print axioms stageHorizon_bounds
#print axioms stageHorizon_antitone
#print axioms commonStrongHorizon_eq_iInf
#print axioms stageHorizon_tendsto
#print axioms positive_stages
end HBL.TypeIIDynamicSelection.FiniteStrongHorizons
