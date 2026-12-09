import HBL.TypeIIDynamicSelection.GalerkinStrongWindows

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

theorem stageHorizon_antitone (T M : ℝ) (budget : ℕ→ℝ≥0∞) : Antitone (stageHorizon T M budget) := by
  intro i j hij
  apply csSup_le (ne T M budget j)
  intro h hh
  apply le_csSup ⟨1,upper T M budget i⟩
  rcases hh with e|⟨hs,w⟩
  · exact Or.inl e
  · exact Or.inr ⟨hs,strong_witness_restrict w hij hs.1 le_rfl⟩

private theorem stages_bddBelow (T M : ℝ) (budget : ℕ→ℝ≥0∞) :
    BddBelow (range (stageHorizon T M budget)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (stageHorizon_bounds T M budget k).1

theorem commonStrongHorizon_eq_iInf (T M : ℝ) (budget : ℕ→ℝ≥0∞) :
    commonStrongHorizon T M budget=⨅ k,stageHorizon T M budget k := by
  let S := commonLengths T M budget
  have nS : S.Nonempty := ⟨0,mem_insert _ _⟩
  have upperS : (1:ℝ)∈upperBounds S := by
    intro h hh
    rcases hh with e|⟨hs,_⟩
    · rw [e]; norm_num
    · exact hs.2
  have posS : 0≤sSup S := le_csSup ⟨1,upperS⟩ (mem_insert _ _)
  let v := ⨅ k,stageHorizon T M budget k
  have bound (k : ℕ) : v≤stageHorizon T M budget k := ciInf_le (stages_bddBelow T M budget) k
  change sSup S=v
  apply le_antisymm
  · apply le_ciInf
    intro k
    apply csSup_le nS
    intro h hh
    apply le_csSup ⟨1,upper T M budget k⟩
    rcases hh with e|⟨hs,ws⟩
    · exact Or.inl e
    · exact Or.inr ⟨hs,ws k⟩
  · by_contra! fail
    obtain ⟨r,left,right⟩ := exists_between fail
    have pr := posS.trans_lt left
    have r1 := (right.trans_le (bound 0)).le.trans (stageHorizon_bounds T M budget 0).2
    have all (k : ℕ) : StrongWitness T M budget k r := by
      obtain ⟨h,hh,hr⟩ := exists_lt_of_lt_csSup (ne T M budget k) (right.trans_le (bound k))
      rcases hh with e|⟨_,w⟩
      · exact False.elim ((not_lt_of_ge pr.le) (e ▸ hr))
      · exact strong_witness_restrict w le_rfl pr hr.le
    exact (not_le_of_gt left) (le_csSup ⟨1,upperS⟩ (show r∈S from Or.inr ⟨⟨pr,r1⟩,all⟩))

theorem stageHorizon_tendsto (T M : ℝ) (budget : ℕ→ℝ≥0∞) :
    Tendsto (stageHorizon T M budget) atTop (𝓝 (commonStrongHorizon T M budget)) := by
  rw [commonStrongHorizon_eq_iInf]
  exact tendsto_atTop_ciInf (stageHorizon_antitone T M budget) (stages_bddBelow T M budget)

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
