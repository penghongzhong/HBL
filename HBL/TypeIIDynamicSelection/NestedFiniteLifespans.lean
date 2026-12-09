import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-! Optimized lifespans for nested finite tests closed under shortening. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.NestedFiniteLifespans

def Downward (P : ℕ→ℝ→Prop) := ∀ {k j : ℕ} {h g : ℝ}, P k h → j≤k → 0<g → g≤h → P j g

def commonTimes (P : ℕ→ℝ→Prop) : Set ℝ := insert 0 {h | h∈Ioc 0 1 ∧ ∀ k, P k h}
def common (P : ℕ→ℝ→Prop) : ℝ := sSup (commonTimes P)

def stageTimes (P : ℕ→ℝ→Prop) (k : ℕ) : Set ℝ :=
  insert 0 {h | h∈Ioc 0 1 ∧ P k h}

def stageHorizon (P : ℕ→ℝ→Prop) (k : ℕ) : ℝ := sSup (stageTimes P k)

private theorem ne (P : ℕ→ℝ→Prop) (k : ℕ) :
    (stageTimes P k).Nonempty := ⟨0,mem_insert _ _⟩
private theorem upper (P : ℕ→ℝ→Prop) (k : ℕ) :
    1∈upperBounds (stageTimes P k) := by
  intro h hh
  rcases hh with e|⟨hs,_⟩
  · rw [e]; norm_num
  · exact hs.2

theorem stageHorizon_bounds (P : ℕ→ℝ→Prop) (k : ℕ) :
    0≤stageHorizon P k ∧ stageHorizon P k≤1 :=
  ⟨le_csSup ⟨1,upper P k⟩ (mem_insert _ _),
    csSup_le (ne P k) (upper P k)⟩

theorem stageHorizon_antitone (P : ℕ→ℝ→Prop) (down : Downward P) : Antitone (stageHorizon P) := by
  intro i j hij
  apply csSup_le (ne P j)
  intro h hh
  apply le_csSup ⟨1,upper P i⟩
  rcases hh with e|⟨hs,w⟩
  · exact Or.inl e
  · exact Or.inr ⟨hs,down w hij hs.1 le_rfl⟩

private theorem stages_bddBelow (P : ℕ→ℝ→Prop) :
    BddBelow (range (stageHorizon P)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (stageHorizon_bounds P k).1

theorem common_eq_iInf (P : ℕ→ℝ→Prop) (down : Downward P) :
    common P=⨅ k,stageHorizon P k := by
  let S := commonTimes P
  have nS : S.Nonempty := ⟨0,mem_insert _ _⟩
  have upperS : (1:ℝ)∈upperBounds S := by
    intro h hh
    rcases hh with e|⟨hs,_⟩
    · rw [e]; norm_num
    · exact hs.2
  have posS : 0≤sSup S := le_csSup ⟨1,upperS⟩ (mem_insert _ _)
  let v := ⨅ k,stageHorizon P k
  have bound (k : ℕ) : v≤stageHorizon P k := ciInf_le (stages_bddBelow P) k
  change sSup S=v
  apply le_antisymm
  · apply le_ciInf
    intro k
    apply csSup_le nS
    intro h hh
    apply le_csSup ⟨1,upper P k⟩
    rcases hh with e|⟨hs,ws⟩
    · exact Or.inl e
    · exact Or.inr ⟨hs,ws k⟩
  · by_contra! fail
    obtain ⟨r,left,right⟩ := exists_between fail
    have pr := posS.trans_lt left
    have r1 := (right.trans_le (bound 0)).le.trans (stageHorizon_bounds P 0).2
    have all (k : ℕ) : P k r := by
      obtain ⟨h,hh,hr⟩ := exists_lt_of_lt_csSup (ne P k) (right.trans_le (bound k))
      rcases hh with e|⟨_,w⟩
      · exact False.elim ((not_lt_of_ge pr.le) (e ▸ hr))
      · exact down w le_rfl pr hr.le
    exact (not_le_of_gt left) (le_csSup ⟨1,upperS⟩ (show r∈S from Or.inr ⟨⟨pr,r1⟩,all⟩))

theorem stageHorizon_tendsto (P : ℕ→ℝ→Prop) (down : Downward P) :
    Tendsto (stageHorizon P) atTop (𝓝 (common P)) := by
  rw [common_eq_iInf P down]
  exact tendsto_atTop_ciInf (stageHorizon_antitone P down) (stages_bddBelow P)

#print axioms stageHorizon_antitone
#print axioms common_eq_iInf
#print axioms stageHorizon_tendsto
end HBL.TypeIIDynamicSelection.NestedFiniteLifespans
