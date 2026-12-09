import HBL.TypeIIDynamicSelection.MeshWindowChecks
import HBL.TypeIIDynamicSelection.PositiveFiniteHorizons

/-! Every finite set of kinetic and spacetime conditions has a genuine
positive-length witness. A uniform positive duration must use one orbit per
stage for the mass, current, energy and mesh estimates together. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.GalerkinStrongWindows
open QuadraticGalerkinHierarchy QuadraticGalerkinSequence GalerkinMassBalance LocalMassClock
  GalerkinRadialDifferences MeshWindowChecks GalerkinCommonHorizon

def StrongWitness (T M : ℝ) (budget : ℕ→ℝ≥0∞) (k : ℕ) (h : ℝ) : Prop :=
  ∃ n : ℕ, k≤n ∧ ∃ l : ℝ, 0<l ∧ l≤1/((k:ℝ)+1) ∧
  ∃ z : Fin (count n) → ℂ, ∃ d B : ℝ,
    clockOn (orbitField n T z) (orbitResidual n T z) 1 T l (1/4) 4 (T-h) d B ∧
    (∀ t∈Icc (T-h) T, ‖orbit n T z t‖≤M) ∧
    (1/2≤∫ r in (5:ℝ)..6, ‖orbitField n T z T r‖^2) ∧
    sampleChecks (orbit n T z) T h k budget

theorem strong_witness_restrict {T M h g : ℝ} {budget : ℕ→ℝ≥0∞} {k j : ℕ}
    (w : StrongWitness T M budget k h) (hj : j≤k) (hg : 0<g) (hgh : g≤h) :
    StrongWitness T M budget j g := by
  obtain ⟨n,hn,l,hl,hcap,z,d,B,clock,energy,tail,sampling⟩ := w
  have cb : 1/((k:ℝ)+1) ≤ 1/((j:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hj 1
  have sub : T-h≤T-g := by linarith
  refine ⟨n,hj.trans hn,l,hl,hcap.trans cb,z,d,B,clockOn_restrict clock sub (by linarith),
    fun t ht => energy t ⟨sub.trans ht.1,ht.2⟩,tail,?_⟩
  intro p q hp hq
  apply le_trans _ (sampling p q (hp.trans hj) (hq.trans hj))
  exact setLIntegral_mono_set (Icc_subset_Icc_left sub)

theorem strong_witness_at_short_time {T M h : ℝ} {k : ℕ} (w : Witness T M k h)
    (hh : 0<h) (budget : ℕ→ℝ≥0∞) :
    ∃ g : ℝ, 0<g ∧ g≤1 ∧ StrongWitness T M budget k g := by
  let g := min (min h (mesh k)) 1 /2
  have hm : 0<mesh k := by unfold mesh; positivity
  have p : 0<min (min h (mesh k)) 1 := lt_min (lt_min hh hm) zero_lt_one
  have pos : 0<g := half_pos p
  have lt : g<min (min h (mesh k)) 1 := half_lt_self p
  have le := lt.le.trans (min_le_left _ _)
  obtain ⟨n,hn,l,hl,hcap,z,d,B,clock,energy,tail⟩ :=
    witness_restrict w (j:=k) le_rfl pos (le.trans (min_le_left _ _))
  exact ⟨g,pos,lt.le.trans (min_le_right _ _),n,hn,l,hl,hcap,z,d,B,clock,energy,tail,
    checks_of_short_window _ ((lt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)) budget⟩

/-- Every stage really is realizable. For tiny windows all its finitely many
preterminal integration intervals are empty, with no bound inferred on larger ones. -/
theorem all_finite_strong_stages_realized :
    ∃ M : ℝ, ∀ (budget : ℕ→ℝ≥0∞) (T : ℝ) (k : ℕ),
      ∃ g : ℝ, 0<g ∧ g≤1 ∧ StrongWitness T M budget k g := by
  obtain ⟨M,level⟩ := exists_uniform_positive_finite_horizons
  refine ⟨M,?_⟩
  intro budget T k
  obtain ⟨g,hg,w⟩ := exists_witness_of_positive_horizon (level T k)
  exact strong_witness_at_short_time w hg budget

def commonLengths (T M : ℝ) (budget : ℕ→ℝ≥0∞) : Set ℝ :=
  insert 0 {h | h∈Ioc 0 1 ∧ ∀ k : ℕ, StrongWitness T M budget k h}

def commonStrongHorizon (T M : ℝ) (budget : ℕ→ℝ≥0∞) : ℝ :=
  sSup (commonLengths T M budget)

theorem positive_strong_horizon_iff {T M : ℝ} {budget : ℕ→ℝ≥0∞} :
    0<commonStrongHorizon T M budget ↔
      ∃ h : ℝ, 0<h ∧ h≤1 ∧ ∀ k : ℕ, StrongWitness T M budget k h := by
  have ne : (commonLengths T M budget).Nonempty := ⟨0,mem_insert _ _⟩
  have bound : 1 ∈ upperBounds (commonLengths T M budget) := by
    intro h hh
    rcases hh with hz|⟨hI,_⟩
    · rw [hz]; norm_num
    · exact hI.2
  constructor
  · intro hpos
    obtain ⟨h,hm,hh⟩ := exists_lt_of_lt_csSup ne hpos
    rcases hm with hz|⟨hI,all⟩
    · exact False.elim ((lt_irrefl (0:ℝ)) (hz ▸ hh))
    · exact ⟨h,hh,hI.2,all⟩
  · rintro ⟨h,hh,h₁,all⟩
    exact hh.trans_le (le_csSup ⟨1,bound⟩
      (show h∈commonLengths T M budget from Or.inr ⟨⟨hh,h₁⟩,all⟩))

#print axioms strong_witness_restrict
#print axioms strong_witness_at_short_time
#print axioms all_finite_strong_stages_realized
#print axioms positive_strong_horizon_iff
end HBL.TypeIIDynamicSelection.GalerkinStrongWindows
