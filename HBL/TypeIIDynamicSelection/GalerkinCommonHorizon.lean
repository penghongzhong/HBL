import HBL.TypeIIDynamicSelection.LocalMassClock
import HBL.TypeIIDynamicSelection.GalerkinMassBalance

/-! The largest backward physical time compatible with genuine finite
orbits, shrinking terminal radii, a fixed exterior mass and bounded energy.
Positivity of its infimum has an exact fixed-window formulation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GalerkinCommonHorizon
open QuadraticGalerkinHierarchy QuadraticGalerkinSequence GalerkinMassBalance LocalMassClock

def Witness (T M : ℝ) (k : ℕ) (h : ℝ) : Prop :=
  ∃ n : ℕ, k≤n ∧ ∃ l : ℝ, 0<l ∧ l≤1/((k:ℝ)+1) ∧
  ∃ z : Fin (count n) → ℂ, ∃ d B : ℝ,
    clockOn (orbitField n T z) (orbitResidual n T z) 1 T l (1/4) 4 (T-h) d B ∧
    (∀ t∈Icc (T-h) T, ‖orbit n T z t‖≤M) ∧
    1/2≤∫ r in (5:ℝ)..6, ‖orbitField n T z T r‖^2

def times (T M : ℝ) (k : ℕ) : Set ℝ := insert 0 {h | h∈Ioc 0 1 ∧ Witness T M k h}

def horizon (T M : ℝ) (k : ℕ) : ℝ := sSup (times T M k)

def commonHorizon (T M : ℝ) : ℝ := ⨅ k, horizon T M k

theorem clockOn_restrict {F e : ℝ→ℝ→ℂ} {K T l c C a b d B : ℝ}
    (clock : clockOn F e K T l c C a d B) (hab : a≤b) (hb : b<T) :
    clockOn F e K T l c C b d B := by
  obtain ⟨_,hd,hld,hlB,term,cont,tests,rate⟩ := clock
  have sub := Icc_subset_Icc_left (b:=T) hab
  exact ⟨hb,hd,hld,hlB,term,cont.mono sub,fun t ht => tests t (sub ht),
    fun s t hs => rate s t (hab.trans hs)⟩

theorem witness_restrict {T M h g : ℝ} {k j : ℕ} (w : Witness T M k h)
    (hj : j≤k) (hg : 0<g) (hgh : g≤h) : Witness T M j g := by
  obtain ⟨n,hn,l,hl,hcap,z,d,B,clock,energy,tail⟩ := w
  have cast : (j:ℝ)≤(k:ℝ) := by exact_mod_cast hj
  have cap : 1/((k:ℝ)+1)≤1/((j:ℝ)+1) := by
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have sub : T-h≤T-g := by linarith
  exact ⟨n,hj.trans hn,l,hl,hcap.trans cap,z,d,B,clockOn_restrict clock sub (by linarith),
    fun t ht => energy t ⟨sub.trans ht.1,ht.2⟩,tail⟩

private theorem times_nonempty (T M : ℝ) (k : ℕ) : (times T M k).Nonempty :=
  ⟨0,mem_insert _ _⟩

private theorem times_bound (T M : ℝ) (k : ℕ) : 1 ∈ upperBounds (times T M k) := by
  intro h hh
  rcases hh with e|⟨hs,_⟩
  · rw [e]; norm_num
  · exact hs.2

theorem horizon_bounds (T M : ℝ) (k : ℕ) : 0≤horizon T M k ∧ horizon T M k≤1 :=
  ⟨le_csSup ⟨1,times_bound T M k⟩ (mem_insert _ _),csSup_le (times_nonempty T M k) (times_bound T M k)⟩

theorem horizon_antitone (T M : ℝ) : Antitone (horizon T M) := by
  intro i j hij
  apply csSup_le (times_nonempty T M j)
  intro h hh
  apply le_csSup ⟨1,times_bound T M i⟩
  rcases hh with e|⟨hs,w⟩
  · exact Or.inl e
  · exact Or.inr ⟨hs,witness_restrict w hij hs.1 le_rfl⟩

private theorem horizon_bddBelow (T M : ℝ) : BddBelow (range (horizon T M)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (horizon_bounds T M k).1

theorem horizon_tendsto (T M : ℝ) : Tendsto (horizon T M) atTop (𝓝 (commonHorizon T M)) :=
  tendsto_atTop_ciInf (horizon_antitone T M) (horizon_bddBelow T M)

theorem commonHorizon_bounds (T M : ℝ) : 0≤commonHorizon T M ∧ commonHorizon T M≤1 := by
  exact ⟨le_ciInf (fun k => (horizon_bounds T M k).1),
    (ciInf_le (horizon_bddBelow T M) 0).trans (horizon_bounds T M 0).2⟩

theorem horizon_pos_of_witness {T M h : ℝ} {k : ℕ} (hg : 0<h) (w : Witness T M k h) :
    0<horizon T M k := by
  let g := min h 1
  have pos : 0<g := lt_min hg zero_lt_one
  exact pos.trans_le (le_csSup ⟨1,times_bound T M k⟩
    (show g∈times T M k from Or.inr ⟨⟨pos,min_le_right _ _⟩,
      witness_restrict w le_rfl pos (min_le_left _ _)⟩))

theorem exists_witness_of_positive_horizon {T M : ℝ} {k : ℕ} (hp : 0<horizon T M k) :
    ∃ g : ℝ, 0<g ∧ Witness T M k g := by
  obtain ⟨g,hg,pos⟩ := exists_lt_of_lt_csSup (times_nonempty T M k) hp
  rcases hg with e|⟨_,w⟩
  · exact False.elim (lt_irrefl 0 (e ▸ pos))
  · exact ⟨g,pos,w⟩

/-- Every strictly smaller positive common length works uniformly in k,
even when the two extrema defining the horizon are never attained. -/
theorem witness_at_shorter_horizon {T M h : ℝ} (hh : 0<h) (hs : h<commonHorizon T M) (k : ℕ) :
    Witness T M k h := by
  have hk : h<horizon T M k := hs.trans_le (ciInf_le (horizon_bddBelow T M) k)
  obtain ⟨g,hg,hgh⟩ := exists_lt_of_lt_csSup (times_nonempty T M k) hk
  rcases hg with e|⟨_,w⟩
  · exact False.elim ((not_lt_of_ge hh.le) (e ▸ hgh))
  · exact witness_restrict w le_rfl hh hgh.le

theorem witnesses_of_positive_horizon {T M : ℝ} (hp : 0<commonHorizon T M) :
    ∃ h : ℝ, 0<h ∧ h≤1 ∧ ∀ k : ℕ, Witness T M k h := by
  let h := commonHorizon T M/2
  have hh : 0<h := half_pos hp
  have hs : h<commonHorizon T M := half_lt_self hp
  exact ⟨h,hh,hs.le.trans (commonHorizon_bounds T M).2,witness_at_shorter_horizon hh hs⟩

theorem positive_horizon_iff {T M : ℝ} : 0<commonHorizon T M ↔
    ∃ h : ℝ, 0<h ∧ h≤1 ∧ ∀ k : ℕ, Witness T M k h := by
  refine ⟨witnesses_of_positive_horizon,?_⟩
  rintro ⟨h,hh,h₁,ws⟩
  apply hh.trans_le
  apply le_ciInf
  intro k
  exact le_csSup ⟨1,times_bound T M k⟩ (show h∈times T M k from Or.inr ⟨⟨hh,h₁⟩,ws k⟩)

#print axioms clockOn_restrict
#print axioms witness_restrict
#print axioms horizon_bounds
#print axioms horizon_antitone
#print axioms horizon_tendsto
#print axioms commonHorizon_bounds
#print axioms exists_witness_of_positive_horizon
#print axioms horizon_pos_of_witness
#print axioms witness_at_shorter_horizon
#print axioms witnesses_of_positive_horizon
#print axioms positive_horizon_iff
end HBL.TypeIIDynamicSelection.GalerkinCommonHorizon
