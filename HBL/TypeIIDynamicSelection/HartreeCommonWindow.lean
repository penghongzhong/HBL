import HBL.TypeIIDynamicSelection.HartreeFirstMassBlowup
import HBL.TypeIIDynamicSelection.LocalMassClock

/-! Extract the original continuum equation from clocks defined on one time
interval. These clocks are realized at every positive terminal radius on
individual windows by UniformLocalOrbits. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.HartreeCommonWindow
open TerminalMassRigidity QuadraticTypeII QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open GalerkinDataBlowup GalerkinMassBalance FirstMassRadius DynamicMassRadius LocalMassClock
open HartreeFirstMassBlowup GalerkinRadialDifferences GalerkinMassBlowup HartreeMeasuredBlowup

theorem tests_of_windows {K T a : ℝ} {m : ℕ → ℕ} {z : (n : ℕ) → Fin (count (m n)) → ℂ}
    {l d B : ℕ → ℝ} (ha : a<T) (hl : Tendsto l atTop (𝓝 0))
    (rows : ∀ k, clockOn (orbitField (m k) T (z k)) (orbitResidual (m k) T (z k))
      K T (l k) (1/4) 4 a (d k) (B k)) :
    LevelTests (τ:=fun _ => T) z d B l a K (1/4) 4 := by
  refine ⟨fun _ => ha.le,fun k => (rows k).2.1,?_,?_,?_,?_,?_,?_,hl⟩
  · intro k t ht
    exact ((rows k).2.2.2.2.2.2.1 t ht).1
  · intro k t ht
    obtain ⟨_,_,h₁,h₂,_,_,pts,_⟩ := rows k
    exact ⟨B k,⟨h₁.le.trans h₂.le,le_rfl⟩,(pts t ht).2.1⟩
  · intro k t ht
    exact ((rows k).2.2.2.2.2.2.1 t ht).2.2.2.2.1.ne
  · intro k t ht
    obtain ⟨_,_,_,_,_,_,point,_⟩ := rows k
    have f := (point t ⟨ht.1.le,ht.2.le⟩).2.2.2.2.2
    exact ⟨f.1.le,f.2.le⟩
  · intro k
    exact ⟨(rows k).2.2.1.le,(rows k).2.2.2.1.le⟩
  · intro k
    obtain ⟨_,_,_,_,atT,_,pts,_⟩ := rows k
    have mlevel := (pts T ⟨ha.le,le_rfl⟩).2.2.2.1
    rw [atT] at mlevel
    exact sub_nonneg.mpr mlevel.ge

theorem weak_of_windows {T a M : ℝ} {m : ℕ → ℕ} (z : (k : ℕ) → Fin (count (m k)) → ℂ)
    {l d B : ℕ → ℝ} (ha : a<T) (rank : ∀ k, k≤m k) (pos : ∀ k, 0<l k)
    (small : ∀ k, l k≤1/((k:ℝ)+1))
    (rows : ∀ k, clockOn (orbitField (m k) T (z k)) (orbitResidual (m k) T (z k))
      1 T (l k) (1/4) 4 a (d k) (B k))
    (energy : ∀ k t, t∈Icc a T → ‖orbit (m k) T (z k) t‖≤M) :
    weakMassConcentrationSolution a T 1 (1/64) 64 := by
  have lim := squeeze_zero (fun i => (pos i).le) small tendsto_one_div_add_atTop_nhds_zero_nat
  have hM := (norm_nonneg _).trans (energy 0 T ⟨ha.le,le_rfl⟩)
  have h := exists_weak_mass_rate_of_first_crossings (τ:=fun _ => T) z
    (tendsto_atTop_mono rank tendsto_id) tendsto_const_nhds ha zero_lt_one
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)≤4)
    (tests_of_windows ha lim rows) hM (fun k t ht => energy k t ⟨ht.1.le,ht.2.le⟩)
  norm_num at h ⊢
  exact h

theorem strong_at_level_of_windows {K T a M : ℝ} {m : ℕ → ℕ} (z : (k : ℕ) → Fin (count (m k)) → ℂ)
    {l d B : ℕ → ℝ} (hK : 0<K) (ha : a<T) (rank : ∀ k, k≤m k) (pos : ∀ k, 0<l k)
    (small : ∀ k, l k≤1/((k:ℝ)+1))
    (rows : ∀ k, clockOn (orbitField (m k) T (z k)) (orbitResidual (m k) T (z k))
      K T (l k) (1/4) 4 a (d k) (B k))
    (energy : ∀ k t, t∈Icc a T → ‖orbit (m k) T (z k) t‖≤M)
    (samples : sampledBound (fields m (fun _ => T) z) a T) : measuredBlowupAt (Real.sqrt K) a T := by
  have lim := squeeze_zero (fun i => (pos i).le) small tendsto_one_div_add_atTop_nhds_zero_nat
  have hM := (norm_nonneg _).trans (energy 0 T ⟨ha.le,le_rfl⟩)
  exact exists_radius_and_amplitude_of_first_crossings (τ:=fun _ => T) z
    (tendsto_atTop_mono rank tendsto_id) tendsto_const_nhds ha hK
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)≤4)
    (tests_of_windows ha lim rows) hM (fun k t ht => energy k t ⟨ht.1.le,ht.2.le⟩) samples

theorem strong_of_windows {T a M : ℝ} {m : ℕ → ℕ} (z : (k : ℕ) → Fin (count (m k)) → ℂ)
    {l d B : ℕ → ℝ} (ha : a<T) (rank : ∀ k, k≤m k) (pos : ∀ k, 0<l k)
    (small : ∀ k, l k≤1/((k:ℝ)+1))
    (rows : ∀ k, clockOn (orbitField (m k) T (z k)) (orbitResidual (m k) T (z k))
      1 T (l k) (1/4) 4 a (d k) (B k))
    (energy : ∀ k t, t∈Icc a T → ‖orbit (m k) T (z k) t‖≤M)
    (samples : sampledBound (fields m (fun _ => T) z) a T) : measuredBlowupAt 1 a T := by
  simpa only [Real.sqrt_one] using strong_at_level_of_windows z zero_lt_one ha rank pos small rows energy samples

#print axioms strong_at_level_of_windows
#print axioms tests_of_windows
#print axioms weak_of_windows
#print axioms strong_of_windows
end HBL.TypeIIDynamicSelection.HartreeCommonWindow
