import HBL.TypeIIDynamicSelection.PositiveMassLevelOrbits
import HBL.TypeIIDynamicSelection.WeightedHartreeHorizon

/-! Uniform short physical windows at *every* positive mass level. The same
finite orbit on the entire nonempty window realizes both its clock and all
finitely many unweighted and weighted spacetime measurements. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.GalerkinLevelWindows
open QuadraticGalerkinHierarchy QuadraticGalerkinSequence GalerkinMassBalance
  DynamicMassRadius LocalMassClock GalerkinLocalClock UniformLocalOrbits FixedMeshEnergy
  GalerkinRadialDifferences GalerkinCommonHorizon WeightedHartreeHorizon PositiveMassLevelOrbits

theorem exists_uniform_windows_at_level {K : ℝ} (hK : 0<K) :
    ∃ M : ℝ, ∀ {l ε : ℝ}, 0<l → l<1 → 0<ε → ∀ (T : ℝ) (k : ℕ), ∀ᶠ n : ℕ in atTop,
      ∃ (z : Fin (count n) → ℂ) (h d B : ℝ), 0<h ∧ h≤1 ∧
        clockOn (orbitField n T z) (orbitResidual n T z) K T l (1/4) 4 (T-h) d B ∧
        (∀ t∈Icc (T-h) T, ‖orbit n T z t‖<M ∧ |shell (orbitField n T z) t-1|<ε) ∧
        (∀ j≤k, (∫⁻ t in Icc (T-h) T, (sampledSixth (orbit n T z t) j)^(1/3:ℝ))≤1) ∧
        checks (orbit n T z) T h k := by
  obtain ⟨M,all⟩ := orbit_windows_at_level hK
  refine ⟨M,?_⟩
  intro l ε hl hl₁ he T k
  filter_upwards [all hl hl₁ he T] with n hn
  obtain ⟨z,a,d,B,_,clock,obs⟩ := hn
  have dur := sub_pos.mpr clock.1
  have bound : ∀ t∈Icc (T-(T-a)) T, ‖orbit n T z t‖≤M := by
    rw [sub_sub_cancel]
    exact fun t ht => (obs t ht).1.le
  obtain ⟨h,hp,hlen,h₁,samp⟩ := full_short_interval_samples (orbit n T z) dur k bound
  have start : a≤T-h := by linarith only [hlen]
  exact ⟨z,h,d,B,hp,h₁,clockOn_restrict clock start (sub_lt_self _ hp),
    fun t ht => obs t ⟨start.trans ht.1,ht.2⟩,samp,checks_on_short_window h₁ samp⟩

theorem exists_uniform_weighted_stages_at_level {K : ℝ} (hK : 0<K) :
    ∃ M : ℝ, ∀ (T : ℝ) (k : ℕ), ∃ h ∈ Ioc (0:ℝ) 1, WitnessAt K T M k h := by
  obtain ⟨M,windows⟩ := exists_uniform_windows_at_level hK
  refine ⟨M,?_⟩
  intro T k
  let l := 1/((k:ℝ)+2)
  have hl : 0<l := by dsimp [l]; positivity
  have small : l<1 := (div_lt_one (by positivity : 0<(k:ℝ)+2)).mpr
    (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
  have cap : l≤1/((k:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨n,orbitwin,hn⟩ := ((windows hl small (show (0:ℝ)<1/4 by norm_num) T k).and
    (eventually_ge_atTop k)).exists
  obtain ⟨z,h,d,B,hp,h₁,clock,measure,_,weighted⟩ := orbitwin
  have shellbound := (measure T ⟨(sub_lt_self _ hp).le,le_rfl⟩).2
  refine ⟨h,⟨hp,h₁⟩,n,hn,l,hl,cap,z,d,B,clock,fun t ht => (measure t ht).1.le,?_,weighted⟩
  change 1/2≤shell (orbitField n T z) T
  linarith only [(abs_lt.mp shellbound).1]

#print axioms exists_uniform_windows_at_level
#print axioms exists_uniform_weighted_stages_at_level
end HBL.TypeIIDynamicSelection.GalerkinLevelWindows
