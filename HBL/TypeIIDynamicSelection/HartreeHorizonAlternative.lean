import HBL.TypeIIDynamicSelection.HartreeCommonWindow
import HBL.TypeIIDynamicSelection.GalerkinStrongWindows

/-! Positive common lifespans imply blowup for the original radial equation.
If no such weak solution exists, the optimized positive finite lifespans
must converge to zero, including the supremum over all admissible data. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.HartreeHorizonAlternative
open GalerkinMassBlowup HartreeMeasuredBlowup HartreeCommonWindow
open GalerkinCommonHorizon GalerkinStrongWindows MeshWindowChecks

theorem weak_blowup_of_positive_common_horizon {T M : ℝ} (hp : 0<commonHorizon T M) :
    ∃ a : ℝ, a<T ∧ weakMassConcentrationSolution a T 1 (1/64) 64 := by
  obtain ⟨h,hh,_,all⟩ := witnesses_of_positive_horizon hp
  choose n high l pos cap z d B clock energy _shell using all
  have ha : T-h<T := sub_lt_self _ hh
  exact ⟨T-h,ha,weak_of_windows z ha high pos cap clock energy⟩

theorem strong_blowup_of_positive_common_horizon {T M : ℝ} {budget : ℕ→ℝ≥0∞}
    (finite : ∀ p, budget p<⊤) (hp : 0<commonStrongHorizon T M budget) :
    ∃ a : ℝ, a<T ∧ measuredBlowupAt 1 a T := by
  obtain ⟨h,hh,_,all⟩ := positive_strong_horizon_iff.mp hp
  choose n high l pos cap z d B clock energy _shell checks using all
  have ha : T-h<T := sub_lt_self _ hh
  exact ⟨T-h,ha,strong_of_windows z ha high pos cap clock energy (sampledBound_of_checks finite checks)⟩

/-- In the absence of a singular limit the maximal finite-dimensional
lifespans go to zero, even after optimizing the terminal coefficients. -/
theorem finite_horizons_or_weak_blowup :
    ∃ M : ℝ, ∀ T : ℝ, (∀ k : ℕ, 0<horizon T M k) ∧
      ((∃ a : ℝ, a<T ∧ weakMassConcentrationSolution a T 1 (1/64) 64) ∨
       Tendsto (horizon T M) atTop (𝓝 0)) := by
  obtain ⟨M,atEach⟩ := exists_uniform_positive_finite_horizons
  refine ⟨M,fun T => ⟨atEach T,?_⟩⟩
  by_cases hp : 0<commonHorizon T M
  · exact Or.inl (weak_blowup_of_positive_common_horizon hp)
  · have eq := le_antisymm (le_of_not_gt hp) (commonHorizon_bounds T M).1
    exact Or.inr (eq ▸ horizon_tendsto T M)

#print axioms weak_blowup_of_positive_common_horizon
#print axioms strong_blowup_of_positive_common_horizon
#print axioms finite_horizons_or_weak_blowup
end HBL.TypeIIDynamicSelection.HartreeHorizonAlternative
