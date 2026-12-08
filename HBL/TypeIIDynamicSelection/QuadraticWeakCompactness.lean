import HBL.TypeIIDynamicSelection.QuadraticWeakEnergyClosure
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Calculus.MeanValue

/-! A single subsequence for countably many energy snapshots, and time
equicontinuity of each tested physical field on an energy-bounded interval. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticWeakCompactness
open HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.QuadraticWeakEnergyClosure

/-- For countably many snapshots with separate uniform energy bounds one subsequence
works for all snapshots and all Hilbert tests. -/
theorem countable_energy_subsequence {q : ℕ → ℕ → RayL2} {M : ℕ → ℝ}
    (hb : ∀ n j, ‖q n j‖ ≤ M j) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ z : ℕ → RayL2, ∀ j, ‖z j‖ ≤ M j ∧
      ∀ w : RayL2, Tendsto (fun n => ⟪w,q (k n) j⟫_ℂ) atTop (𝓝 ⟪w,z j⟫_ℂ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let D := StrongDual ℂ RayL2
  let K := fun j : ℕ => WeakDual.toStrongDual ⁻¹' Metric.closedBall (0:D) (M j)
  have hK (j : ℕ) : IsCompact (K j) := WeakDual.isCompact_closedBall _ _
  let (j : ℕ) : CompactSpace (K j) := isCompact_iff_compactSpace.mp (hK j)
  let (j : ℕ) : TopologicalSpace.MetrizableSpace (K j) := WeakDual.metrizable_of_isCompact ℂ RayL2 _ (hK j)
  let R := InnerProductSpace.toDual ℂ RayL2
  let f (n j : ℕ) : K j := ⟨(R (q n j)).toWeakDual, by
    change dist (R (q n j)) 0 ≤ M j
    simpa only [dist_zero_right, LinearIsometryEquiv.norm_map] using hb n j⟩
  obtain ⟨g,k,hk,h⟩ := CompactSpace.tendsto_subseq (X := ∀ j, K j) f
  let z (j : ℕ) := R.symm (g j).val.toStrongDual
  refine ⟨k,hk,z,fun j => ⟨?_,fun w => ?_⟩⟩
  · change ‖R.symm (g j).val.toStrongDual‖ ≤ M j
    rw [LinearIsometryEquiv.norm_map]
    have hmem : dist (g j).val.toStrongDual 0 ≤ M j := (g j).property
    simpa only [dist_zero_right] using hmem
  · have hj := (continuous_apply j).continuousAt.tendsto.comp h
    have he := (WeakDual.eval_continuous (𝕜 := ℂ) w).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hj)
    change Tendsto (fun n => ⟪q (k n) j,w⟫_ℂ) atTop (𝓝 ((g j).val w)) at he
    have hz : (g j).val w = ⟪z j,w⟫_ℂ := (InnerProductSpace.toDual_symm_apply).symm
    rw [hz] at he
    simpa only [Function.comp_def,inner_conj_symm] using Complex.continuous_conj.continuousAt.tendsto.comp he

/-- Each fixed tested physical right-hand side is bounded on a whole energy ball. -/
theorem testedRHS_bounded_on_ball (M : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    ∃ B : ℝ, ∀ q : RayL2, ‖q‖ ≤ M → ‖testedRHS φ q‖ ≤ B := by
  by_contra! h
  choose q hq hlarge using fun n : ℕ => h (n : ℝ)
  obtain ⟨k,hk,z,hz⟩ := countable_energy_subsequence (q := fun n _ => q n)
    (M := fun _ => M) (fun n _ => hq n)
  have hlim := (testedRHS_of_weak_energy (hz 0).2 φ hφ hc hs).norm
  obtain ⟨B,hB⟩ := hlim.bddAbove_range
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have hn' : (n : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk.id_le n
  exact (not_lt_of_ge (hB (mem_range_self n))) (hn.trans_le hn' |>.trans (hlarge (k n)))

/-- All exact finite-horizon trajectories in a common energy ball have the same
Lipschitz bound after spatial testing; the constant does not depend on the horizon. -/
theorem tested_time_lipschitz (M : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    ∃ B : ℝ, ∀ (Q : ℝ → RayL2) (a b : ℝ), satisfiesHartree Q a b →
      (∀ t ∈ Ioo a b, ‖Q t‖ ≤ M) → ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
        ‖testedField φ (Q y) - testedField φ (Q x)‖ ≤ B * ‖y-x‖ := by
  obtain ⟨B,hB⟩ := testedRHS_bounded_on_ball M φ hφ hc hs
  refine ⟨B,fun Q a b hQ hM x hx y hy => ?_⟩
  apply (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => testedRHS φ (Q t)) _ _ hx hy
  · exact fun t ht => (hQ t ht φ hφ hc hs).hasDerivWithinAt
  · exact fun t ht => hB _ (hM t ht)

#print axioms countable_energy_subsequence
#print axioms testedRHS_bounded_on_ball
#print axioms tested_time_lipschitz
end HBL.TypeIIDynamicSelection.QuadraticWeakCompactness
