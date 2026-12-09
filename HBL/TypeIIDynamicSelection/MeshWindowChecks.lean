import HBL.TypeIIDynamicSelection.GalerkinRadialDifferences

/-! Finite spatial meshes and compact time subintervals can be enumerated by
one stage index. Each budget is allowed to depend on the time interval only. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.MeshWindowChecks
open TerminalMassRigidity GalerkinRadialDifferences

def sampleChecks (A : ℝ→RayL2) (T h : ℝ) (k : ℕ) (budget : ℕ→ℝ≥0∞) : Prop :=
  ∀ p j : ℕ, p≤k → j≤k →
    (∫⁻ t in Icc (T-h) (T-mesh p), (sampledSixth (A t) j)^(1/3:ℝ))≤budget p

theorem checks_of_short_window (A : ℝ→RayL2) {T h : ℝ} {k : ℕ}
    (short : h<mesh k) (budget : ℕ→ℝ≥0∞) : sampleChecks A T h k budget := by
  intro p j hp _
  have bound : mesh k≤mesh p := by
    unfold mesh
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hp 1
  rw [Icc_eq_empty (by linarith : ¬ T-h ≤ T-mesh p)]
  simp

theorem sampledBound_of_checks {A : ℕ→ℝ→RayL2} {T h : ℝ} {budget : ℕ→ℝ≥0∞}
    (finite : ∀ p, budget p<⊤) (rows : ∀ k, sampleChecks (A k) T h k budget) :
    sampledBound A (T-h) T := by
  intro a b ha _ hb
  have conv : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨p,hp⟩ := (conv.eventually (Iio_mem_nhds (sub_pos.mpr hb))).exists
  refine ⟨budget p,finite p,?_⟩
  intro j
  filter_upwards [eventually_ge_atTop (max p j)] with k hk
  apply le_trans _ (rows k p j ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk))
  apply setLIntegral_mono_set
  exact Icc_subset_Icc ha.le (by linarith only [show mesh p<T-b from hp])

#print axioms checks_of_short_window
#print axioms sampledBound_of_checks
end HBL.TypeIIDynamicSelection.MeshWindowChecks
