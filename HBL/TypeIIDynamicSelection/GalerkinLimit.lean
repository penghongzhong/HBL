import HBL.TypeIIDynamicSelection.GalerkinConsistency
import HBL.TypeIIDynamicSelection.QuadraticStrongSolution
import HBL.TypeIIDynamicSelection.QuadraticStrichartzLimit
import HBL.TypeIIDynamicSelection.QuadraticWeakTube

/-! Identification of the original Hartree equation from consistent time
increments of finite approximations. The limiting orbit is constructed. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.GalerkinLimit
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticWeakEnergyClosure
open QuadraticWeakCompactness QuadraticStrichartzLimit QuadraticWeakTube GalerkinConsistency

private theorem rhs_continuous {A : ℝ → RayL2} {S : Set ℝ} (weak : ∀ w : RayL2,
    ContinuousOn (fun t => ⟪w,A t⟫_ℂ) S) {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    ContinuousOn (fun t => testedRHS φ (A t)) S := by
  intro t ht
  apply tendsto_iff_seq_tendsto.mpr
  intro y hy
  exact testedRHS_of_weak_energy (fun w => (weak w t ht).tendsto.comp hy) φ hf hc hs

private theorem tested_increment {A : ℕ → ℝ → RayL2} {Q : ℝ → RayL2} {t₀ T M : ℝ}
    (cons : incrementConsistent A t₀ T) (ball : ∀ n t, ‖A n t‖≤M)
    (reg : ∀ a b : ℝ, t₀<a → a<b → b<T → ∀ᶠ n in atTop, ContinuousOn (A n) (Icc a b))
    (hw : ∀ t ∈ Ioo t₀ T, WeakTo (fun n => A n t) (Q t))
    {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    {u v : ℝ} (hu : t₀<u) (huv : u<v) (hv : v<T) :
    testedField φ (Q v)-testedField φ (Q u) = ∫t in u..v, testedRHS φ (Q t) := by
  let μ : Measure ℝ := volume.restrict (Ioc u v)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have vu : u∈Ioo t₀ T := ⟨hu,huv.trans hv⟩
  have vv : v∈Ioo t₀ T := ⟨hu.trans huv,hv⟩
  obtain ⟨B,Bbound⟩ := testedRHS_bounded_on_ball M φ hf hc hs
  have dm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun t => testedRHS φ (A n t)) μ := by
    filter_upwards [reg u v hu huv hv] with n hn
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    apply (rhs_continuous (S:=Icc u v) (fun w => continuousOn_const.inner hn) hf hc hs).mono Ioc_subset_Icc_self
  have di := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun _ : ℝ => B) dm
    (Eventually.of_forall (fun n => Eventually.of_forall (fun t => Bbound _ (ball n t)))) (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => testedRHS_of_weak_energy
      (hw t ⟨hu.trans ht.1,lt_of_le_of_lt ht.2 hv⟩) φ hf hc hs))
  have limi : Tendsto (fun n => ∫ t in u..v, testedRHS φ (A n t)) atTop (𝓝 (∫ t in u..v, testedRHS φ (Q t))) := by
    simpa only [intervalIntegral.integral_of_le huv.le,μ] using di
  have dl := (((testedField_of_weak_energy (hw v vv) φ hf.continuous hc).sub
    (testedField_of_weak_energy (hw u vu) φ hf.continuous hc)).sub limi).norm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  apply le_of_tendsto_of_tendsto dl tendsto_const_nhds
  filter_upwards [cons φ hf hc hs u v hu huv hv ε he] with n h
  simpa only [zero_add] using h u ⟨le_rfl,huv.le⟩ v ⟨huv.le,le_rfl⟩

/-- Integrated consistency on every interior compact time interval and joint
weak convergence imply the original differential weak equation. -/
theorem hartree_of_consistency {A : ℕ → ℝ → RayL2} {Q : ℝ → RayL2} {t₀ T M : ℝ}
    (cons : incrementConsistent A t₀ T) (ball : ∀ n t, ‖A n t‖≤M)
    (reg : ∀ a b : ℝ, t₀<a → a<b → b<T → ∀ᶠ n in atTop, ContinuousOn (A n) (Icc a b))
    (joint : ∀ t ∈ Ioo t₀ T, ∀ k : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto k atTop atTop →
      Tendsto y atTop (𝓝 t) → WeakTo (fun n => A (k n) (y n)) (Q t)) :
    satisfiesHartree Q t₀ T := by
  intro t ht φ hf hc hs
  change HasDerivAt (fun y => testedField φ (Q y)) (testedRHS φ (Q t)) t
  have weak (w : RayL2) : ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Ioo t₀ T) :=
    fun s hs' => (inner_continuousAt_of_joint hs' joint w).continuousWithinAt
  let G := fun t => testedRHS φ (Q t)
  have cg : ContinuousOn G (Ioo t₀ T) := rhs_continuous weak hf hc hs
  obtain ⟨u,hu,hut⟩ := exists_between ht.1
  have ii : IntervalIntegrable G volume u t :=
    (cg.mono (show Icc u t ⊆ Ioo t₀ T from fun y h => ⟨hu.trans_le h.1,h.2.trans_lt ht.2⟩)).intervalIntegrable_of_Icc hut.le
  have dx := intervalIntegral.integral_hasDerivAt_right ii (cg.stronglyMeasurableAtFilter isOpen_Ioo _ ht)
    (cg.continuousAt (isOpen_Ioo.mem_nhds ht))
  apply (dx.const_add (testedField φ (Q u))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hut ht.2] with v hv
  have h := tested_increment cons ball reg
    (fun t ht => joint t ht id (fun _ => t) tendsto_id tendsto_const_nhds) hf hc hs hu hv.1 hv.2
  dsimp only [G]; linear_combination h

#print axioms hartree_of_consistency
end HBL.TypeIIDynamicSelection.GalerkinLimit
