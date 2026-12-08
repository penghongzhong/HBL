import HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Test the full spatial Hartree operator against a compactly supported
positive-ray test. The local Laplacian and the nonlocal term use the same
trajectory throughout. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticWeakEnergyClosure
open HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticWeakLimit

private theorem testedRHS_by_domination {q : ℕ → RayL2} {z : RayL2}
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w,q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) (m : ℝ)
    (hbound : ∀ (v : RayL2) (M r : ℝ), ‖v‖ ≤ M → 0 < r →
      ‖complexRadialHartreeNonlinearity (rayField v) r‖ ≤
        (|2*Real.pi*hartreeKappa| * M^4 * m / r) * (M / Real.sqrt r)^3)
    (hN : ∀ r : ℝ, 0 < r → Tendsto
      (fun n => complexRadialHartreeNonlinearity (rayField (q n)) r) atTop
      (𝓝 (complexRadialHartreeNonlinearity (rayField z) r)))
    (hmeas : ∀ v : RayL2, Measurable (complexRadialHartreeNonlinearity (rayField v))) :
    Tendsto (fun n => testedRHS φ (q n)) atTop (𝓝 (testedRHS φ z)) := by
  obtain ⟨M,hen⟩ := energy_bounded_of_weak hw
  let N := fun (v : RayL2) r => complexRadialHartreeNonlinearity (rayField v) r
  let dφ := deriv (deriv φ)
  have hd : Continuous dφ := (contDiff_infty_iff_deriv.mp hφ).2.continuous_deriv (by simp)
  let coeff := fun r : ℝ => (|2*Real.pi*hartreeKappa| * M^4 * m / r) * (M / Real.sqrt r)^3
  let B := fun r : ℝ => Real.sqrt r * M * ‖dφ r‖ + ‖r‖ * coeff r * ‖φ r‖
  let A := fun (v : RayL2) (r : ℝ) => energyPrimitive v r * (dφ r : ℂ) +
    (r : ℂ) * N v r * (φ r : ℂ)
  have hzero (r : ℝ) (hr : r ∉ tsupport φ) : φ r = 0 ∧ dφ r = 0 := by
    refine ⟨by_contra fun hn => hr (subset_tsupport _ hn), ?_⟩
    apply by_contra
    intro hn
    exact hr (tsupport_deriv_subset (support_deriv_subset hn))
  have hdom : Integrable ((tsupport φ).indicator B) := by
    rw [integrable_indicator_iff hc.measurableSet]
    apply ContinuousOn.integrableOn_compact hc
    have hnz : ∀ r ∈ tsupport φ, r ≠ 0 := fun r hr => (hs hr).ne'
    have hsqr : ∀ r ∈ tsupport φ, Real.sqrt r ≠ 0 := fun r hr =>
      (Real.sqrt_pos.mpr (hs hr)).ne'
    have hcoef : ContinuousOn coeff (tsupport φ) :=
      (continuousOn_const.div continuousOn_id hnz).mul
        ((continuousOn_const.div Real.continuous_sqrt.continuousOn hsqr).pow 3)
    exact ((Real.continuous_sqrt.mul continuous_const).mul hd.norm).continuousOn.add
      ((continuous_id.norm.continuousOn.mul hcoef).mul hφ.continuous.norm.continuousOn)
  have hconv : Tendsto (fun n => ∫ r, A (q n) r) atTop (𝓝 (∫ r, A z r)) := by
    apply tendsto_integral_of_dominated_convergence ((tsupport φ).indicator B)
    · intro n
      have hlinear := ((continuous_primitive (q n)).mul (Complex.continuous_ofReal.comp hd)).measurable
      have hnonlinear := (Complex.continuous_ofReal.measurable.mul (hmeas (q n))).mul
        (Complex.continuous_ofReal.comp hφ.continuous).measurable
      exact (hlinear.add hnonlinear).aestronglyMeasurable
    · exact hdom
    · intro n
      apply Eventually.of_forall
      intro r
      by_cases hr : r ∈ tsupport φ
      · rw [indicator_of_mem hr]
        apply (norm_add_le _ _).trans
        dsimp only [B]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right ((primitive_estimate (q n) r).trans
              (mul_le_mul_of_nonneg_left (hen n) (Real.sqrt_nonneg _))) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hbound (q n) M r (hen n) (hs hr)) (norm_nonneg r)) (norm_nonneg _)
      · obtain ⟨h0,h2⟩ := hzero r hr
        simp [A,h0,h2,indicator_of_notMem hr]
    · apply Eventually.of_forall
      intro r
      by_cases hr : r ∈ tsupport φ
      · exact ((primitive_at_of_weak hw r).mul_const _).add
          (((hN r (hs hr)).const_mul _).mul_const _)
      · obtain ⟨h0,h2⟩ := hzero r hr
        simp [A,h0,h2]
  exact hconv.const_mul Complex.I

open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity

/-- The complete tested Hartree right-hand side is sequentially continuous for
weak convergence in radial energy. The test vanishes near zero and at infinity.
The density defining its potential is taken on the entire positive ray. -/
theorem testedRHS_of_weak_energy {q : ℕ → RayL2} {z : RayL2}
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w,q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) :
    Tendsto (fun n => testedRHS φ (q n)) atTop (𝓝 (testedRHS φ z)) :=
  testedRHS_by_domination hw φ hφ hc hs rowMass
    (fun _ _ _ hM hr => nonlinearity_bound hM hr)
    (fun _ hr => nonlinearity_at_of_weak hw hr) measurable_nonlinearity

/-- A joint weak-energy limit of finite-endpoint solutions is a solution of
the same physical weak law. The sole convergence input is scalar weak
convergence of energy derivatives along moving times. -/
theorem satisfiesHartree_of_joint_weak_energy {Qn : ℕ → ℝ → RayL2} {Q : ℝ → RayL2}
    {t₀ T : ℝ} {Tn : ℕ → ℝ} (hT : Tendsto Tn atTop (𝓝 T))
    (hsol : ∀ n, satisfiesHartree (Qn n) t₀ (Tn n))
    (hweak : ∀ t ∈ Ioo t₀ T, ∀ k : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto k atTop atTop →
      Tendsto y atTop (𝓝 t) → ∀ w : RayL2,
      Tendsto (fun n => ⟪w,Qn (k n) (y n)⟫_ℂ) atTop (𝓝 ⟪w,Q t⟫_ℂ)) :
    satisfiesHartree Q t₀ T := by
  apply satisfiesHartree_of_joint_test_limits hT hsol
  · intro t ht φ hφ hc _
    exact testedField_of_weak_energy
      (hweak t ht id (fun _ => t) tendsto_id tendsto_const_nhds) φ hφ.continuous hc
  · intro t ht φ hφ hc hs k y hk hy
    exact testedRHS_of_weak_energy (hweak t ht k y hk hy) φ hφ hc hs

#print axioms testedRHS_of_weak_energy
#print axioms satisfiesHartree_of_joint_weak_energy
end HBL.TypeIIDynamicSelection.QuadraticWeakEnergyClosure
