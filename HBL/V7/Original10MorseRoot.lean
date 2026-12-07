import HBL.PhysicalPhaseHessian
import HBL.WeightedVolterraAPlusMorse
import HBL.PhaseBubbleKernel

/-! Original v7 item 10, in the completed radial energy realization.
This file targets the entire tangent nonnegativity and index bound.
The separate physical angular identification of the real nonlocal form
must also be checked before the original manuscript item is certified. -/

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace HBL.V7.Original10
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

abbrev E := PhysicalRadialEnergyCompletion

def Wenergy : E := physicalEnergyEquiv.symm fullBubbleRadialEnergyL2

def radialRealForm (u : E) : ℝ := completedRadialTwoChannelForm u 0

private theorem Wcoordinate :
    physicalEnergyEmbedding Wenergy = fullBubbleRadialEnergyL2 :=
  physicalEnergySurjectivity_certified.2.2.2.2.1 _

private theorem radialRealForm_eq (u : E) :
    radialRealForm u = (4 * Real.pi) *
      inner ℝ (weightedVolterraAPlus (physicalEnergyEmbedding u))
        (physicalEnergyEmbedding u) := by
  simp [radialRealForm, completedRadialTwoChannelForm]

/-- Actual gradient pairing under the isometry, including the angular factor. -/
private theorem gradient_pair (u v : E) :
    (∫ x : PhysicalRadialSpace3,
      inner ℝ (physicalGradientRealization u x) (physicalGradientRealization v x)) =
      (4 * Real.pi) * inner ℝ (physicalEnergyEmbedding u) (physicalEnergyEmbedding v) := by
  rw [← L2.inner_def]
  have hn (z : E) :
      ‖physicalGradientRealization z‖ ^ 2 =
        (4 * Real.pi) * ‖physicalEnergyEmbedding z‖ ^ 2 := by
    rw [physicalVectorGradient_certified.2.2.1,
      physicalEnergyCompletion_certified.2.2.2.1]
  have hs := hn (u + v)
  simp only [map_add, norm_add_sq_real] at hs
  nlinarith only [hn u, hn v, hs]

/-- The original tangent hyperplane and every negative subspace, without
a finiteness assumption on the negative subspace or a spectral premise.
The quadratic form here is the completed original half-line radial form. -/
theorem item10_reduced_energy_root :
    (∀ u : E,
      (∫ x : PhysicalRadialSpace3,
        inner ℝ (physicalGradientRealization Wenergy x)
          (physicalGradientRealization u x)) = 0 →
      0 ≤ radialRealForm u) ∧
    (∀ S : Submodule ℝ E,
      (∀ u : S, u ≠ 0 → radialRealForm (u : E) < 0) →
      FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ 1) := by
  have hn (u : E) (hu : inner ℝ fullBubbleRadialEnergyL2
      (physicalEnergyEmbedding u) = 0) : 0 ≤ radialRealForm u := by
    rw [radialRealForm_eq]
    exact mul_nonneg (by positivity)
      (weightedVolterraAPlus_nonneg_of_orthogonal_negative _
        ((phaseBubble_orthogonal_iff _).mp hu))
  constructor
  · intro u hu
    rw [gradient_pair, Wcoordinate] at hu
    exact hn u ((mul_eq_zero.mp hu).resolve_left (by positivity))
  · intro S hneg
    let L : S →ₗ[ℝ] ℝ :=
      ((innerₛₗ ℝ fullBubbleRadialEnergyL2).comp
        physicalEnergyEmbedding.toLinearMap).comp S.subtype
    have hL : Function.Injective L := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro u hu
      by_contra hzero
      have horth : inner ℝ fullBubbleRadialEnergyL2
          (physicalEnergyEmbedding (u : E)) = 0 := by
        change L u = 0
        exact hu
      exact (not_lt_of_ge (hn (u : E) horth)) (hneg u hzero)
    refine ⟨FiniteDimensional.of_injective L hL, ?_⟩
    have hdim := LinearMap.finrank_le_finrank_of_injective (f := L) hL
    simpa only [Module.finrank_self] using hdim

#print axioms item10_reduced_energy_root
end HBL.V7.Original10
