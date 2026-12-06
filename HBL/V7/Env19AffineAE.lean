import HBL.V7.Env19AffineTests

/-! Convert the exact moment representation to an actual a.e. affine
classification using Mathlib's separation theorem for smooth tests. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.Env19Affine
open HBL.V7.Env19MomentBasis

def affineA (u : ℝ → ℝ) : ℝ :=
  pair u q + (∫ r in Ioi (0 : ℝ), r * q r) * pair u dq

def affineB (u : ℝ → ℝ) : ℝ := -pair u dq

theorem affine_classification_ae
    (u : ℝ → ℝ) (hu : LocallyIntegrableOn u (Ioi (0 : ℝ)) volume)
    (hweak : WeakSecondZero u) :
    ∀ᵐ r ∂volume, r ∈ Ioi (0 : ℝ) →
      u r = affineA u + affineB u * r := by
  let A := affineA u
  let B := affineB u
  let l : ℝ → ℝ := fun r => A + B * r
  have hl : Continuous l := continuous_const.add (continuous_const.mul continuous_id)
  have hll : LocallyIntegrableOn l (Ioi (0 : ℝ)) volume :=
    hl.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hloc : LocallyIntegrableOn (fun r => u r - l r) (Ioi (0 : ℝ)) volume :=
    hu.sub hll
  have hzero : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ioi (0 : ℝ) →
      (∫ r, f r • (u r - l r)) = 0 := by
    intro f hf hc hs
    obtain ⟨a, b, ha, _, _, hlo, hhi⟩ := compact_test_bounds f hc hs
    have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hc
    have hri : Integrable (fun r => r * f r) volume :=
      compact_test_pair_integrable id f
        (continuous_id.continuousOn.locallyIntegrableOn measurableSet_Ioi)
        hf.continuous a b ha hlo hhi
    have hui : Integrable (fun r => u r * f r) volume :=
      compact_test_pair_integrable u f hu hf.continuous a b ha hlo hhi
    have hli : Integrable (fun r => l r * f r) volume :=
      compact_test_pair_integrable l f hll hf.continuous a b ha hlo hhi
    have hrep := affine_test_representation u hu hweak f hf hc hs
    have hlpair : pair l f = A * (∫ r in Ioi (0 : ℝ), f r) +
        B * (∫ r in Ioi (0 : ℝ), r * f r) := by
      unfold pair
      have he : (fun r => l r * f r) = fun r => A * f r + B * (r * f r) := by
        funext r
        unfold l
        ring
      rw [he, integral_add (hfi.integrableOn.const_mul A) (hri.integrableOn.const_mul B),
        integral_const_mul, integral_const_mul]
    have hp : pair u f = pair l f := by
      rw [hlpair, hrep]
      dsimp [A, B, affineA, affineB]
      ring
    have he : (fun r => f r • (u r - l r)) = fun r => u r * f r - l r * f r := by
      funext r
      rw [smul_eq_mul]
      ring
    rw [he, integral_sub hui hli, ← pair_eq_full u f a ha hlo,
      ← pair_eq_full l f a ha hlo, hp, sub_self]
  have hz := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero
  filter_upwards [hz] with r hr
  intro hr'
  exact sub_eq_zero.mp (hr hr')

theorem exists_affine_ae
    (u : ℝ → ℝ) (hu : LocallyIntegrableOn u (Ioi (0 : ℝ)) volume)
    (hweak : WeakSecondZero u) :
    ∃ A B : ℝ, ∀ᵐ r ∂volume, r ∈ Ioi (0 : ℝ) → u r = A + B * r :=
  ⟨affineA u, affineB u, affine_classification_ae u hu hweak⟩

#print axioms affine_classification_ae
#print axioms exists_affine_ae
end HBL.V7.Env19Affine
