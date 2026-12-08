import HBL.SelectedClockPhysicalChirp

noncomputable section
open MeasureTheory Filter SchwartzMap FourierTransform
namespace HBL.DynamicAudit.PhysicalFourierRadial
open HBL.DynamicAudit.PhysicalChirpScale

/-- Orthogonal pullback of the physical Euclidean L² class. -/
def orthogonalPullback (A : X ≃ₗᵢ[ℝ] X) : PhysicalL2 →ₗᵢ[ℂ] PhysicalL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving

private theorem pullback_schwartz (A : X ≃ₗᵢ[ℝ] X) (f : 𝓢(X, ℂ)) :
    orthogonalPullback A (f.toLp 2) =
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv) f).toLp 2 := by
  let g := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv) f
  have hf : (f.toLp 2 volume : X → ℂ) =ᵐ[volume] (f : X → ℂ) := f.coeFn_toLp 2 volume
  have ha : ∀ᵐ x ∂(volume : Measure X), (f.toLp 2 volume) (A x) = f (A x) :=
    A.measurePreserving.quasiMeasurePreserving.ae hf
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (f.toLp 2 volume) A.measurePreserving,
    ha, g.coeFn_toLp 2 volume] with x hx hfx hg
  exact hx.trans (hfx.trans hg.symm)

/-- Euclidean L² Fourier transformation commutes with every orthogonal pullback. -/
theorem fourier_orthogonal_pullback (A : X ≃ₗᵢ[ℝ] X) (u : PhysicalL2) :
    (Lp.fourierTransformₗᵢ X ℂ) (orthogonalPullback A u) =
      orthogonalPullback A ((Lp.fourierTransformₗᵢ X ℂ) u) := by
  have hDense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure X)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hDense.induction_on u
    (isClosed_eq ((Lp.fourierTransformₗᵢ X ℂ).continuous.comp (orthogonalPullback A).continuous)
      ((orthogonalPullback A).continuous.comp (Lp.fourierTransformₗᵢ X ℂ).continuous)) ?_
  intro f
  change 𝓕 (orthogonalPullback A (f.toLp 2)) = orthogonalPullback A (𝓕 (f.toLp 2))
  rw [pullback_schwartz, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, pullback_schwartz]
  have he : 𝓕 ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv) f) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv) (𝓕 f) := by
    ext1 x
    exact Real.fourier_comp_linearIsometry A (f : X → ℂ) x
  exact congrArg (fun g : 𝓢(X, ℂ) => g.toLp 2 (volume : Measure X)) he

/-- A radial spectrum gives a rotation-invariant physical L² class. -/
theorem physical_radial_of_spectrum (u : PhysicalL2) (f : ℝ → ℂ)
    (h : ((Lp.fourierTransformₗᵢ X ℂ) u : X → ℂ) =ᵐ[volume] fun ξ => f ‖ξ‖)
    (A : X ≃ₗᵢ[ℝ] X) : orthogonalPullback A u = u := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  rw [fourier_orthogonal_pullback]
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ A.measurePreserving).trans ?_
  filter_upwards [A.measurePreserving.quasiMeasurePreserving.ae h,h] with x hA hx
  change ((Lp.fourierTransformₗᵢ X ℂ) u) (A x) = _
  calc
    _ = f ‖A x‖ := hA
    _ = f ‖x‖ := by rw [A.norm_map]
    _ = _ := hx.symm

theorem inverseRadialFourier_orthogonal (F : Lp ℂ 2 radialSpectralMeasure)
    (A : X ≃ₗᵢ[ℝ] X) :
    ((inverseRadialFourier F : X → ℂ) ∘ A) =ᵐ[volume] (inverseRadialFourier F : X → ℂ) := by
  have he : (Lp.fourierTransformₗᵢ X ℂ) (inverseRadialFourier F) =
      Lp.compMeasurePreserving (fun ξ : X => ‖ξ‖) norm_measurePreserving F :=
    (Lp.fourierTransformₗᵢ X ℂ).apply_symm_apply _
  have hs : ((Lp.fourierTransformₗᵢ X ℂ) (inverseRadialFourier F) : X → ℂ)
      =ᵐ[volume] fun ξ => F ‖ξ‖ := by
    rw [he]
    exact Lp.coeFn_compMeasurePreserving F norm_measurePreserving
  have hr := physical_radial_of_spectrum (inverseRadialFourier F) F hs A
  have ha : (orthogonalPullback A (inverseRadialFourier F) : X → ℂ)
      =ᵐ[volume] (inverseRadialFourier F : X → ℂ) ∘ A :=
    Lp.coeFn_compMeasurePreserving _ A.measurePreserving
  rw [hr] at ha
  exact ha.symm

#print axioms fourier_orthogonal_pullback
#print axioms physical_radial_of_spectrum
#print axioms inverseRadialFourier_orthogonal
end HBL.DynamicAudit.PhysicalFourierRadial
