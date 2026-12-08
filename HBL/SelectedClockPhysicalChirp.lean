import HBL.SelectedClockActualChirpScale
import Mathlib.Analysis.Fourier.LpSpace

noncomputable section
open MeasureTheory Set Filter
namespace HBL.DynamicAudit.PhysicalChirpScale
open HBL.DynamicAudit.ChirpMoment HBL.DynamicAudit.DilationMoment HBL.DynamicAudit.RowDifference
open HBL.DynamicAudit.ActualChirpScale HBL.DynamicAudit.ExactSelectedChirp

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev PhysicalL2 := Lp ℂ 2 (volume : Measure X)

/-- The pushforward of the three-dimensional Lebesgue spectral measure by radius. -/
def radialSpectralMeasure : Measure ℝ := Measure.map (fun ξ : X => ‖ξ‖) volume

theorem norm_measurePreserving :
    MeasurePreserving (fun ξ : X => ‖ξ‖) volume radialSpectralMeasure :=
  ⟨continuous_norm.measurable,rfl⟩

/-- The genuine Euclidean inverse Fourier transform of a radial spectrum. -/
def inverseRadialFourier : Lp ℂ 2 radialSpectralMeasure →ₗᵢ[ℂ] PhysicalL2 :=
  (Lp.fourierTransformₗᵢ X ℂ).symm.toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ ℂ (fun ξ : X => ‖ξ‖) norm_measurePreserving)

theorem inverseRadialFourier_spectrum (f : ℝ → ℂ) (hf : MemLp f 2 radialSpectralMeasure) :
    ((Lp.fourierTransformₗᵢ X ℂ) (inverseRadialFourier (hf.toLp f)) : X → ℂ)
      =ᵐ[volume] fun ξ => f ‖ξ‖ := by
  have he : (Lp.fourierTransformₗᵢ X ℂ) (inverseRadialFourier (hf.toLp f)) =
      Lp.compMeasurePreserving (fun ξ : X => ‖ξ‖) norm_measurePreserving (hf.toLp f) :=
    (Lp.fourierTransformₗᵢ X ℂ).apply_symm_apply _
  rw [he]
  exact (Lp.coeFn_compMeasurePreserving _ norm_measurePreserving).trans
    (norm_measurePreserving.quasiMeasurePreserving.ae hf.coeFn_toLp)

theorem physical_row_difference_sq (f g : ℝ → ℂ)
    (hf : MemLp f 2 radialSpectralMeasure) (hg : MemLp g 2 radialSpectralMeasure) :
    ‖inverseRadialFourier (hf.toLp f) - inverseRadialFourier (hg.toLp g)‖^2 =
      ∫ r, ‖f r-g r‖^2 ∂radialSpectralMeasure := by
  rw [← map_sub,inverseRadialFourier.norm_map]
  let z := hf.toLp f - hg.toLp g
  calc
    ‖z‖^2 = inner ℝ z z := (real_inner_self_eq_norm_sq _).symm
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp]
        with t ht hf' hg'
      change inner ℝ (z t) (z t) = _
      rw [real_inner_self_eq_norm_sq]
      change ‖(hf.toLp f - hg.toLp g) t‖^2 = _
      rw [ht]
      change ‖hf.toLp f t-hg.toLp g t‖^2 = _
      rw [hf',hg']

private theorem row_memLp (c : ℂ) (p d : ℝ) (f : ℝ → ℂ) (hc : Continuous f)
    (hm : MemLp (dilate f d) 2 radialSpectralMeasure) :
    MemLp (row c p d f) 2 radialSpectralMeasure := by
  have hd : Continuous (dilate f d) := hc.comp (continuous_const.mul continuous_id)
  have hp : Continuous (fun r : ℝ => Complex.exp (Complex.I * ((p*r^2 : ℝ) : ℂ))) := by
    fun_prop
  have hrow : Continuous (row c p d f) := (continuous_const.mul hp).mul hd
  apply (hm.norm.const_mul ‖c‖).mono' hrow.aestronglyMeasurable
  filter_upwards with r
  simp only [row,phase,norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one]
  exact le_rfl

/-- The physical inverse transforms of the two selected-clock rows satisfy
the mixed estimate, with the physical norm and the three-dimensional radial
spectral measure fixed by Plancherel. All row memberships follow from the
same source moments that are used in the spectral estimate. -/
theorem physical_selected_chirp_mixed_row_sq (c₀ c₁ : ℂ) (ell₀ ell₁ : ℝ → ℝ)
    (s t a b δ C M ε : ℝ)
    (h₀ : ∀ u, 0 < ell₀ u) (h₁ : ∀ u, 0 < ell₁ u) (hst : s ≤ t)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (he₀ : ell₀ s ≤ ε) (he₁ : ell₁ s ≤ ε)
    (he : |ell₁ s-ell₀ s| ≤ ε*δ)
    (f₀ f₁ : ℝ → ℂ) (hf₀ : Differentiable ℝ f₀) (hf₁ : Continuous f₁)
    (hab : a ≤ b)
    (G : ℝ → ℝ) (hG : MemLp G 2 radialSpectralMeasure)
    (hbound : ∀ r d, d ∈ Icc a b →
      |Real.exp (-d)*r| * ‖deriv f₀ (Real.exp (-d)*r)‖ ≤ G r)
    (hbase : MemLp (dilate f₀ a) 2 radialSpectralMeasure)
    (hmoment : MemLp (fun r => |r| * ‖dilate f₀ a r‖) 2 radialSpectralMeasure)
    (hinput : MemLp (fun r => dilate f₁ b r - dilate f₀ b r) 2 radialSpectralMeasure)
    (hc₀ : ‖c₀‖ ≤ C) (hc₁ : ‖c₁‖ ≤ C)
    (hcd : ‖c₁-c₀‖ ≤ C*δ) (hd : b-a ≤ δ)
    (hGI : (∫ r, (G r)^2 ∂radialSpectralMeasure) ≤ M^2)
    (hBI : (∫ r, ‖dilate f₀ a r‖^2 ∂radialSpectralMeasure) ≤ M^2)
    (hMI : (∫ r, (|r| * ‖dilate f₀ a r‖)^2 ∂radialSpectralMeasure) ≤ M^2)
    (hII : (∫ r, ‖dilate f₁ b r-dilate f₀ b r‖^2 ∂radialSpectralMeasure) ≤ δ^2*M^2) :
    ∃ u₀ u₁ : PhysicalL2,
      (((Lp.fourierTransformₗᵢ X ℂ) u₀ : X → ℂ) =ᵐ[volume]
        fun ξ => row c₀ (selectedTerminalChirp ell₀ s t) a f₀ ‖ξ‖) ∧
      (((Lp.fourierTransformₗᵢ X ℂ) u₁ : X → ℂ) =ᵐ[volume]
        fun ξ => row c₁ (selectedTerminalChirp ell₁ s t) b f₁ ‖ξ‖) ∧
      ‖u₁-u₀‖^2 ≤ 14*C^2*δ^2*M^2 + 24*C^2*ε^2*δ*M^2 := by
  let p₀ := selectedTerminalChirp ell₀ s t
  let p₁ := selectedTerminalChirp ell₁ s t
  have hc (d : ℝ) : Continuous (dilate f₀ d) :=
    hf₀.continuous.comp (continuous_const.mul continuous_id)
  have hD : MemLp (fun r => dilate f₀ b r-dilate f₀ a r) 2 radialSpectralMeasure := by
    apply (hG.const_mul (b-a)).mono' ((hc b).sub (hc a)).aestronglyMeasurable
    exact Eventually.of_forall (fun r => dilate_difference_pointwise f₀ hf₀ a b r (G r) hab (hbound r))
  have hnew : MemLp (dilate f₁ b) 2 radialSpectralMeasure := by
    have he : dilate f₁ b = (fun r => dilate f₁ b r-dilate f₀ b r) +
        ((fun r => dilate f₀ b r-dilate f₀ a r) + dilate f₀ a) := by
      funext r
      simp only [Pi.add_apply,sub_add_cancel]
    rw [he]
    exact hinput.add (hD.add hbase)
  have hL := row_memLp c₀ p₀ a f₀ hf₀.continuous hbase
  have hR := row_memLp c₁ p₁ b f₁ hf₁ hnew
  refine ⟨inverseRadialFourier (hL.toLp _),inverseRadialFourier (hR.toLp _),
    inverseRadialFourier_spectrum _ hL,inverseRadialFourier_spectrum _ hR,?_⟩
  rw [physical_row_difference_sq]
  exact actual_chirp_mixed_row_sq c₀ c₁ ell₀ ell₁ s t a b δ C M ε h₀ h₁ hst hε hδ he₀ he₁ he
    f₀ f₁ hf₀ hf₁ hab G radialSpectralMeasure hG hbound hbase hmoment hinput hc₀ hc₁ hcd hd
    hGI hBI hMI hII

#print axioms inverseRadialFourier_spectrum
#print axioms physical_row_difference_sq
#print axioms physical_selected_chirp_mixed_row_sq
end HBL.DynamicAudit.PhysicalChirpScale
