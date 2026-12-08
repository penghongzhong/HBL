import HBL.SelectedClockPhysicalChirp
import HBL.SelectedClockSourceVariationLipschitz
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal
namespace HBL.DynamicAudit.PhysicalSobolevChirp
open HBL.DynamicAudit.PhysicalChirpScale HBL.DynamicAudit.ActualChirpScale
open HBL.DynamicAudit.ExactSelectedChirp HBL.DynamicAudit.RowDifference
open HBL.DynamicAudit.ChirpMoment HBL.DynamicAudit.DilationMoment
open HBL.DynamicAudit.SourceVariationUnweighted HBL.DynamicAudit.SourceVariationLipschitz

private def density (q : ℝ) (ξ : X) : ℝ≥0 := Real.toNNReal ((‖ξ‖^q)^2)

private theorem density_measurable (q : ℝ) : Measurable (density q) := by
  have hn : Measurable (fun ξ : X => ‖ξ‖) := continuous_norm.measurable
  exact ((hn.pow_const q).pow_const (2:ℕ)).real_toNNReal

def sobolevMeasure (q : ℝ) : Measure X :=
  volume.withDensity (fun ξ => (density q ξ : ℝ≥0∞))

def radialSobolevMeasure (q : ℝ) : Measure ℝ :=
  Measure.map (fun ξ : X => ‖ξ‖) (sobolevMeasure q)

private theorem radius_preserving (q : ℝ) :
    MeasurePreserving (fun ξ : X => ‖ξ‖) (sobolevMeasure q) (radialSobolevMeasure q) :=
  ⟨continuous_norm.measurable,rfl⟩

/-- All quantitative hypotheses concern the original source and its parameter
variation; the output spectra are computed by Fourier transformation. -/
structure SourceMoments (ν : Measure ℝ) (f₀ f₁ : ℝ → ℂ) (G : ℝ → ℝ)
    (a b δ M : ℝ) : Prop where
  env : MemLp G 2 ν
  deriv_bound : ∀ r d, d ∈ Icc a b →
    |Real.exp (-d)*r| * ‖deriv f₀ (Real.exp (-d)*r)‖ ≤ G r
  base : MemLp (dilate f₀ a) 2 ν
  moment : MemLp (fun r => r^2 * ‖dilate f₀ a r‖) 2 ν
  input : MemLp (fun r => dilate f₁ b r - dilate f₀ b r) 2 ν
  env_sq : (∫ r, (G r)^2 ∂ν) ≤ M^2
  base_sq : (∫ r, ‖dilate f₀ a r‖^2 ∂ν) ≤ M^2
  moment_sq : (∫ r, (r^2*‖dilate f₀ a r‖)^2 ∂ν) ≤ M^2
  input_sq : (∫ r, ‖dilate f₁ b r-dilate f₀ b r‖^2 ∂ν) ≤ δ^2*M^2

private theorem row_cont (c : ℂ) (p d : ℝ) (f : ℝ → ℂ) (hc : Continuous f) :
    Continuous (row c p d f) := by
  have hφ : Continuous (fun r : ℝ => Complex.exp (Complex.I*((p*r^2 : ℝ):ℂ))) := by fun_prop
  exact (continuous_const.mul hφ).mul (hc.comp (continuous_const.mul continuous_id))

private theorem row_mem (c : ℂ) (p d : ℝ) (f : ℝ → ℂ) (hc : Continuous f)
    (ν : Measure ℝ) (hm : MemLp (dilate f d) 2 ν) : MemLp (row c p d f) 2 ν := by
  refine (hm.norm.const_mul ‖c‖).mono' (row_cont c p d f hc).aestronglyMeasurable ?_
  filter_upwards with r
  simp only [row,phase,norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one]
  exact le_rfl

private theorem second_input_mem (f₀ f₁ : ℝ → ℂ) (hf₀ : Differentiable ℝ f₀)
    (G : ℝ → ℝ) (a b δ M : ℝ) (hab : a ≤ b) (ν : Measure ℝ)
    (hm : SourceMoments ν f₀ f₁ G a b δ M) : MemLp (dilate f₁ b) 2 ν := by
  have hc (d : ℝ) : Continuous (dilate f₀ d) :=
    hf₀.continuous.comp (continuous_const.mul continuous_id)
  have hD : MemLp (fun r => dilate f₀ b r - dilate f₀ a r) 2 ν := by
    apply (hm.env.const_mul (b-a)).mono' ((hc b).sub (hc a)).aestronglyMeasurable
    exact Eventually.of_forall (fun r => dilate_difference_pointwise f₀ hf₀ a b r (G r) hab (hm.deriv_bound r))
  have he : dilate f₁ b = (fun r => dilate f₁ b r-dilate f₀ b r) +
      ((fun r => dilate f₀ b r-dilate f₀ a r) + dilate f₀ a) := by
    funext r
    simp only [Pi.add_apply,sub_add_cancel]
  rw [he]
  exact hm.input.add (hD.add hm.base)

/-- Squared homogeneous Sobolev norm computed from the actual Fourier
transform. The accompanying membership statement ensures finiteness. -/
def physicalSobolevSquare (q : ℝ) (u : PhysicalL2) : ℝ :=
  ∫ ξ : X, (‖ξ‖^q * ‖(Lp.fourierTransformₗᵢ X ℂ u) ξ‖)^2

theorem sobolev_spectrum_transfer (q : ℝ) (u : PhysicalL2) (f : ℝ → ℂ)
    (hS : ((Lp.fourierTransformₗᵢ X ℂ) u : X → ℂ) =ᵐ[volume] fun ξ => f ‖ξ‖)
    (hf : MemLp f 2 (radialSobolevMeasure q)) :
    MemLp ((Lp.fourierTransformₗᵢ X ℂ) u : X → ℂ) 2 (sobolevMeasure q) ∧
    physicalSobolevSquare q u = ∫ r, ‖f r‖^2 ∂radialSobolevMeasure q := by
  let U : X → ℂ := (Lp.fourierTransformₗᵢ X ℂ) u
  have hs : U =ᵐ[sobolevMeasure q] fun ξ => f ‖ξ‖ :=
    hS.filter_mono (withDensity_absolutelyContinuous volume _).ae_le
  have hU : MemLp U 2 (sobolevMeasure q) :=
    MemLp.ae_eq hs.symm (hf.comp_measurePreserving (radius_preserving q))
  refine ⟨hU,?_⟩
  have hrepr : (∫ ξ : X, ‖U ξ‖^2 ∂sobolevMeasure q) = physicalSobolevSquare q u := by
    unfold sobolevMeasure physicalSobolevSquare
    rw [integral_withDensity_eq_integral_smul (density_measurable q) (fun ξ : X => ‖U ξ‖^2)]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [NNReal.smul_def]
    change (Real.toNNReal ((‖ξ‖^q)^2) : ℝ) * ‖U ξ‖^2 = (‖ξ‖^q * ‖U ξ‖)^2
    rw [Real.coe_toNNReal _ (sq_nonneg _), mul_pow]
  rw [← hrepr]
  change _ = ∫ r, ‖f r‖^2 ∂Measure.map (fun ξ : X => ‖ξ‖) (sobolevMeasure q)
  rw [integral_map continuous_norm.aemeasurable (hf.aestronglyMeasurable.norm.pow _)]
  apply integral_congr_ae
  filter_upwards [hs] with ξ hξ
  rw [hξ]

/-- A continuous radial spectrum with finite first homogeneous moment already
belongs to Euclidean L². Continuity controls the unit frequency ball; the
weight controls its complement. -/
theorem radial_memLp_of_first_sobolev (f : ℝ → ℂ) (hc : Continuous f)
    (hf : MemLp f 2 (radialSobolevMeasure 1)) : MemLp f 2 radialSpectralMeasure := by
  let F := fun ξ : X => f ‖ξ‖
  have hC : Continuous F := hc.comp continuous_norm
  have hM : MemLp F 2 (sobolevMeasure 1) := hf.comp_measurePreserving (radius_preserving 1)
  have hI := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mp hM
  have hW : Integrable (fun ξ : X => ‖ξ‖^2 * ‖F ξ‖^2) volume := by
    have h := (integrable_withDensity_iff_integrable_smul (density_measurable 1)).1 hI
    convert h using 1
    funext ξ
    simp [density, NNReal.smul_def, smul_eq_mul]
  have hi : IntegrableOn (fun ξ : X => ‖F ξ‖^2) (Metric.closedBall 0 1) volume :=
    (hC.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have ho : IntegrableOn (fun ξ : X => ‖F ξ‖^2) (Metric.closedBall 0 1)ᶜ volume := by
    apply hW.integrableOn.mono' (hC.norm.pow 2).aestronglyMeasurable
    have hset : MeasurableSet ((Metric.closedBall (0:X) (1:ℝ))ᶜ) :=
      Metric.isClosed_closedBall.measurableSet.compl
    filter_upwards [ae_restrict_mem (μ := volume) hset] with ξ hx
    have hx' : 1 < ‖ξ‖ := by
      simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  have hfull : Integrable (fun ξ : X => ‖F ξ‖^2) volume := by
    simpa only [Set.union_compl_self,integrableOn_univ] using hi.union ho
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (integrable_map_measure (hc.norm.pow 2).aestronglyMeasurable continuous_norm.aemeasurable).2
  exact hfull

theorem physical_selected_two_sobolev_lipschitz (c₀ c₁ : ℂ) (ell₀ ell₁ : ℝ → ℝ)
    (s t a b δ C M ε : ℝ)
    (h₀ : ∀ u, 0 < ell₀ u) (h₁ : ∀ u, 0 < ell₁ u) (hst : s ≤ t)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (he₀ : ell₀ s ≤ ε) (he₁ : ell₁ s ≤ ε)
    (he : |ell₁ s-ell₀ s| ≤ ε*δ)
    (f₀ f₁ : ℝ → ℂ) (hf₀ : Differentiable ℝ f₀) (hf₁ : Continuous f₁)
    (hab : a ≤ b) (hc₀ : ‖c₀‖ ≤ C) (hc₁ : ‖c₁‖ ≤ C)
    (hcd : ‖c₁-c₀‖ ≤ C*δ) (hd : b-a ≤ δ)
    (hmom : ∀ q ∈ ({1,25/16} : Set ℝ), ∃ G,
      SourceMoments (radialSobolevMeasure q) f₀ f₁ G a b δ M) :
    ∃ u₀ u₁ : PhysicalL2,
      (((Lp.fourierTransformₗᵢ X ℂ) u₀ : X → ℂ) =ᵐ[volume]
        fun ξ => row c₀ (selectedTerminalChirp ell₀ s t) a f₀ ‖ξ‖) ∧
      (((Lp.fourierTransformₗᵢ X ℂ) u₁ : X → ℂ) =ᵐ[volume]
        fun ξ => row c₁ (selectedTerminalChirp ell₁ s t) b f₁ ‖ξ‖) ∧
      ∀ q ∈ ({1,25/16} : Set ℝ),
        MemLp ((Lp.fourierTransformₗᵢ X ℂ) u₀ : X → ℂ) 2 (sobolevMeasure q) ∧
        MemLp ((Lp.fourierTransformₗᵢ X ℂ) u₁ : X → ℂ) 2 (sobolevMeasure q) ∧
        MemLp ((Lp.fourierTransformₗᵢ X ℂ) (u₁-u₀) : X → ℂ) 2 (sobolevMeasure q) ∧
        physicalSobolevSquare q (u₁-u₀) ≤ (14+24*ε^4)*C^2*δ^2*M^2 := by
  let p₀ := selectedTerminalChirp ell₀ s t
  let p₁ := selectedTerminalChirp ell₁ s t
  let R₀ := row c₀ p₀ a f₀
  let R₁ := row c₁ p₁ b f₁
  obtain ⟨G₁,hFirst⟩ := hmom 1 (by simp)
  have hbase₀ := radial_memLp_of_first_sobolev (dilate f₀ a)
    (hf₀.continuous.comp (continuous_const.mul continuous_id)) hFirst.base
  have hbase₁ := radial_memLp_of_first_sobolev (dilate f₁ b)
    (hf₁.comp (continuous_const.mul continuous_id))
    (second_input_mem f₀ f₁ hf₀ G₁ a b δ M hab (radialSobolevMeasure 1) hFirst)
  have hL := row_mem c₀ p₀ a f₀ hf₀.continuous radialSpectralMeasure hbase₀
  have hR := row_mem c₁ p₁ b f₁ hf₁ radialSpectralMeasure hbase₁
  let u₀ := inverseRadialFourier (hL.toLp _)
  let u₁ := inverseRadialFourier (hR.toLp _)
  have hU₀ := inverseRadialFourier_spectrum R₀ hL
  have hU₁ := inverseRadialFourier_spectrum R₁ hR
  refine ⟨u₀,u₁,hU₀,hU₁,?_⟩
  intro q hq
  let ν := radialSobolevMeasure q
  obtain ⟨G,hm⟩ := hmom q hq
  have hW₀ := row_mem c₀ p₀ a f₀ hf₀.continuous ν hm.base
  have hW₁ := row_mem c₁ p₁ b f₁ hf₁ ν (second_input_mem f₀ f₁ hf₀ G a b δ M hab ν hm)
  have hD : ((Lp.fourierTransformₗᵢ X ℂ) (u₁-u₀) : X → ℂ) =ᵐ[volume]
      fun ξ => (R₁-R₀) ‖ξ‖ := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub ((Lp.fourierTransformₗᵢ X ℂ) u₁)
      ((Lp.fourierTransformₗᵢ X ℂ) u₀),hU₁,hU₀] with ξ hx h1 h0
    rw [hx]
    change ((Lp.fourierTransformₗᵢ X ℂ) u₁) ξ - ((Lp.fourierTransformₗᵢ X ℂ) u₀) ξ = R₁ ‖ξ‖ - R₀ ‖ξ‖
    rw [show ((Lp.fourierTransformₗᵢ X ℂ) u₁) ξ = R₁ ‖ξ‖ from h1,
      show ((Lp.fourierTransformₗᵢ X ℂ) u₀) ξ = R₀ ‖ξ‖ from h0]
  obtain ⟨hFin,hval⟩ := sobolev_spectrum_transfer q (u₁-u₀) (R₁-R₀) hD (hW₁.sub hW₀)
  refine ⟨(sobolev_spectrum_transfer q u₀ R₀ hU₀ hW₀).1,
    (sobolev_spectrum_transfer q u₁ R₁ hU₁ hW₁).1,hFin,?_⟩
  rw [hval]
  have hp := actual_chirp_relative_scale_bound ell₀ ell₁ s t ε δ h₀ h₁ hst hε hδ he₀ he₁ he
  have h0 := pow_le_pow_left₀ (norm_nonneg c₀) hc₀ 2
  have h1 := pow_le_pow_left₀ (norm_nonneg c₁) hc₁ 2
  have h2 := pow_le_pow_left₀ (norm_nonneg (c₁-c₀)) hcd 2
  have h3 := pow_le_pow_left₀ (sub_nonneg.mpr hab) hd 2
  have h4 := pow_le_pow_left₀ (abs_nonneg (p₁-p₀)) hp 2
  have ht := changedRow_joint_lipschitz_sq c₀ c₁ p₀ p₁ a b f₀ f₁ hf₀ hf₁ hab G ν hm.env hm.deriv_bound
    hm.base hm.moment hm.input
  change (∫ r, ‖changedRow c₀ c₁ p₀ p₁ a b f₀ f₁ r‖^2 ∂ν) ≤ _
  refine ht.trans ?_
  calc
    _ ≤ 2*(C^2*(δ^2*M^2)+3*(C^2*δ^2*M^2+(C*δ)^2*M^2+
        C^2*(2*ε^2*δ)^2*M^2)) := by
      gcongr
      all_goals first | exact hm.input_sq | exact hm.base_sq | exact hm.env_sq | exact hm.moment_sq | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact hc₀ | exact hc₁ | exact hcd | exact hd | exact hp | positivity
    _ = _ := by ring

#print axioms radial_memLp_of_first_sobolev
#print axioms sobolev_spectrum_transfer
#print axioms physical_selected_two_sobolev_lipschitz
end HBL.DynamicAudit.PhysicalSobolevChirp
