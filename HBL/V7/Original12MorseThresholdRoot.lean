import HBL.V7.Original10PhysicalRoot
import HBL.PhysicalScaleNormalization
import HBL.AffineTailPlusAsymptotics

/-! Candidate for the full original v7 proposition 12.
The physical integral bilinear form, not a coordinate-defined surrogate,
is identified by polarization of the preceding physical item 10 equality. -/
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ContDiff
namespace HBL.V7.Original12
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.L2Kernel HBL.V7.Original10 HBL.V7.Original10Physical

abbrev E := PhysicalRadialEnergyCompletion
abbrev L := FullRadialEnergyL2

/-- Actual bilinear real Hessian, expressed through the physical phase
integral and the already constructed physical nonlocal double integral. -/
def realBilinear (u v : E) : ℝ :=
  3 * physicalPhaseHessian u v -
    2 * inner ℝ (physicalGradientRealization u) (physicalGradientRealization v) -
    4 * hartreeKappa * physicalNonlocalForm u v

private theorem diagonal (u : E) : realBilinear u u = realPhysicalForm u := by
  unfold realBilinear realPhysicalForm physicalPhaseHessian
  rw [← L2.inner_def]
  ring

private theorem phase_coord (u v : E) :
    physicalPhaseHessian u v = (4 * Real.pi) *
      inner ℝ (weightedVolterraAMinus (physicalEnergyEmbedding u))
        (physicalEnergyEmbedding v) := physicalPhaseHessian_certified.2.2.1 u v

private theorem nonlocal_clm (u v : E) :
    physicalNonlocalForm u v = physicalNonlocalFormCLM u v :=
  physicalNonlocalForm_certified.2.2.1 u v

private theorem realBilinear_symm (u v : E) : realBilinear u v = realBilinear v u := by
  have hp : physicalPhaseHessian u v = physicalPhaseHessian v u := by
    rw [phase_coord, phase_coord]
    rw [(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      weightedVolterraAMinus_selfAdjoint) (physicalEnergyEmbedding u)
      (physicalEnergyEmbedding v)]
    rw [real_inner_comm]
  have hn : physicalNonlocalForm u v = physicalNonlocalForm v u :=
    physicalNonlocalForm_certified.2.2.2.2.2.2.1 u v
  unfold realBilinear
  rw [hp, hn, real_inner_comm (physicalGradientRealization u) (physicalGradientRealization v)]

private theorem realBilinear_add_diag (u v : E) :
    realBilinear (u+v) (u+v) = realBilinear u u + realBilinear v v +
      realBilinear u v + realBilinear v u := by
  simp only [realBilinear, phase_coord, nonlocal_clm, map_add,
    ContinuousLinearMap.add_apply, inner_add_left, inner_add_right]
  ring

private theorem radial_diag (u : E) :
    realPhysicalForm u = (4 * Real.pi) *
      inner ℝ (weightedVolterraAPlus (physicalEnergyEmbedding u))
        (physicalEnergyEmbedding u) := by
  rw [physical_form_eq]
  simp [radialRealForm, completedRadialTwoChannelForm]

/-- Full physical bilinear identification, derived rather than assumed. -/
theorem realBilinear_coordinate (u v : E) :
    realBilinear u v = (4 * Real.pi) *
      inner ℝ (weightedVolterraAPlus (physicalEnergyEmbedding u))
        (physicalEnergyEmbedding v) := by
  have h := realBilinear_add_diag u v
  rw [diagonal (u+v), diagonal u, diagonal v, radial_diag (u+v),
    radial_diag u, radial_diag v, realBilinear_symm v u] at h
  simp only [map_add, inner_add_left, inner_add_right] at h
  have hs : inner ℝ (weightedVolterraAPlus (physicalEnergyEmbedding v))
      (physicalEnergyEmbedding u) =
      inner ℝ (weightedVolterraAPlus (physicalEnergyEmbedding u))
        (physicalEnergyEmbedding v) := by
    rw [(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      weightedVolterraAPlus_selfAdjoint) (physicalEnergyEmbedding v)
      (physicalEnergyEmbedding u)]
    exact real_inner_comm _ _
  rw [hs] at h
  linarith only [h]

private theorem embed_equiv (q : L) :
    physicalEnergyEmbedding (physicalEnergyEquiv.symm q) = q :=
  physicalEnergySurjectivity_certified.2.2.2.2.1 q

def scaleEnergy : E := physicalEnergyEquiv.symm
  (smoothToRadialDotH1 (dilationGenerator bubble) physicalScaleNormalization_certified.1)

private theorem scale_coordinate :
    physicalEnergyEmbedding scaleEnergy = weightedVolterraScaleVector := by
  rw [scaleEnergy, embed_equiv]
  exact physicalScaleNormalization_certified.2.1 _

private theorem phase_coordinate :
    physicalEnergyEmbedding Wenergy = fullBubbleRadialEnergyL2 :=
  embed_equiv _

private theorem span_transfer (u q : L) (x w : E)
    (hx : physicalEnergyEmbedding x = u) (hw : physicalEnergyEmbedding w = q) :
    u ∈ Submodule.span ℝ {q} ↔ x ∈ Submodule.span ℝ {w} := by
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c, physicalEnergyCompletion_certified.2.2.2.2.1 ?_⟩
    rw [map_smul,hw,hx,hc]
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    rw [← hw, ← hx, ← map_smul, hc]

private theorem kernel_test (A : L →L[ℝ] L) (u : E) :
    (∀ v : E, (4 * Real.pi) *
      inner ℝ (A (physicalEnergyEmbedding u)) (physicalEnergyEmbedding v) = 0) ↔
      A (physicalEnergyEmbedding u) = 0 := by
  constructor
  · intro h
    have hz := h (physicalEnergyEquiv.symm (A (physicalEnergyEmbedding u)))
    rw [embed_equiv, real_inner_self_eq_norm_sq] at hz
    have hsq : ‖A (physicalEnergyEmbedding u)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hz).resolve_left (by positivity)
    exact norm_eq_zero.mp (pow_eq_zero hsq)
  · intro hu v
    rw [hu, inner_zero_left, mul_zero]

private theorem real_kernel (u : E) :
    (∀ v : E, realBilinear u v = 0) ↔ u ∈ Submodule.span ℝ {scaleEnergy} := by
  simp_rw [realBilinear_coordinate]
  rw [kernel_test, ← LinearMap.mem_ker, weightedVolterraAPlus_kernel_eq_span]
  exact span_transfer _ _ u scaleEnergy rfl scale_coordinate

private theorem phase_kernel (u : E) :
    (∀ v : E, physicalPhaseHessian u v = 0) ↔ u ∈ Submodule.span ℝ {Wenergy} := by
  simp_rw [phase_coord]
  rw [kernel_test, ← LinearMap.mem_ker, weightedVolterraAMinus_kernel_eq_bubble_span]
  exact span_transfer _ _ u Wenergy rfl phase_coordinate

private theorem negative_exists :
    ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1 ∧
      ∀ u : S, u ≠ 0 → realPhysicalForm (u : E) < 0 := by
  let q : L := weightedVolterraSineMode 0
  let e : E := physicalEnergyEquiv.symm q
  let S : Submodule ℝ E := Submodule.span ℝ {e}
  have hq : q ≠ 0 := by
    intro hz
    have hn := weightedVolterraSineMode_orthonormal.norm_eq_one 0
    change ‖q‖ = 1 at hn
    rw [hz, norm_zero] at hn
    norm_num at hn
  have he : e ≠ 0 := by
    intro hz
    have h := embed_equiv q
    change physicalEnergyEmbedding e = q at h
    rw [hz, map_zero] at h
    exact hq h.symm
  have hn (u : S) (hu : u ≠ 0) : realPhysicalForm (u : E) < 0 := by
    have hc : physicalEnergyEmbedding (u : E) ∈ Submodule.span ℝ {q} :=
      (span_transfer _ _ (u : E) e rfl (embed_equiv q)).mpr u.property
    have hu' : physicalEnergyEmbedding (u : E) ≠ 0 := by
      intro hz
      apply hu
      apply Subtype.ext
      apply physicalEnergyCompletion_certified.2.2.2.2.1
      rwa [map_zero]
    rw [radial_diag]
    exact mul_neg_of_pos_of_neg (by positivity)
      (weightedVolterraAPlus_negative_on_first_span _ hc hu')
  exact ⟨S, (item10_physical_energy_root.2 S hn).1,
    finrank_span_singleton he, hn⟩

/-- A nonzero constant limit prevents square integrability on the whole
positive half-line, including the exact two resonance profiles. -/
private theorem nonL2_of_limit (f : ℝ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hf : Tendsto f atTop (𝓝 c)) : ¬ MemLp f 2 halfLineMeasure := by
  intro hmem
  have hpos : 0 < |c| / 2 := div_pos (abs_pos.mpr hc) (by norm_num)
  have ht : Tendsto (fun r => |f r|) atTop (𝓝 |c|) := hf.abs
  have hb : ∀ᶠ r in atTop, |c| / 2 < |f r| :=
    ht.eventually (gt_mem_nhds (by linarith [abs_pos.mpr hc]))
  obtain ⟨R, hR⟩ := eventually_atTop.1 hb
  let T := max R 0
  let m : Measure ℝ := volume.restrict (Ioi T)
  have hsub : Ioi T ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (le_max_right _ _)
  have hm : MemLp f 2 m := hmem.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hconst : MemLp (fun _ : ℝ => |c| / 2) 2 m := by
    apply hm.mono aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have htr : T < r := hr
    rw [Real.norm_eq_abs, abs_of_pos hpos, Real.norm_eq_abs]
    exact (hR r ((le_max_left R 0).trans htr.le)).le
  have hbad := (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp hconst
  rcases hbad with hzero | hfinite
  · exact hpos.ne' hzero
  · simpa [m, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioi] using hfinite

/-- Entire original proposition 12, with all energy-space conclusions,
exact scaling profile and both non-square-integrable threshold channels. -/
theorem original12_morse_threshold_root :
    (∀ u : E, 0 ≤ physicalPhaseHessian u u) ∧
    (∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1 ∧
      ∀ u : S, u ≠ 0 → realPhysicalForm (u : E) < 0) ∧
    (∀ S : Submodule ℝ E,
      (∀ u : S, u ≠ 0 → realPhysicalForm (u : E) < 0) →
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ 1) ∧
    (∀ u : E, (∀ v : E, realBilinear u v = 0) ↔ u ∈ Submodule.span ℝ {scaleEnergy}) ∧
    (∀ u : E, (∀ v : E, physicalPhaseHessian u v = 0) ↔ u ∈ Submodule.span ℝ {Wenergy}) ∧
    Tendsto resonanceMinus atTop (𝓝 (1 : ℝ)) ∧
    Tendsto resonancePlus atTop (𝓝 (-(1 / 2 : ℝ))) ∧
    (¬ MemLp resonanceMinus 2 halfLineMeasure) ∧
    (¬ MemLp resonancePlus 2 halfLineMeasure) := by
  refine ⟨physicalPhaseHessian_certified.2.2.2.2.2.1, negative_exists,
    item10_physical_energy_root.2, real_kernel, phase_kernel,
    resonanceMinus_tendsto_one, resonancePlus_tendsto_neg_half, ?_, ?_⟩
  · exact nonL2_of_limit _ 1 (by norm_num) resonanceMinus_tendsto_one
  · exact nonL2_of_limit _ (-(1/2)) (by norm_num) resonancePlus_tendsto_neg_half

#check @original12_morse_threshold_root
#print axioms realBilinear_coordinate
#print axioms original12_morse_threshold_root
end HBL.V7.Original12
