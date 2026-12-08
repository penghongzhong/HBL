import HBL.V7.Original10PhysicalRoot
import HBL.PhysicalScaleNormalization
import HBL.AffineTailLogIntegralEvaluation
import HBL.AffineTailPlusAsymptotics

noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
namespace HBL.V7.Original12
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail HBL.L2Kernel
open HBL.V7.Original10 HBL.V7.Original10Physical

/-- The actual dilation generator in the physical radial energy completion.
The terminal theorem also identifies its derivative coordinate with
the derivative of the explicit dilation profile. -/
def scaleEnergy : E := physicalEnergyEquiv.symm weightedVolterraScaleVector

/-- Real bilinear form defined by polarization of the actual physical
gradient, local and nonlocal energy integrals. -/
def physicalRealPair (u v : E) : ℝ :=
  (realPhysicalForm (u + v) - realPhysicalForm u - realPhysicalForm v) / 2

private theorem coord_back (q : FullRadialEnergyL2) :
    physicalEnergyEmbedding (physicalEnergyEquiv.symm q) = q :=
  physicalEnergySurjectivity_certified.2.2.2.2.1 q

private theorem qcoord (u : E) : realPhysicalForm u =
    (4 * Real.pi) * inner ℝ (weightedVolterraAPlus (physicalEnergyEmbedding u))
      (physicalEnergyEmbedding u) := by
  rw [physical_form_eq]
  simp [radialRealForm, completedRadialTwoChannelForm]

private theorem paircoord (u v : E) : physicalRealPair u v =
    (4 * Real.pi) * inner ℝ (weightedVolterraAPlus (physicalEnergyEmbedding u))
      (physicalEnergyEmbedding v) := by
  simp only [physicalRealPair, qcoord, map_add, inner_add_left, inner_add_right]
  have h : inner ℝ (weightedVolterraAPlus (physicalEnergyEmbedding v))
      (physicalEnergyEmbedding u) =
      inner ℝ (weightedVolterraAPlus (physicalEnergyEmbedding u))
        (physicalEnergyEmbedding v) := by
    calc
      _ = inner ℝ (physicalEnergyEmbedding u)
          (weightedVolterraAPlus (physicalEnergyEmbedding v)) :=
        real_inner_comm _ _
      _ = _ := ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        weightedVolterraAPlus_selfAdjoint) (physicalEnergyEmbedding u)
          (physicalEnergyEmbedding v)).symm
  rw [h]
  ring

private theorem physical_kernel (u : E) :
    (∀ v : E, physicalRealPair u v = 0) ↔
      u ∈ Submodule.span ℝ {scaleEnergy} := by
  constructor
  · intro hu
    let q := weightedVolterraAPlus (physicalEnergyEmbedding u)
    have h := hu (physicalEnergyEquiv.symm q)
    rw [paircoord, coord_back] at h
    have hz : inner ℝ q q = 0 := (mul_eq_zero.mp h).resolve_left (by positivity)
    rw [real_inner_self_eq_norm_sq] at hz
    have hn : ‖q‖ = 0 := by nlinarith [norm_nonneg q]
    have hk : physicalEnergyEmbedding u ∈ weightedVolterraAPlus.ker :=
      norm_eq_zero.mp hn
    rw [weightedVolterraAPlus_kernel_eq_span] at hk
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hk
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    apply physicalEnergyCompletion_certified.2.2.2.2.1
    rw [map_smul, scaleEnergy, coord_back, hc]
  · intro hu v
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hu
    rw [← hc, paircoord]
    simp only [map_smul, scaleEnergy, coord_back,
      physicalScaleNormalization_certified.2.2.2.1, smul_zero, inner_zero_left, mul_zero]

private theorem negative_exists :
    ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1 ∧
      ∀ u : S, u ≠ 0 → realPhysicalForm (u : E) < 0 := by
  let w : E := physicalEnergyEquiv.symm (weightedVolterraSineMode 0)
  let S : Submodule ℝ E := Submodule.span ℝ {w}
  have hw : realPhysicalForm w < 0 := by
    rw [qcoord, show physicalEnergyEmbedding w = weightedVolterraSineMode 0 from coord_back _]
    rw [weightedVolterraAPlus_negative_quadratic]
    exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)
  have hwne : w ≠ 0 := by
    intro h
    simp only [h, qcoord, map_zero, inner_zero_left, mul_zero, lt_self_iff_false] at hw
  have hn : ∀ u : S, u ≠ 0 → realPhysicalForm (u : E) < 0 := by
    intro u hu
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp u.property
    have hcne : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hc
      exact hu (Subtype.ext hc.symm)
    rw [← hc, qcoord]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [qcoord] at hw
    nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hcne) hw]
  exact ⟨S, (item10_physical_energy_root.2 S hn).1, finrank_span_singleton hwne, hn⟩

/-- A nonzero limiting constant forces failure of square integrability
in the actual half-line Lebesgue measure. -/
private theorem nonzero_tail_not_L2 (f : ℝ → ℝ) (a : ℝ)
    (ha : a ≠ 0) (hlim : Tendsto f atTop (𝓝 a)) :
    ¬ MemLp f 2 halfLineMeasure := by
  intro hm
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm
  have hb : 0 < |a| / 2 := by positivity
  have he : ∀ᶠ r : ℝ in atTop, |f r - a| < |a| / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 hlim) (|a| / 2) hb
  obtain ⟨R,hR⟩ := eventually_atTop.1 he
  let R' := max R 1
  have ht : IntegrableOn (fun r : ℝ => f r ^ 2) (Ioi R') := by
    change IntegrableOn (fun r : ℝ => f r ^ 2) (Ioi (0 : ℝ)) at hi
    exact hi.mono_set (Ioi_subset_Ioi (zero_le_one.trans (le_max_right R 1)))
  let c : ℝ := (|a| / 2)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hconst : IntegrableOn (fun _ : ℝ => c) (Ioi R') := by
    refine ht.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hclose := hR r ((le_max_left R 1).trans hr.le)
    have htri := abs_add_le (f r) (a - f r)
    have hsum : f r + (a - f r) = a := by ring
    rw [hsum, abs_sub_comm a (f r)] at htri
    have hsmall : |a| / 2 ≤ |f r| := by linarith
    have hsq := pow_le_pow_left₀ hb.le hsmall 2
    rw [Real.norm_eq_abs, abs_of_pos hc]
    simpa only [c, sq_abs] using hsq
  rcases (integrableOn_const_iff (C := c)).mp hconst with hz | hfinite
  · exact hc.ne' (by simpa using hz)
  · rw [Real.volume_Ioi] at hfinite
    exact lt_irrefl _ hfinite

/-- Original proposition 12: all conclusions, including exact physical
energy form index, the actual scale generator, both asymptotics and the
non-square-integrability of both zero channels. -/
theorem item12_physical_threshold_root :
    (∀ u : E, 0 ≤ physicalPhaseHessian u u) ∧
    (∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1 ∧
      ∀ u : S, u ≠ 0 → realPhysicalForm (u : E) < 0) ∧
    (∀ S : Submodule ℝ E,
      (∀ u : S, u ≠ 0 → realPhysicalForm (u : E) < 0) →
      FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ 1) ∧
    (∀ hm : MemLp (deriv (radialU (dilationGenerator bubble))) 2 halfLineMeasure,
      physicalEnergyEmbedding scaleEnergy =
        smoothToRadialDotH1 (dilationGenerator bubble) hm) ∧
    MemLp (deriv (radialU (dilationGenerator bubble))) 2 halfLineMeasure ∧
    (∀ u : E, (∀ v : E, physicalRealPair u v = 0) ↔
      u ∈ Submodule.span ℝ {scaleEnergy}) ∧
    (∀ r : ℝ, 0 < r → hMinusApply resonanceMinus r = 0 ∧ hPlusApply resonancePlus r = 0) ∧
    Tendsto (fun r => r * bubble r) atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun r => r * dilationGenerator bubble r) atTop (𝓝 (-(1 / 2 : ℝ))) ∧
    ¬ MemLp resonanceMinus 2 halfLineMeasure ∧
    ¬ MemLp resonancePlus 2 halfLineMeasure := by
  refine ⟨?_, negative_exists, item10_physical_energy_root.2, ?_,
    physicalScaleNormalization_certified.1, physical_kernel, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [physicalPhaseHessian_certified.2.2.1]
    exact mul_nonneg (by positivity) (weightedVolterraAMinus_nonneg _)
  · intro hm
    rw [scaleEnergy, coord_back, physicalScaleNormalization_certified.2.1 hm]
  · intro r hr
    exact ⟨hMinus_resonanceMinus_zero r, hPlus_resonancePlus_zero r hr⟩
  · exact resonanceMinus_tendsto_one
  · exact resonancePlus_tendsto_neg_half
  · exact nonzero_tail_not_L2 _ _ one_ne_zero resonanceMinus_tendsto_one
  · exact nonzero_tail_not_L2 _ _ (by norm_num) resonancePlus_tendsto_neg_half

#check @item12_physical_threshold_root
#print axioms item12_physical_threshold_root
end HBL.V7.Original12
