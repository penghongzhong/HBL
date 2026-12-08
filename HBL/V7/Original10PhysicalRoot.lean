import HBL.V7.Original10MorseRoot
import HBL.V7.ExplicitAngularKernel
import HBL.PhysicalNonlocalForm
import HBL.WeightedVolterraRadialForm
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
Candidate for the original item 10 terminal type. The new obligation is the
physical nonlocal double integral, not another abstract index estimate.
-/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff RealInnerProductSpace Topology Pointwise
namespace HBL.V7.Original10Physical
open HBL.V7.Spherical HBL.Modulation HBL.Modulation.Monopole
open HBL.Modulation.AffineTail HBL.L2Kernel HBL.V7.Original10

private abbrev X := PhysicalRadialSpace3
private abbrev E := PhysicalRadialEnergyCompletion
private abbrev mu : Measure X := volume
private abbrev P := S2 × Ioi (0 : ℝ)

/-- Full polar integration, not only the norm-dependent special case. -/
private theorem polar_integral (F : X → ℝ) (hF : Integrable F mu) :
    (∫ x, F x ∂mu) =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * (∫ w : S2, F (r • (w : X)) ∂surface) := by
  let H := homeomorphUnitSphereProd X
  have hd : Module.finrank ℝ X - 1 = 2 := by simp [X, PhysicalRadialSpace3]
  have hp : MeasurePreserving H (mu.comap Subtype.val)
      (surface.prod (Measure.volumeIoiPow 2)) := by
    simpa only [H, surface, hd] using mu.measurePreserving_homeomorphUnitSphereProd
  let G : P → ℝ := fun p => F ((p.2 : ℝ) • (p.1 : X))
  have hc : (fun x : ({0}ᶜ : Set X) => G (H x)) = (fun x : ({0}ᶜ : Set X) => F (x : X)) := by
    funext x
    have h := congrArg Subtype.val (H.symm_apply_apply x)
    rw [show ((H.symm (H x) : ({0}ᶜ : Set X)) : X) =
      ((H x).2 : ℝ) • ((H x).1 : X) by
      simp [H, homeomorphUnitSphereProd_symm_apply_coe]] at h
    exact congrArg F h
  have hi : Integrable G (surface.prod (Measure.volumeIoiPow 2)) := by
    apply (hp.integrable_comp_emb H.measurableEmbedding).mp
    change Integrable (fun x => G (H x)) _
    rw [hc]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      hF.integrableOn
  calc
    _ = ∫ x : ({0}ᶜ : Set X), F (x : X) ∂mu.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl F,
        restrict_compl_singleton]
    _ = ∫ p, G p ∂surface.prod (Measure.volumeIoiPow 2) := by
      rw [← hp.integral_comp H.measurableEmbedding G, hc]
    _ = ∫ r : Ioi (0 : ℝ), (∫ w : S2, G (w,r) ∂surface)
          ∂Measure.volumeIoiPow 2 := integral_prod_symm G hi
    _ = _ := by
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi
          (fun r => Real.toNNReal (r ^ 2) • (∫ w : S2, F (r • (w : X)) ∂surface))]
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private def angularRow (r s : ℝ) : ℝ :=
  (2 * Real.pi / (r * s)) * Real.log ((r+s)/|r-s|)

/-- A physical inverse-square Riesz row, transported by a real orthogonal
reflection and the actual Haar polar formula. Integrability is only that
of the actual row; the angular equality is a conclusion. -/
private theorem actual_row (x : X) (hx : x ≠ 0) (a : ℝ) (g : ℝ → ℝ)
    (hi : Integrable (fun y : X => physicalHartreeKernel (y-x)*a*g ‖y‖) mu) :
    (∫ y : X, physicalHartreeKernel (y-x)*a*g ‖y‖) =
      ∫ s in Ioi (0 : ℝ), s^2 * (angularRow ‖x‖ s * a * g s) := by
  let z : X := ‖x‖ • axis
  let R : X ≃ₗᵢ[ℝ] X := (Submodule.span ℝ {x-z})ᗮ.reflection
  have hz : ‖x‖ = ‖z‖ := by simp [z, norm_smul, axis_norm]
  have hRx : R x = z := Submodule.reflection_sub hz
  let F : X → ℝ := fun y => physicalHartreeKernel (y-z)*a*g ‖y‖
  have he : (fun y => F (R y)) =
      fun y : X => physicalHartreeKernel (y-x)*a*g ‖y‖ := by
    funext y
    dsimp [F, physicalHartreeKernel]
    rw [← hRx, ← map_sub, R.norm_map, R.norm_map]
  have hp := R.measurePreserving
  have hF : Integrable F mu := by
    apply (hp.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mp
    change Integrable (fun y => F (R y)) mu
    rwa [he]
  calc
    _ = ∫ y, F y ∂mu := by
      rw [← hp.integral_comp R.toHomeomorph.measurableEmbedding F, he]
    _ = _ := by
      rw [polar_integral F hF]
      apply integral_congr_ae
      have hn : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ ‖x‖ := by
        rw [ae_iff]
        simp
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_mono Measure.restrict_le_self hn] with s hs hne
      have hs' : 0 < s := hs
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpoint : (fun w : S2 => F (s • (w : X))) =
          fun w => pointKernel axis ‖x‖ s w * a * g s := by
        funext w
        dsimp [F,z,physicalHartreeKernel,pointKernel]
        rw [norm_smul, norm_sphere_point, Real.norm_eq_abs, abs_of_pos hs', mul_one,
          norm_sub_rev, inv_pow]
      rw [hpoint, integral_mul_const, integral_mul_const]
      change s^2 * (angularIntegral axis ‖x‖ s * a * g s) = _
      rw [explicit_angular_kernel _ _ hr hs' (Ne.symm hne)]
      rfl

private def density (f : ℝ → ℝ) (r : ℝ) : ℝ := bubble r ^ 3 * f r

private def corePair (f : ℝ → ℝ) (p : X × X) : ℝ :=
  physicalHartreeKernel (p.2-p.1) * density f ‖p.1‖ * density f ‖p.2‖

/-- Normalizations of the physical and reduced double integrals agree,
including the factor 4*pi from the outer radial integration. -/
theorem physical_double_integral (f : ℝ → ℝ)
    (hi : Integrable (corePair f) (mu.prod mu))
    (hm : MemLp (fun r => weightedGreenDecay r * radialU f r) 2 halfLineMeasure) :
    (4 * hartreeKappa) * (∫ p, corePair f p ∂mu.prod mu) =
      (4 * Real.pi) *
        (∫ p : ℝ × ℝ, hartreeKernel p.1 p.2 * (radialU f p.1 * radialU f p.2)
          ∂halfLineMeasure.prod halfLineMeasure) := by
  rw [integral_prod _ hi]
  have hn : ∀ᵐ x : X ∂mu, x ≠ 0 := by
    rw [ae_iff]
    simp
  have he : (∫ x : X, ∫ y : X, corePair f (x,y)) =
      ∫ x : X, (∫ s in Ioi (0 : ℝ),
        s^2 * (angularRow ‖x‖ s * density f ‖x‖ * density f s)) := by
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae, hn] with x hx hne
    exact actual_row x hne (density f ‖x‖) (density f) hx
  rw [he, physicalRadial3_integral
    (fun r => ∫ s in Ioi (0 : ℝ), s^2 * (angularRow r s * density f r * density f s))]
  have hri := hartreeProfileForm_integrable (radialU f) (radialU f) hm hm
  rw [integral_prod _ hri]
  change (4*hartreeKappa) * ((4*Real.pi) *
      ∫ r in Ioi (0 : ℝ), r^2 * (∫ s in Ioi (0 : ℝ),
        s^2 * (angularRow r s * density f r * density f s))) =
    (4*Real.pi) * (∫ r in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
      hartreeKernel r s * (radialU f r * radialU f s))
  rw [mul_left_comm (4*hartreeKappa) (4*Real.pi), ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [← mul_assoc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  have hr' : 0 < r := hr
  have hs' : 0 < s := hs
  unfold angularRow density hartreeKernel radialU
  field_simp [hr'.ne', hs'.ne']
  ring

/-- The physical real form on the actual energy completion. The gradient,
local potential, and singular three-dimensional integral are all explicit. -/
def realPhysicalForm (u : E) : ℝ :=
  (∫ x : X, inner ℝ (physicalGradientRealization u x) (physicalGradientRealization u x)) -
  9 * (∫ x : X, bubble ‖x‖ ^ 4 * physicalL6Realization u x * physicalL6Realization u x) -
  4 * hartreeKappa * physicalNonlocalForm u u

private theorem actual_nonlocal_on_core (f : PhysicalGradientCore) :
    Integrable (corePair f) (mu.prod mu) ∧
      physicalNonlocalForm (f : E) (f : E) = ∫ p, corePair f p ∂mu.prod mu := by
  have ha := physicalL6Realization_certified.2.1 f
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := mu) (ν := mu)).ae ha
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := mu) (ν := mu)).ae ha
  have he : (fun p : X × X => physicalHartreeKernel (p.2-p.1) *
      (physicalCubicWeight p.1 * physicalL6Realization (f : E) p.1) *
      (physicalCubicWeight p.2 * physicalL6Realization (f : E) p.2)) =ᵐ[mu.prod mu] corePair f := by
    filter_upwards [hfst, hsnd] with p h1 h2
    rw [h1, h2]
    rfl
  exact ⟨(physicalNonlocalForm_certified.2.1 (f : E) (f : E)).congr he,
    integral_congr_ae he⟩

private theorem physical_on_core (f : PhysicalGradientCore) :
    realPhysicalForm (f : E) = radialRealForm (f : E) := by
  have hf : ContDiff ℝ 1 (f : ℝ → ℝ) := f.property.1
  obtain ⟨R, hR, hc⟩ := f.property.2
  have hfm := radialU_deriv_memLp_of_upperSupport f hf R hR hc
  have hm := weightedRadialU_memLp f hf hfm
  have hcoord : physicalEnergyEmbedding (f : E) = smoothToRadialDotH1 f hfm := by
    rw [physicalEnergyCompletion_certified.2.2.1]
    rfl
  have hk : (∫ x : X, inner ℝ (physicalGradientRealization (f : E) x)
      (physicalGradientRealization (f : E) x)) =
      (4*Real.pi) * (∫ r : ℝ, deriv (radialU f) r * deriv (radialU f) r ∂halfLineMeasure) := by
    rw [← L2.inner_def, real_inner_self_eq_norm_sq,
      physicalVectorGradient_certified.2.2.1,
      ← physicalEnergyCompletion_certified.2.2.2.1 (f : E), hcoord,
      ← real_inner_self_eq_norm_sq, smoothRadialEnergy_coordinate_pairing]
  have hv : (∫ x : X, bubble ‖x‖ ^ 4 * physicalL6Realization (f : E) x *
      physicalL6Realization (f : E) x) =
      (4*Real.pi) * (∫ r : ℝ, weightedGreenDecay r^2 * radialU f r * radialU f r ∂halfLineMeasure) := by
    rw [← physicalRadial3_localHartreePotential_pairing f f]
    apply integral_congr_ae
    filter_upwards [physicalL6Realization_certified.2.1 f] with x hx
    rw [hx]
    rfl
  have hn := actual_nonlocal_on_core f
  have hnon := physical_double_integral f hn.1 hm
  rw [← hn.2] at hnon
  unfold realPhysicalForm radialRealForm completedRadialTwoChannelForm
  rw [hk, hv, hnon, hcoord]
  simp only [map_zero, inner_zero_left, add_zero]
  rw [weightedVolterraAPlus_radial_profile_pairing f f hf hf hfm hfm]
  ring

private theorem actual_continuous : Continuous realPhysicalForm := by
  have hk : Continuous (fun u : E =>
      inner ℝ (physicalGradientRealization u) (physicalGradientRealization u)) :=
    physicalGradientRealization.continuous.inner physicalGradientRealization.continuous
  have hp := physicalPhaseHessian_certified.2.2.2.1.comp
    (continuous_id.prodMk continuous_id : Continuous (fun u : E => (u,u)))
  have hn := physicalNonlocalForm_certified.2.2.2.1.comp
    (continuous_id.prodMk continuous_id : Continuous (fun u : E => (u,u)))
  have he : realPhysicalForm = fun u =>
      3 * physicalPhaseHessian u u -
      2 * inner ℝ (physicalGradientRealization u) (physicalGradientRealization u) -
      (4 * hartreeKappa) * physicalNonlocalForm u u := by
    funext u
    unfold realPhysicalForm physicalPhaseHessian
    rw [← L2.inner_def]
    ring
  rw [he]
  exact ((continuous_const.mul hp).sub (continuous_const.mul hk)).sub
    (continuous_const.mul hn)

theorem physical_form_eq (u : E) : realPhysicalForm u = radialRealForm u := by
  have hr : Continuous radialRealForm := by
    unfold radialRealForm completedRadialTwoChannelForm
    exact continuous_const.mul
      (((weightedVolterraAPlus.continuous.comp physicalEnergyEmbedding.continuous).inner
        physicalEnergyEmbedding.continuous).add continuous_const)
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq actual_continuous hr
  | ih f => exact physical_on_core f

/-- Terminal type: tangent nonnegativity and the Morse bound on every
negative subspace, in the genuine physical integral realization. -/
theorem item10_physical_energy_root :
    (∀ u : E,
      (∫ x : X, inner ℝ (physicalGradientRealization Wenergy x)
          (physicalGradientRealization u x)) = 0 → 0 ≤ realPhysicalForm u) ∧
    (∀ S : Submodule ℝ E,
      (∀ u : S, u ≠ 0 → realPhysicalForm (u : E) < 0) →
      FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ 1) := by
  simpa only [physical_form_eq] using item10_reduced_energy_root

#check @item10_physical_energy_root
#print axioms physical_double_integral
#print axioms physical_form_eq
#print axioms item10_physical_energy_root
end HBL.V7.Original10Physical
