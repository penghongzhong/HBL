import HBL.V7.ExplicitAngularKernel
import HBL.PhysicalNonlocalForm
import HBL.RadialHartreeBubbleExact
import HBL.V7.DotItem19.Item19ExactWeightedQuadraticSource
import HBL.V7.DotItem19.Original19GeneralCutoffWeak
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Pointwise Topology RealInnerProductSpace ContDiff
namespace HBL.V7.Item19PhysicalRieszRow
open HBL.V7.Spherical HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private abbrev X := E3
private abbrev Ray := Ioi (0 : ℝ)
private abbrev P := S2 × Ray
private abbrev mu : Measure X := volume

private theorem ray_ae_ne (r : ℝ) :
    ∀ᵐ t : Ray ∂Measure.volumeIoiPow 2, (t : ℝ) ≠ r := by
  rw [ae_iff]
  apply withDensity_absolutelyContinuous _ _
  rw [comap_subtype_coe_apply measurableSet_Ioi]
  apply measure_mono_null _ (measure_singleton r)
  rintro z ⟨t,ht,rfl⟩
  simpa using ht

private theorem angular_row_integrable {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hne : r ≠ t) : Integrable (pointKernel axis r t) surface := by
  have hn (w : S2) : ‖r • axis-t • (w : X)‖ ≠ 0 := by
    intro hz
    have he := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp hz))
    simp only [norm_smul, axis_norm, norm_sphere_point, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_pos ht, mul_one] at he
    exact hne he
  have hc : Continuous (fun w : S2 => ‖r • axis-t • (w : X)‖) := by fun_prop
  have hK : Continuous (pointKernel axis r t) := (hc.inv₀ hn).pow 2
  exact (integrableOn_univ.mp (hK.continuousOn.integrableOn_compact isCompact_univ))

private theorem angular_abs (r t : ℝ) (b : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hne : r ≠ t) :
    (∫ w : S2, ‖pointKernel axis r t w*b‖ ∂surface) =
      (2*Real.pi/(r*t))*hartreeRadialLog r t*|b| := by
  have he (w : S2) : ‖pointKernel axis r t w*b‖ = pointKernel axis r t w*|b| := by
    have hn : 0 ≤ pointKernel axis r t w := sq_nonneg _
    rw [norm_mul,Real.norm_of_nonneg hn,Real.norm_eq_abs]
  simp_rw [he]
  rw [integral_mul_const]
  change angularIntegral axis r t * |b| = _
  rw [explicit_angular_kernel r t hr ht hne]
  rfl

/-- Every measurable radial density with an absolutely integrable reduced
Riesz row admits the genuine Cartesian convolution at each nonzero point
on that shell. No compact support, global L¹, or finite energy is required. -/
theorem physical_riesz_row (x : X) (hx : x ≠ 0) (g : ℝ → ℝ) (hg : Measurable g)
    (hrow : IntegrableOn (fun t => t*hartreeRadialLog ‖x‖ t*g t) (Ioi (0 : ℝ))) :
    Integrable (fun y : X => physicalHartreeKernel (y-x)*g ‖y‖) mu ∧
    hartreeKappa*(∫ y : X, physicalHartreeKernel (y-x)*g ‖y‖) =
      radialHartreePotential g ‖x‖ := by
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let G : P → ℝ := fun p => pointKernel axis r (p.2 : ℝ) p.1 * g (p.2 : ℝ)
  have hGm : Measurable G := by
    unfold G pointKernel
    exact (by fun_prop : Measurable (fun p : P =>
      ‖r • axis-(p.2 : ℝ) • (p.1 : X)‖⁻¹ ^ 2)).mul
        (hg.comp (measurable_subtype_coe.comp measurable_snd))
  have hG : Integrable G (surface.prod (Measure.volumeIoiPow 2)) := by
    apply (integrable_prod_iff' hGm.aestronglyMeasurable).2
    constructor
    · filter_upwards [ray_ae_ne r] with t ht
      change Integrable (fun w : S2 => pointKernel axis r t w * g t) surface
      exact (angular_row_integrable hr t.property ht.symm).mul_const (g t)
    · let L : ℝ → ℝ := fun t => (2*Real.pi/(r*t))*hartreeRadialLog r t*|g t|
      have hL : IntegrableOn (fun t => t^2*L t) (Ioi (0:ℝ)) := by
        apply (hrow.norm.const_mul (2*Real.pi/r)).congr
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        change (2*Real.pi/r)*‖t*hartreeRadialLog r t*g t‖ = t^2*L t
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
          (mul_nonneg ht'.le (hartreeRadialLog_nonneg r t hr ht'))]
        unfold L
        field_simp [hr.ne',ht'.ne']
        <;> ring
      have hR : Integrable (fun t : Ray => L (t : ℝ)) (Measure.volumeIoiPow 2) := by
        unfold Measure.volumeIoiPow
        rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        have h := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hL
        apply h.congr
        filter_upwards with t
        simp [ENNReal.toReal_ofReal (sq_nonneg (t : ℝ)),smul_eq_mul]
      apply hR.congr
      filter_upwards [ray_ae_ne r] with t ht
      exact (angular_abs r t (g t) hr t.property ht.symm).symm
  let z : X := r • axis
  let F : X → ℝ := fun y => physicalHartreeKernel (y-z)*g ‖y‖
  have hFrow (s : Ray) (w : S2) : F ((s : ℝ) • (w : X)) = G (w,s) := by
    dsimp [F,G,z,physicalHartreeKernel,pointKernel]
    rw [norm_smul,norm_sphere_point,Real.norm_eq_abs,abs_of_pos s.property,mul_one,
      norm_sub_rev,inv_pow]
  let H := homeomorphUnitSphereProd X
  have hd : Module.finrank ℝ X - 1 = 2 := by simp [X,E3]
  have hp : MeasurePreserving H (mu.comap Subtype.val)
      (surface.prod (Measure.volumeIoiPow 2)) := by
    simpa only [H,surface,hd] using mu.measurePreserving_homeomorphUnitSphereProd
  have hcomp : (fun u : ({0}ᶜ : Set X) => G (H u)) =
      (fun u : ({0}ᶜ : Set X) => F (u : X)) := by
    funext u
    rw [← hFrow (H u).2 (H u).1]
    change F ((H.symm (H u) : ({0}ᶜ : Set X)) : X) = F (u : X)
    rw [H.symm_apply_apply]
  have hF : Integrable F mu := by
    have h := (hp.integrable_comp_emb H.measurableEmbedding).mpr hG
    change Integrable (fun u => G (H u)) _ at h
    rw [hcomp] at h
    have h' : IntegrableOn F ({0}ᶜ : Set X) mu :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:X)).compl).mpr h
    simpa only [IntegrableOn,restrict_compl_singleton] using h'
  let R : X ≃ₗᵢ[ℝ] X := (Submodule.span ℝ {x-z})ᗮ.reflection
  have hz : ‖x‖ = ‖z‖ := by simp [z,r,norm_smul,axis_norm]
  have hRx : R x = z := Submodule.reflection_sub hz
  have he : (fun y : X => F (R y)) = fun y : X => physicalHartreeKernel (y-x)*g ‖y‖ := by
    funext y
    dsimp [F,physicalHartreeKernel]
    rw [← hRx,← map_sub,R.norm_map,R.norm_map]
  have hR := R.measurePreserving
  have hi := (hR.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mpr hF
  change Integrable (fun y => F (R y)) _ at hi
  rw [he] at hi
  refine ⟨hi,?_⟩
  have hphys : (∫ y : X, physicalHartreeKernel (y-x)*g ‖y‖) =
      ∫ p : P, G p ∂surface.prod (Measure.volumeIoiPow 2) := by
    calc
      _ = ∫ y, F y ∂mu := by rw [← hR.integral_comp R.toHomeomorph.measurableEmbedding F,he]
      _ = ∫ u : ({0}ᶜ : Set X), F (u : X) ∂mu.comap Subtype.val := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl F,restrict_compl_singleton]
      _ = _ := by rw [← hp.integral_comp H.measurableEmbedding G,hcomp]
  rw [hphys,integral_prod_symm G hG]
  let L : ℝ → ℝ := fun t => (2*Real.pi/(r*t))*hartreeRadialLog r t*g t
  have hav : (∫ t : Ray, (∫ w : S2, G (w,t) ∂surface) ∂Measure.volumeIoiPow 2) =
      ∫ t : Ray, L t ∂Measure.volumeIoiPow 2 := by
    apply integral_congr_ae
    filter_upwards [ray_ae_ne r] with t ht
    change (∫ w : S2, pointKernel axis r t w*g t ∂surface) = L t
    rw [integral_mul_const]
    change angularIntegral axis r t * g t = L t
    rw [explicit_angular_kernel r t hr t.property ht.symm]
    rfl
  rw [hav]
  have hpolar : (∫ t : Ray, L t ∂Measure.volumeIoiPow 2) =
      (2*Real.pi/r)*(∫ t in Ioi (0:ℝ), t*hartreeRadialLog r t*g t) := by
    simp only [Measure.volumeIoiPow,ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,
      integral_subtype_comap measurableSet_Ioi (fun t => Real.toNNReal (t^2) • L t),
      ← integral_const_mul]
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      dsimp only
      rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg t),smul_eq_mul]
      dsimp only [L]
      field_simp [hr.ne',ht'.ne']
      <;> ring
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  rw [hpolar]
  change hartreeKappa * ((2*Real.pi/r)*_) = (2*Real.pi*hartreeKappa/r)*_
  ring

/-- Transfer a row estimate already proved for the conjugated Hartree
kernel to its actual physical density; the value assigned at radius zero
does not enter either integral. -/
theorem physical_correction_row (x : X) (hx : x ≠ 0) (a A : ℝ → ℝ)
    (hA : Measurable A) (hrep : ∀ t > 0, A t = a t/t)
    (hrow : IntegrableOn (fun t => hartreeKernel ‖x‖ t*a t) (Ioi (0:ℝ))) :
    Integrable (fun y : X => physicalHartreeKernel (y-x)*(bubble ‖y‖^3*A ‖y‖)) mu ∧
    hartreeKappa*(∫ y : X, physicalHartreeKernel (y-x)*(bubble ‖y‖^3*A ‖y‖)) =
      radialHartreePotential (fun t => bubble t^3*A t) ‖x‖ := by
  let c := 8*Real.pi*hartreeKappa*bubble ‖x‖^3
  have hc : c ≠ 0 := by unfold c hartreeKappa bubble; positivity
  apply physical_riesz_row x hx _ ((bubble_contDiff_infty.continuous.measurable.pow_const 3).mul hA)
  apply (hrow.const_mul c⁻¹).congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  change c⁻¹*(hartreeKernel ‖x‖ t*a t) = t*hartreeRadialLog ‖x‖ t*(bubble t^3*A t)
  rw [hrep t ht']
  change c⁻¹*(c*bubble t^3*Real.log ((‖x‖+t)/|‖x‖-t|)*a t) =
    t*Real.log ((‖x‖+t)/|‖x‖-t|)*(bubble t^3*(a t/t))
  field_simp [hc,ht'.ne']
  <;> ring

/-- The local Hartree coefficient, computed using the Cartesian density. -/
theorem physical_bubble_four_row (x : X) (hx : x ≠ 0) :
    Integrable (fun y : X => physicalHartreeKernel (y-x)*bubble ‖y‖^4) mu ∧
    hartreeKappa*(∫ y : X, physicalHartreeKernel (y-x)*bubble ‖y‖^4) =
      3*bubble ‖x‖^2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨hi,he⟩ := physical_riesz_row x hx (fun t => bubble t^4)
    (bubble_contDiff_infty.continuous.measurable.pow_const 4)
    (radialHartreeBubble_four_integrable hr)
  exact ⟨hi,he.trans (radialHartreePotential_bubble_four hr)⟩

open HBL.V7.Item19 HBL.V7.Item16Reuse HBL.L2Kernel

private theorem quadratic_row (χ : ℝ → ℝ) (hc : ContDiff ℝ 2 χ)
    (hz : ∀ r ≤ 1, χ r = 0) (hf : ∀ r ≥ 2, χ r = 1)
    (om r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t => hartreeKernel r t * quadraticLogProfile χ om t) (Ioi 0) := by
  let b := quadraticLogProfile χ om
  obtain ⟨M,hM,hb⟩ := quadraticLogProfile_p2_envelope χ hc hz hf om
  have hi := (original16_signed_row_bound b
    (quadraticLogProfile_contDiff χ hc hz om).continuous.measurable.aemeasurable
    M r hM hr hb).1
  have he : (fun t => hartreeKernel r t * quadraticLogProfile χ om t) =
      (fun t => (8*Real.pi*hartreeKappa*bubble r^3) *
        (bubble t^3*b t*hartreeRadialLog r t)) := by
    funext t
    unfold hartreeKernel hartreeRadialLog b
    ring
  rw [he]
  exact hi.const_mul _

theorem normalized_quadratic_profile_row
    (χ h : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hz : ∀ r ≤ 1, χ r = 0) (hf : ∀ r ≥ 2, χ r = 1)
    (om ell σ : ℝ) (hs : σ ≤ 2) (hh : InWeightedL2 (-σ) h)
    (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t => hartreeKernel r t*
      (quadraticLogProfile χ om t + ell*(χ t*t) + h t)) (Ioi (0:ℝ)) := by
  let q := fun t : ℝ => χ t*t
  have hq : ContDiff ℝ ∞ q := hχ.mul contDiff_id
  have hqfar (t : ℝ) (ht : 2 < t) : q t = t := by simp [q,hf t ht.le]
  have hqLp := general_affine_conjugate_memLp q hq.continuous 2 le_rfl hqfar
  have hb := quadratic_row χ (hχ.of_le (by simp)) hz hf om r hr
  have hqRow := nonlocalApply_integrable_of_weighted_memLp q hqLp hr.le
  have hhRow := nonlocalApply_integrable_of_weighted_memLp h (dress_memLp σ hs h hh) hr.le
  apply ((hb.add (hqRow.const_mul ell)).add hhRow).congr
  filter_upwards with t
  change hartreeKernel r t*quadraticLogProfile χ om t+ell*(hartreeKernel r t*q t)+
    hartreeKernel r t*h t = hartreeKernel r t*(quadraticLogProfile χ om t+ell*q t+h t)
  ring


/-- Genuine convolution for the normalized quadratic/logarithmic model,
affine direction, and arbitrary weighted correction on the same shell. -/
theorem normalized_quadratic_cartesian_row
    (χ h A : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hz : ∀ r ≤ 1, χ r = 0) (hf : ∀ r ≥ 2, χ r = 1)
    (om ell σ : ℝ) (hs : σ ≤ 2) (hh : InWeightedL2 (-σ) h)
    (hA : ContinuousOn A (Ici 0))
    (hrep : ∀ t > 0, A t = (quadraticLogProfile χ om t + ell*(χ t*t) + h t)/t)
    (x : X) (hx : x ≠ 0) :
    Integrable (fun y : X => physicalHartreeKernel (y-x)*(bubble ‖y‖^3*A ‖y‖)) mu ∧
    hartreeKappa*(∫ y : X, physicalHartreeKernel (y-x)*(bubble ‖y‖^3*A ‖y‖)) =
      radialHartreePotential (fun t => bubble t^3*A t) ‖x‖ := by
  let a := fun t => quadraticLogProfile χ om t + ell*(χ t*t) + h t
  let B := fun t : ℝ => A (max 0 t)
  have hB : Continuous B := hA.comp_continuous (continuous_const.max continuous_id)
    (fun t => le_max_left 0 t)
  have he (t : ℝ) (ht : 0 ≤ t) : B t = A t := by simp only [B,max_eq_right ht]
  have hBrep (t : ℝ) (ht : 0 < t) : B t = a t/t := (he t ht.le).trans (hrep t ht)
  have hrow := normalized_quadratic_profile_row χ h hχ hz hf om ell σ hs hh
    ‖x‖ (norm_pos_iff.mpr hx)
  obtain ⟨hi,hr⟩ := physical_correction_row x hx a B hB.measurable hBrep hrow
  have hfun : (fun y : X => physicalHartreeKernel (y-x)*(bubble ‖y‖^3*B ‖y‖)) =
      (fun y : X => physicalHartreeKernel (y-x)*(bubble ‖y‖^3*A ‖y‖)) := by
    funext y
    rw [he ‖y‖ (norm_nonneg y)]
  have hpot : radialHartreePotential (fun t => bubble t^3*B t) ‖x‖ =
      radialHartreePotential (fun t => bubble t^3*A t) ‖x‖ := by
    unfold radialHartreePotential
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [he t (le_of_lt ht)]
  rw [hfun] at hi
  rw [hfun,hpot] at hr
  exact ⟨hi,hr⟩

#print axioms physical_riesz_row
#print axioms physical_correction_row
#print axioms physical_bubble_four_row
#print axioms normalized_quadratic_profile_row
#print axioms normalized_quadratic_cartesian_row
end HBL.V7.Item19PhysicalRieszRow
