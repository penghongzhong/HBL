import HBL.V7.Original19PhysicalFamily
import HBL.V7.DirichletCartesianRayTest
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace HBL.V7.Item19
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Spherical HBL.V7.DirichletGreenOriginAC

private abbrev X := PhysicalRadialSpace3

/-- The Poisson right side of the original three-dimensional real linearization. -/
def realCorrectionPoisson (om : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  om*bubble ‖x‖ + 3*potential ‖x‖*u x +
    4*bubble ‖x‖^3*(hartreeKappa * ∫ y : X,
      physicalHartreeKernel (y-x)*(bubble ‖y‖^3*u y))

/-- The first variation against arbitrary compactly supported Cartesian tests. -/
def WeakCartesianCorrection (om : ℝ) (u : X → ℝ) : Prop :=
  ∀ Φ : X → ℝ, ContDiff ℝ 1 Φ → HasCompactSupport Φ →
    (∫ x : X, fderiv ℝ Φ x (gradient u x)) =
      ∫ x : X, realCorrectionPoisson om u x * Φ x

private theorem rep_locally (a : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    realRadialRepresentative a =ᶠ[𝓝 r] fun t => a t/t := by
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact Function.update_of_ne (ne_of_gt (show 0 < t from ht)) _ _

private theorem rep_deriv_locally (a : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (realRadialRepresentative a) =ᶠ[𝓝 r] deriv (fun t => a t/t) := by
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (rep_locally a ht).deriv_eq

private theorem corrected_gradient (a : ℝ → ℝ) (hd : Differentiable ℝ a)
    (x : X) (hx : x ≠ 0) :
    gradient (fun y : X => realRadialRepresentative a ‖y‖) x =
      ((‖x‖*deriv a ‖x‖-a ‖x‖)/‖x‖^2) • (‖x‖⁻¹ • x) := by
  let A := realRadialRepresentative a
  have hr := norm_pos_iff.mpr hx
  have hA := (div_radius_hasDerivAt a hr (hd ‖x‖)).congr_of_eventuallyEq (rep_locally a hr)
  let c := deriv A ‖x‖/‖x‖
  have he : InnerProductSpace.toDual ℝ X (c • x) = c • innerSL ℝ x := by
    ext v
    change inner ℝ (c • x) v = c*inner ℝ x v
    exact real_inner_smul_left _ _ _
  have hgrad : HasGradientAt (fun y : X => A ‖y‖) (c • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt,he]
    exact cartesian_radial_hasFDerivAt A x hx hA.differentiableAt
  change gradient (fun y : X => A ‖y‖) x = _
  rw [hgrad.gradient,smul_smul]
  congr 1
  change deriv (realRadialRepresentative a) ‖x‖ / ‖x‖ = _
  rw [hA.deriv]
  ring

private theorem corrected_laplacian (a : ℝ → ℝ) (hd : Differentiable ℝ a)
    (x : X) (hx : x ≠ 0) (hdd : DifferentiableAt ℝ (deriv a) ‖x‖) :
    Laplacian.laplacian (fun y : X => realRadialRepresentative a ‖y‖) x =
      deriv (deriv a) ‖x‖ / ‖x‖ := by
  have hr := norm_pos_iff.mpr hx
  have hdA (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (realRadialRepresentative a) t :=
    ((div_radius_hasDerivAt a ht (hd t)).congr_of_eventuallyEq (rep_locally a ht)).differentiableAt
  have hddA := ((div_radius_second_hasDerivAt a (fun t _ => hd t) hr hdd).congr_of_eventuallyEq
    (rep_deriv_locally a hr)).differentiableAt
  rw [cartesian_laplacian_radial _ hdA x hx hddA, ← radialLaplacian_div_radius a (fun t _ => hd t) hr hdd]
  unfold radialLaplacian
  rw [(rep_deriv_locally a hr).deriv_eq,(rep_locally a hr).deriv_eq]

/-- The actual Cartesian pointwise row and the origin-inclusive weak identity
hold for the same representative, with no radial restriction on the test. -/
theorem weak_cartesian_of_physical (a : ℝ → ℝ) (om : ℝ)
    (h0 : a 0 = 0) (hd : Differentiable ℝ a) (hc : Continuous (deriv a))
    (hac : ∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval (deriv a) 0 R)
    (hphys : ∀ᵐ x : X, cartesianRealOperator (fun y => realRadialRepresentative a ‖y‖) x =
      om*bubble ‖x‖) :
    WeakCartesianCorrection om (fun y => realRadialRepresentative a ‖y‖) := by
  let u := fun y : X => realRadialRepresentative a ‖y‖
  have hC1 : ContDiff ℝ 1 a := contDiff_one_iff_deriv.mpr ⟨hd,hc⟩
  have hdd : ∀ᵐ r ∂halfLineMeasure, DifferentiableAt ℝ (deriv a) r := by
    have hh : ∀ᵐ r : ℝ, ∀ n : ℕ, r ∈ uIcc 0 (n:ℝ) → DifferentiableAt ℝ (deriv a) r :=
      ae_all_iff.mpr (fun n => (hac n (Nat.cast_nonneg n)).ae_differentiableAt)
    filter_upwards [ae_mono (Measure.restrict_le_self (s := Ioi (0:ℝ))) hh,
      ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr hp
    obtain ⟨n,hn⟩ := exists_nat_ge r
    apply hr n
    rw [uIcc_of_le (Nat.cast_nonneg n)]
    exact ⟨le_of_lt (show 0 < r from hp),hn⟩
  have hx0 : ∀ᵐ x : X, x ≠ 0 := by simp [ae_iff]
  have hsrc : ∀ᵐ x : X, -(deriv (deriv a) ‖x‖ / ‖x‖) = realCorrectionPoisson om u x := by
    filter_upwards [hphys,ae_physical_radius hdd,hx0] with x hx hdx hn
    unfold cartesianRealOperator at hx
    rw [corrected_laplacian a hd x hn hdx] at hx
    unfold realCorrectionPoisson u
    linarith only [hx]
  intro Φ hΦ hs
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_ball (0:X)).mp hs.isCompact.isBounded
  let R := max B 0+1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right B 0]
  have hBR : B < R := by dsimp [R]; linarith [le_max_left B 0]
  have hsup : tsupport Φ ⊆ ball (0:X) R := Set.Subset.trans hB (ball_subset_ball hBR.le)
  have hend (w : S2) : Φ (R • (w:X)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hw
    have h := hsup hw
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR,norm_sphere_point,mul_one] at h
    exact (lt_irrefl R) h
  have hl := physical_ball_dirichlet_flux a R hR hC1 (hac R hR.le) h0 Φ hΦ hend
  calc
    (∫ x : X, fderiv ℝ Φ x (gradient u x)) =
        ∫ x in ball (0:X) R, fderiv ℝ Φ x (gradient u x) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp only [fderiv_of_notMem_tsupport ℝ (fun h => hx (hsup h)),
        ContinuousLinearMap.zero_apply]
    _ = ∫ x in ball (0:X) R, ((‖x‖ * deriv a ‖x‖ - a ‖x‖)/‖x‖^2) *
        (fderiv ℝ Φ x (‖x‖⁻¹ • x)) := by
      apply integral_congr_ae
      filter_upwards [ae_mono Measure.restrict_le_self hx0] with x hx
      rw [show gradient u x = _ from corrected_gradient a hd x hx,map_smul,smul_eq_mul]
    _ = -(∫ x in ball (0:X) R, (deriv (deriv a) ‖x‖/‖x‖) * Φ x) := hl
    _ = ∫ x in ball (0:X) R, realCorrectionPoisson om u x * Φ x := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_mono Measure.restrict_le_self hsrc] with x hx
      rw [← hx,neg_mul]
    _ = ∫ x : X, realCorrectionPoisson om u x * Φ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsup h)),mul_zero]

theorem original19_weak_cartesian_real_family
    (χ ζ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hz : ∀ r ≤ 1, χ r = 0) (hf : ∀ r ≥ 2, χ r = 1)
    (hζc : Continuous ζ) (hζs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonancePlus r ∂halfLineMeasure) ≠ 0)
    (σ : ℝ) (hlo : 3/2 < σ) (hhi : σ < 2) :
    ∃ (h₁ : ℝ → ℝ) (d₁ : ℝ), ∀ om : ℝ,
      let h := fun r => om*h₁ r
      let ell := realEll χ om
      let a := fun r => quadraticLogProfile χ om r + ell*(χ r*r) + h r
      let a₁ := fun r => quadraticLogProfile χ 1 r + realEll χ 1*(χ r*r) + h₁ r
      let A := realRadialRepresentative a
      ell = om*realEll χ 1 ∧ a = (fun r => om*a₁ r) ∧
      A = (fun r => om*realRadialRepresentative a₁ r) ∧
      ZeroSlopeDirichlet h ∧ InWeightedL2 (-σ) h ∧
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
      IntegrableOn (fun r => resonancePlus r*quadraticLogResidual χ om r) (Ioi 0) ∧
      ell = 2*(∫ r in Ioi (0:ℝ), resonancePlus r*quadraticLogResidual χ om r) ∧
      (∀ᵐ x : PhysicalRadialSpace3,
        Integrable (fun y : PhysicalRadialSpace3 => physicalHartreeKernel (y-x) *
          (bubble ‖y‖^3 * A ‖y‖)) volume ∧
        cartesianRealOperator (fun y => A ‖y‖) x = om*bubble ‖x‖) ∧
      WeakCartesianCorrection om (fun y => A ‖y‖) ∧
      ContinuousOn A (Ici 0) ∧
      Tendsto (fun r => r^2*deriv A r) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun r => a r-(-om/2*r^2+ell*r-5*om*Real.log r))
        atTop (𝓝 (om*d₁)) ∧
      Tendsto (fun r => r*(a r-(-om/2*r^2+ell*r-5*om*Real.log r+om*d₁)))
        atTop (𝓝 (hartreeKappa*om*Real.pi^3-9*ell/2)) := by
  obtain ⟨h₁,d₁,hs⟩ := original19_linear_real_family_with_origin χ ζ hχ hz hf hζc hζs hζ σ hlo hhi
  refine ⟨h₁,d₁,?_⟩
  intro om
  obtain ⟨⟨ha0,hd,hc,m,g,hm,hg,hD⟩,hE,ha,hA,hb,hw,hn,hi,hell,_,hRad,hCont,hFlux,hTail,hRef⟩ := hs om
  have h3 := normalized_cartesian_equation χ (fun r => om*h₁ r) hχ hz hf om
    (realEll χ om) σ hhi.le hb hw hCont hRad
  have hwk := weak_cartesian_of_physical _ om ha0 hd hc (by
    intro R hR
    rw [hD]
    exact (hm.contDiffOn.absolutelyContinuousOnInterval.add
      (green_deriv_AC_origin g hg R hR)).const_mul om) (h3.mono fun _ hh => hh.2)
  exact ⟨hE,ha,hA,hb,hw,hn,hi,hell,h3,hwk,hCont,hFlux,hTail,hRef⟩

#print axioms weak_cartesian_of_physical
#print axioms original19_weak_cartesian_real_family
end HBL.V7.Item19
