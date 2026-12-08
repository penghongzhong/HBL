import HBL.V7.DotItem19.Item19ExactWeightedQuadraticSource
import HBL.V7.DotItem19.Original19GeneralCutoffWeak
import HBL.V7.GlobalRealCorrectionScaling
import HBL.V7.Item19RadialReturn
import HBL.MonopoleProfileEquation
import HBL.V7.DirichletGreenSmoothModel

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.Item19
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Item16Reuse HBL.V7.GlobalRealCorrection HBL.V7.Item19RadialReturn

/-- The quadratic/logarithmic model uses exactly the manuscript forcing;
the actual integral row is integrable even though the model need not
belong to the weighted Hilbert input space. -/
private theorem quadratic_row (χ : ℝ → ℝ) (hc : ContDiff ℝ 2 χ)
    (hz : ∀ r ≤ 1, χ r = 0) (hf : ∀ r ≥ 2, χ r = 1)
    (ω r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t => hartreeKernel r t * quadraticLogProfile χ ω t) (Ioi 0) := by
  let b := quadraticLogProfile χ ω
  obtain ⟨M,hM,hb⟩ := quadraticLogProfile_p2_envelope χ hc hz hf ω
  have hi := (original16_signed_row_bound b
    (quadraticLogProfile_contDiff χ hc hz ω).continuous.measurable.aemeasurable
    M r hM hr hb).1
  convert hi.const_mul (8*Real.pi*hartreeKappa*bubble r^3) using 1
  funext t
  unfold hartreeKernel hartreeRadialLog b
  ring

/-- The real application of the original affine inverse: the cutoff,
source and normalization are the original ones. This root proves the
actual radial equation a.e. on positive radii and the constant tail;
Cartesian regularity and the refined cubic limit are separate remaining
obligations of the full original environment. -/
theorem original19_real_correction_radial
    (χ ζ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hz : ∀ r ≤ 1, χ r = 0) (hf : ∀ r ≥ 2, χ r = 1)
    (hζc : Continuous ζ) (hζs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonancePlus r ∂halfLineMeasure) ≠ 0)
    (σ ω : ℝ) (hσlo : 3/2 < σ) (hσhi : σ < 2) :
    let b := quadraticLogProfile χ ω
    let F₀ := quadraticLogResidual χ ω
    let ell := -channelPairing HartreeChannel.plus F₀ /
      channelLimit HartreeChannel.plus
    IntegrableOn (fun r => resonancePlus r*F₀ r) (Ioi 0) ∧
    ell = 2*(∫ r in Ioi (0:ℝ), resonancePlus r*F₀ r) ∧
    ∃ h : ℝ → ℝ, ZeroSlopeDirichlet h ∧ InWeightedL2 (-σ) h ∧
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
      let a := fun r => b r + ell*(χ r*r) + h r
      a 0 = 0 ∧
      (∀ᵐ r ∂halfLineMeasure, hPlusApply a r = ω*resonanceMinus r) ∧
      (∀ᵐ r ∂halfLineMeasure, radialRealOperator (fun t => a t/t) r = ω*bubble r) ∧
      ∃ d : ℝ, Tendsto (fun r => a r-(-ω/2*r^2+ell*r-5*ω*Real.log r))
        atTop (𝓝 d) := by
  dsimp only
  let b := quadraticLogProfile χ ω
  let F₀ := quadraticLogResidual χ ω
  let ell := -channelPairing HartreeChannel.plus F₀ / channelLimit HartreeChannel.plus
  let q : ℝ → ℝ := fun r => χ r*r
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hbc : ContDiff ℝ 2 b := quadraticLogProfile_contDiff χ hχ2 hz ω
  have hq : ContDiff ℝ ∞ q := hχ.mul contDiff_id
  have hq0 : q 0 = 0 := by simp [q]
  have hqD0 : deriv q 0 = 0 := by
    have he : q =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with r hr
      simp [q,hz r hr.le]
    rw [he.deriv_eq,deriv_const]
  have hqfar (r : ℝ) (hr : (2:ℝ)<r) : q r = r := by simp [q,hf r hr.le]
  have hF₀ := quadraticLog_source_original_inWeightedL2 χ hχ2 hz hf ω σ hσhi.le
  have hI : IntegrableOn (fun r => resonancePlus r*F₀ r) (Ioi 0) :=
    channel_data_pairing_integrableOn HartreeChannel.plus σ (by linarith) F₀ hF₀
  have hEll : ell = 2*(∫ r in Ioi (0:ℝ), resonancePlus r*F₀ r) := by
    unfold ell channelLimit channelPairing
    change -(∫ r in Ioi (0:ℝ), resonancePlus r*F₀ r) / (-(1/2)) = _
    ring
  let F : ℝ → ℝ := fun r => F₀ r-ell*hPlusApply q r
  have hAff := general_affine_corrected_source HartreeChannel.plus σ 2
    (by linarith) hσhi.le le_rfl q F₀ hq hq0 hqD0 hqfar hF₀ ell
  have hFw : InWeightedL2 σ F := hAff.1
  have hcharge : channelPairing HartreeChannel.plus F = 0 := hAff.2.mpr rfl
  obtain ⟨h,hbd,hh,_,hn,ht,_⟩ := plus_original_normalized_with_exact_tails
    σ hσlo hσhi.le F ζ hFw hcharge hζc hζs hζ
  let g : ℝ → ℝ := fun r => (9/(1+r^2)^2)*h r+nonlocalApply h r+F r
  obtain ⟨hi,hm⟩ := physical_source_integrable_and_first_moment σ hσlo g ht.1
  let k := physicalGreen g
  have hek (r : ℝ) (hr : 0 ≤ r) : h r = k r :=
    (ht.2.1 r hr).trans (physicalGreen_split g hi r hr).symm
  have hke : h =ᵐ[halfLineMeasure] k := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact hek r (le_of_lt hr)
  have hkn : (∫ r, ζ r*k r ∂halfLineMeasure) = 0 := by
    rw [← hn]
    apply integral_congr_ae
    exact hke.symm.mono fun r hr => congrArg (ζ r * ·) hr
  have hkw := physicalGreen_mem_weighted g hi hm σ (by linarith)
  have hkd := physicalGreen_zeroSlopeDirichlet g hi
  have hT (r : ℝ) : nonlocalApply h r = nonlocalApply k r := by
    unfold nonlocalApply
    apply integral_congr_ae
    exact hke.mono fun t ht => congrArg (hartreeKernel r t * ·) ht
  have hkEq : ∀ᵐ r ∂halfLineMeasure, hPlusApply k r = F r := by
    filter_upwards [physicalGreen_second_deriv g hi, hke] with r hd hr
    unfold hPlusApply
    rw [show deriv (deriv k) r = -g r from hd.deriv,neg_neg]
    unfold g potential
    rw [hr,hT r]
    ring
  let p := fun r => b r+ell*q r
  have hpC : ContDiff ℝ 2 p := hbc.add (contDiff_const.mul (hq.of_le (by simp)))
  have hqC : ContDiff ℝ 2 (fun r => ell*q r) := contDiff_const.mul (hq.of_le (by simp))
  have hbD := hbc.differentiable (by norm_num)
  have hbDD := (hbc.deriv' (n:=1) (by norm_num)).differentiable (by norm_num)
  have hqD := hqC.differentiable (by norm_num)
  have hqDD := (hqC.deriv' (n:=1) (by norm_num)).differentiable (by norm_num)
  have hpD := hpC.differentiable (by norm_num)
  have hpDD := (hpC.deriv' (n:=1) (by norm_num)).differentiable (by norm_num)
  have hqLp := general_affine_conjugate_memLp q hq.continuous 2 le_rfl hqfar
  have hpRow (r : ℝ) (hr : 0 < r) :
      IntegrableOn (fun t => hartreeKernel r t*p t) (Ioi 0) := by
    have hbRow := quadratic_row χ hχ2 hz hf ω r hr
    have hqRow := nonlocalApply_integrable_of_weighted_memLp q hqLp hr.le
    convert hbRow.add (hqRow.const_mul ell) using 1
    funext t
    unfold p
    simp only [Pi.add_apply]
    ring
  have hpEq (r : ℝ) (hr : 0 < r) :
      hPlusApply p r = hPlusApply b r + ell*hPlusApply q r := by
    have hbRow := quadratic_row χ hχ2 hz hf ω r hr
    have hqRow : IntegrableOn (fun t => hartreeKernel r t*(ell*q t)) (Ioi 0) := by
      convert (nonlocalApply_integrable_of_weighted_memLp q hqLp hr.le).const_mul ell using 1
      funext t
      ring
    change hPlusApply (fun r => b r+ell*q r) r = _
    rw [hPlus_add_positive b (fun t => ell*q t) hr
      (fun t _ => hbD t) (fun t _ => hqD t) (hbDD r) (hqDD r) hbRow hqRow,
      hPlus_const_mul]
  have hkLp : MemLp (fun r => weightedGreenDecay r*k r) 2 halfLineMeasure :=
    dress_memLp σ hσhi.le k hkw
  let a := fun r => p r+k r
  have haD (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ a r :=
    (hpD r).add (physicalGreen_hasDerivAt g hi r).differentiableAt
  have haEq : ∀ᵐ r ∂halfLineMeasure, hPlusApply a r = ω*resonanceMinus r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,
      physicalGreen_second_deriv g hi,hkEq] with r hr hd he
    change hPlusApply (fun r => p r+k r) r = _
    rw [hPlus_add_positive p k hr (fun t _ => hpD t)
      (fun t _ => (physicalGreen_hasDerivAt g hi t).differentiableAt)
      (hpDD r) hd.differentiableAt (hpRow r hr)
      (nonlocalApply_integrable_of_weighted_memLp k hkLp hr.le),hpEq r hr,he]
    unfold F F₀ quadraticLogResidual
    ring
  have haRad : ∀ᵐ r ∂halfLineMeasure,
      radialRealOperator (fun t => a t/t) r = ω*bubble r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,
      physicalGreen_second_deriv g hi,haEq] with r hr hd he
    have hde : deriv a =ᶠ[𝓝 r] fun t => deriv p t+deriv k t := by
      filter_upwards with t
      exact ((hpD t).hasDerivAt.add (physicalGreen_hasDerivAt g hi t)).deriv
    have haDD := (((hpDD r).hasDerivAt.add hd).congr_of_eventuallyEq hde).differentiableAt
    rw [radial_real_operator_conjugacy a haD hr haDD,he,resonanceMinus_def]
    field_simp [ne_of_gt hr]
  refine ⟨hI,hEll,k,hkd,hkw,hkn,?_,haEq,haRad,?_⟩
  · simp [b,quadraticLogProfile,hz 0 (by norm_num),physicalGreen_zero]
  · refine ⟨∫ t, t*g t ∂halfLineMeasure,?_⟩
    apply (physicalGreen_tendsto_moment g hi hm).congr'
    filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
    simp only [a,p,b,quadraticLogProfile,quadraticLogBare,q,hf r hr,one_mul]
    ring

#check @original19_real_correction_radial
#print axioms original19_real_correction_radial
end HBL.V7.Item19
