import HBL.V7.DotItem19.Original19RealCorrection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Piecewise

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.Item19
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.GlobalRealCorrection HBL.V7.Item19RadialReturn

/-- Origin value of the physical correction, rather than total division by zero. -/
def realRadialRepresentative (a : ℝ → ℝ) : ℝ → ℝ :=
  Function.update (fun r => a r/r) 0 (deriv a 0)

private theorem radial_rep_eq (a : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    realRadialRepresentative a r = a r/r :=
  Function.update_of_ne hr.ne' _ _

private theorem radial_rep_eventually (a : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    realRadialRepresentative a =ᶠ[𝓝 r] fun x => a x/x := by
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact radial_rep_eq a hx

/-- The very same reconstructed profile has a removable origin and
vanishing scalar flux, without assuming an independent boundary datum. -/
theorem real_radial_origin_control (a : ℝ → ℝ) (h0 : a 0 = 0)
    (hd : Differentiable ℝ a) (hc : Continuous (deriv a)) :
    ContinuousOn (realRadialRepresentative a) (Ici 0) ∧
    Tendsto (fun r => r^2*deriv (realRadialRepresentative a) r)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hDer : HasDerivWithinAt a (deriv a 0) (Ici 0) 0 :=
    (hd 0).hasDerivAt.hasDerivWithinAt
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hDer
  rw [Ici_sdiff_left] at hs
  have hlim : Tendsto (fun r => a r/r) (𝓝[>] (0:ℝ)) (𝓝 (deriv a 0)) := by
    apply hs.congr'
    filter_upwards with r
    simp only [slope_def_field, h0, sub_zero]
  constructor
  · rw [realRadialRepresentative, continuousOn_update_iff, Ici_sdiff_left]
    refine ⟨?_, fun _ => hlim⟩
    intro r hr
    exact (div_radius_hasDerivAt a hr (hd r)).continuousAt.continuousWithinAt
  · have hx : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      nhdsWithin_le_nhds
    have hy : Tendsto (deriv a) (𝓝[>] (0:ℝ)) (𝓝 (deriv a 0)) :=
      (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [h0] using (hd.continuous.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hf : Tendsto (fun r => deriv a r*r-a r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero,sub_zero] using (hy.mul hx).sub ha
    apply hf.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [(radial_rep_eventually a hr).deriv_eq,(div_radius_hasDerivAt a hr (hd r)).deriv]
    have hr0 : 0 < r := hr
    field_simp [hr0.ne']

private theorem quadratic_profile_scale (χ : ℝ → ℝ) (om : ℝ) :
    quadraticLogProfile χ om = fun r => om*quadraticLogProfile χ 1 r := by
  funext r
  unfold quadraticLogProfile quadraticLogBare
  ring

private theorem quadratic_residual_scale (χ : ℝ → ℝ) (om : ℝ) :
    quadraticLogResidual χ om = fun r => om*quadraticLogResidual χ 1 r := by
  funext r
  unfold quadraticLogResidual
  rw [quadratic_profile_scale χ om,hPlus_const_mul]
  ring

def realEll (χ : ℝ → ℝ) (om : ℝ) : ℝ :=
  -channelPairing HartreeChannel.plus (quadraticLogResidual χ om) /
    channelLimit HartreeChannel.plus

theorem realEll_scale (χ : ℝ → ℝ) (om : ℝ) : realEll χ om = om*realEll χ 1 := by
  unfold realEll channelPairing
  rw [quadratic_residual_scale χ om]
  have he : (fun r => channelResonance HartreeChannel.plus r *
      (om*quadraticLogResidual χ 1 r)) =
      (fun r => om*(channelResonance HartreeChannel.plus r*quadraticLogResidual χ 1 r)) := by
    funext r
    ring
  rw [he,integral_const_mul]
  ring

private theorem zeroSlope_scale (h : ℝ → ℝ) (hb : ZeroSlopeDirichlet h) (om : ℝ) :
    ZeroSlopeDirichlet (fun r => om*h r) := by
  have he : deriv (fun r => om*h r) = fun r => om*deriv h r := by
    funext r
    rw [deriv_const_mul_field]
  refine ⟨(differentiable_const om : Differentiable ℝ (fun _ : ℝ => om)).differentiableOn.mul hb.diff,continuousWithinAt_const.mul hb.cont0,
    by simp [hb.val0],?_,?_⟩
  · intro a b ha hab
    rw [he]
    exact (hb.derivAC a b ha hab).const_mul om
  · rw [he]
    simpa only [mul_zero] using hb.slope.const_mul om

private theorem radial_potential_scale (f : ℝ → ℝ) (om r : ℝ) :
    radialHartreePotential (fun t => om*f t) r = om*radialHartreePotential f r := by
  unfold radialHartreePotential
  have he : (fun t => t*hartreeRadialLog r t*(om*f t)) =
      (fun t => om*(t*hartreeRadialLog r t*f t)) := by
    funext t
    ring
  rw [he,integral_const_mul]
  ring

private theorem radial_operator_scale (f : ℝ → ℝ) (om r : ℝ) :
    radialRealOperator (fun t => om*f t) r = om*radialRealOperator f r := by
  have he : (fun t => bubble t^3*(om*f t)) = fun t => om*(bubble t^3*f t) := by
    funext t
    ring
  unfold radialRealOperator radialLaplacian
  rw [deriv_const_mul_field',deriv_const_mul_field,he,radial_potential_scale]
  ring

private theorem radial_rep_scale (a : ℝ → ℝ) (om : ℝ) :
    realRadialRepresentative (fun r => om*a r) = fun r => om*realRadialRepresentative a r := by
  funext r
  by_cases hr : r = 0
  · subst r
    simp only [realRadialRepresentative,Function.update_self]
    rw [deriv_const_mul_field]
  · simp only [realRadialRepresentative,Function.update_of_ne hr]
    ring

private theorem radial_operator_rep (a : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialRealOperator (realRadialRepresentative a) r =
      radialRealOperator (fun t => a t/t) r := by
  have he := radial_rep_eventually a hr
  have hd : deriv (realRadialRepresentative a) =ᶠ[𝓝 r] deriv (fun t => a t/t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (radial_rep_eventually a ht).deriv_eq
  have hp : radialHartreePotential (fun t => bubble t^3*realRadialRepresentative a t) r =
      radialHartreePotential (fun t => bubble t^3*(a t/t)) r := by
    unfold radialHartreePotential
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [radial_rep_eq a ht]
  unfold radialRealOperator radialLaplacian
  rw [he.deriv_eq,hd.deriv_eq,radial_rep_eq a hr,hp]

/-- A single unit correction gives the simultaneous linear family of
normalized actual real-channel corrections, including the corrected
origin value and refined tail of each member. Full Cartesian regularity
beyond the continuous origin and zero scalar flux is still separate. -/
theorem original19_linear_real_family_with_origin
    (χ ζ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hz : ∀ r ≤ 1, χ r = 0) (hf : ∀ r ≥ 2, χ r = 1)
    (hζc : Continuous ζ) (hζs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonancePlus r ∂halfLineMeasure) ≠ 0)
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ < 2) :
    ∃ (h₁ : ℝ → ℝ) (d₁ : ℝ), ∀ om : ℝ,
      let h := fun r => om*h₁ r
      let ell := realEll χ om
      let a := fun r => quadraticLogProfile χ om r + ell*(χ r*r) + h r
      let a₁ := fun r => quadraticLogProfile χ 1 r + realEll χ 1*(χ r*r) + h₁ r
      let A := realRadialRepresentative a
      (a 0 = 0 ∧ Differentiable ℝ a ∧ Continuous (deriv a) ∧
        ∃ m g : ℝ → ℝ, ContDiff ℝ 1 m ∧ Integrable g halfLineMeasure ∧
          deriv a = fun r => om*(m r + deriv (halfLineMinGreen g) r)) ∧
      ell = om*realEll χ 1 ∧
      a = (fun r => om*a₁ r) ∧
      A = (fun r => om*realRadialRepresentative a₁ r) ∧
      ZeroSlopeDirichlet h ∧ InWeightedL2 (-σ) h ∧
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
      IntegrableOn (fun r => resonancePlus r*quadraticLogResidual χ om r) (Ioi 0) ∧
      ell = 2*(∫ r in Ioi (0:ℝ), resonancePlus r*quadraticLogResidual χ om r) ∧
      (∀ᵐ r ∂halfLineMeasure, hPlusApply a r = om*resonanceMinus r) ∧
      (∀ᵐ r ∂halfLineMeasure, radialRealOperator A r = om*bubble r) ∧
      ContinuousOn A (Ici 0) ∧
      Tendsto (fun r => r^2*deriv A r) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun r => a r-(-om/2*r^2+ell*r-5*om*Real.log r))
        atTop (𝓝 (om*d₁)) ∧
      Tendsto (fun r => r*(a r-(-om/2*r^2+ell*r-5*om*Real.log r+om*d₁)))
        atTop (𝓝 (hartreeKappa*om*Real.pi^3-9*ell/2)) := by
  have hu := original19_real_correction_radial_with_origin χ ζ hχ hz hf hζc hζs hζ σ 1 hσlo hσhi
  dsimp only at hu
  obtain ⟨hI,hEll,h₁,hb,hw,hn,hdecomp,ha0,he,hRad,hd,hc,d₁,ht,hFine⟩ := hu
  let a₁ := fun r => quadraticLogProfile χ 1 r+realEll χ 1*(χ r*r)+h₁ r
  refine ⟨h₁,d₁,?_⟩
  intro om
  dsimp only
  let h := fun r => om*h₁ r
  let ell := realEll χ om
  let a := fun r => quadraticLogProfile χ om r+ell*(χ r*r)+h r
  let A := realRadialRepresentative a
  have hell : ell = om*realEll χ 1 := realEll_scale χ om
  have ha : a = fun r => om*a₁ r := by
    funext r
    unfold a a₁ h
    rw [quadratic_profile_scale χ om,hell]
    ring
  have hA : A = fun r => om*realRadialRepresentative a₁ r := by
    unfold A
    rw [ha,radial_rep_scale]
  have hhw : InWeightedL2 (-σ) h := by
    unfold InWeightedL2 at hw ⊢
    convert hw.const_mul om using 1
    funext r
    unfold h
    ring
  have hhn : (∫ r, ζ r*h r ∂halfLineMeasure) = 0 := by
    have hh : (fun r => ζ r*h r) = fun r => om*(ζ r*h₁ r) := by
      funext r
      unfold h
      ring
    rw [hh,integral_const_mul,hn,mul_zero]
  have hDensity : (fun r => resonancePlus r*quadraticLogResidual χ om r) =
      (fun r => om*(resonancePlus r*quadraticLogResidual χ 1 r)) := by
    rw [quadratic_residual_scale χ om]
    funext r
    ring
  have hi : IntegrableOn (fun r => resonancePlus r*quadraticLogResidual χ om r) (Ioi 0) := by
    rw [hDensity]
    exact hI.const_mul om
  have hEll' : ell = 2*(∫ r in Ioi (0:ℝ), resonancePlus r*quadraticLogResidual χ om r) := by
    rw [hell,hDensity,integral_const_mul]
    change realEll χ 1 = _ at hEll
    rw [hEll]
    ring
  have haEq : ∀ᵐ r ∂halfLineMeasure, hPlusApply a r = om*resonanceMinus r := by
    filter_upwards [he] with r hr
    rw [ha,hPlus_const_mul]
    change hPlusApply a₁ r = 1*resonanceMinus r at hr
    rw [hr,one_mul]
  have hAEq : ∀ᵐ r ∂halfLineMeasure, radialRealOperator A r = om*bubble r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,hRad] with r hr hrr
    rw [hA,radial_operator_scale,radial_operator_rep a₁ hr]
    change radialRealOperator (fun t => a₁ t/t) r = 1*bubble r at hrr
    rw [hrr,one_mul]
  have hda : Differentiable ℝ a := by
    rw [ha]
    exact (differentiable_const om).mul hd
  have hca : Continuous (deriv a) := by
    rw [ha]
    have heq : deriv (fun r => om*a₁ r) = fun r => om*deriv a₁ r := by
      funext r
      rw [deriv_const_mul_field]
    rw [heq]
    exact continuous_const.mul hc
  have haZ : a 0 = 0 := by
    rw [ha]
    change a₁ 0 = 0 at ha0
    change om * a₁ 0 = 0
    rw [ha0,mul_zero]
  obtain ⟨hcont,hflux⟩ := real_radial_origin_control a haZ hda hca
  obtain ⟨m,g,hm,hg,hmg⟩ := hdecomp
  change deriv a₁ = fun r => m r + deriv (halfLineMinGreen g) r at hmg
  have hDa : deriv a = fun r => om*(m r + deriv (halfLineMinGreen g) r) := by
    funext r
    rw [ha,deriv_const_mul_field,hmg]
  refine ⟨⟨haZ,hda,hca,m,g,hm,hg,hDa⟩,hell,ha,hA,zeroSlope_scale h₁ hb om,hhw,hhn,hi,hEll',haEq,hAEq,hcont,hflux,?_,?_⟩
  · have h := ht.const_mul om
    apply h.congr'
    filter_upwards with r
    change om*(a₁ r-(-(1:ℝ)/2*r^2+realEll χ 1*r-5*1*Real.log r)) =
      a r-(-om/2*r^2+ell*r-5*om*Real.log r)
    rw [ha,hell]
    ring
  · have h := hFine.const_mul om
    have ht' : Tendsto (fun r => om*(r*(a₁ r-(-(1:ℝ)/2*r^2+
        realEll χ 1*r-5*1*Real.log r+d₁)))) atTop
        (𝓝 (hartreeKappa*om*Real.pi^3-9*ell/2)) := by
      have hv : hartreeKappa*om*Real.pi^3-9*ell/2 =
          om*(hartreeKappa*1*Real.pi^3-9*realEll χ 1/2) := by
        rw [hell]
        ring
      rw [hv]
      exact h
    apply ht'.congr'
    filter_upwards with r
    change om*(r*(a₁ r-(-(1:ℝ)/2*r^2+realEll χ 1*r-5*1*Real.log r+d₁))) =
      r*(a r-(-om/2*r^2+ell*r-5*om*Real.log r+om*d₁))
    rw [ha,hell]
    ring

theorem original19_linear_real_family
    (χ ζ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hz : ∀ r ≤ 1, χ r = 0) (hf : ∀ r ≥ 2, χ r = 1)
    (hζc : Continuous ζ) (hζs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonancePlus r ∂halfLineMeasure) ≠ 0)
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ < 2) :
    ∃ (h₁ : ℝ → ℝ) (d₁ : ℝ), ∀ om : ℝ,
      let h := fun r => om*h₁ r
      let ell := realEll χ om
      let a := fun r => quadraticLogProfile χ om r + ell*(χ r*r) + h r
      let a₁ := fun r => quadraticLogProfile χ 1 r + realEll χ 1*(χ r*r) + h₁ r
      let A := realRadialRepresentative a
      ell = om*realEll χ 1 ∧
      a = (fun r => om*a₁ r) ∧
      A = (fun r => om*realRadialRepresentative a₁ r) ∧
      ZeroSlopeDirichlet h ∧ InWeightedL2 (-σ) h ∧
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
      IntegrableOn (fun r => resonancePlus r*quadraticLogResidual χ om r) (Ioi 0) ∧
      ell = 2*(∫ r in Ioi (0:ℝ), resonancePlus r*quadraticLogResidual χ om r) ∧
      (∀ᵐ r ∂halfLineMeasure, hPlusApply a r = om*resonanceMinus r) ∧
      (∀ᵐ r ∂halfLineMeasure, radialRealOperator A r = om*bubble r) ∧
      ContinuousOn A (Ici 0) ∧
      Tendsto (fun r => r^2*deriv A r) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun r => a r-(-om/2*r^2+ell*r-5*om*Real.log r))
        atTop (𝓝 (om*d₁)) ∧
      Tendsto (fun r => r*(a r-(-om/2*r^2+ell*r-5*om*Real.log r+om*d₁)))
        atTop (𝓝 (hartreeKappa*om*Real.pi^3-9*ell/2)) := by
  obtain ⟨h₁,d₁,hs⟩ := original19_linear_real_family_with_origin χ ζ hχ hz hf hζc hζs hζ σ hσlo hσhi
  exact ⟨h₁,d₁,fun om => (hs om).2⟩

#print axioms original19_linear_real_family_with_origin

private theorem dirichlet_second_differentiable_ae (h : ℝ → ℝ) (hb : ZeroSlopeDirichlet h) :
    ∀ᵐ r ∂halfLineMeasure, DifferentiableAt ℝ (deriv h) r := by
  have hall : ∀ᵐ r : ℝ, ∀ n : ℕ, r ∈ Icc (1 / ((n:ℝ)+1)) ((n:ℝ)+1) →
      DifferentiableAt ℝ (deriv h) r := by
    apply ae_all_iff.2
    intro n
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hle : 1 / ((n:ℝ)+1) ≤ (n:ℝ)+1 := by
      apply (div_le_iff₀ hn).2
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]
    simpa only [uIcc_of_le hle] using
      (hb.derivAC _ _ (one_div_pos.mpr hn) hle).ae_differentiableAt
  filter_upwards [ae_mono (Measure.restrict_le_self (s := Ioi (0:ℝ))) hall,
    ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hh hr
  have hr0 : 0 < r := hr
  obtain ⟨n,hn⟩ := exists_nat_ge (max r (1/r))
  have hpos : 0 < (n:ℝ)+1 := by positivity
  have hlo : 1/r ≤ (n:ℝ)+1 := by linarith [le_max_right r (1/r)]
  apply hh n
  constructor
  · apply (div_le_iff₀ hpos).2
    rw [mul_comm]
    exact (div_le_iff₀ hr0).1 hlo
  · linarith [le_max_left r (1/r)]

/-- Differential hypotheses for lifting the actual normalized correction to
Euclidean space. Local absolute continuity gives its second derivative at
almost every positive radius. -/
theorem original19_correction_physical_data (χ h : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hz : ∀ r ≤ 1, χ r = 0) (om ell : ℝ) (hb : ZeroSlopeDirichlet h) :
    let a := fun t => quadraticLogProfile χ om t + ell*(χ t*t) + h t
    let A := realRadialRepresentative a
    (∀ r, 0 < r → DifferentiableAt ℝ A r) ∧
    (∀ᵐ r ∂halfLineMeasure, DifferentiableAt ℝ (deriv A) r) := by
  let p := fun t => quadraticLogProfile χ om t + ell*(χ t*t)
  let a := fun t => p t+h t
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hp : ContDiff ℝ 2 p := (quadraticLogProfile_contDiff χ hχ2 hz om).add
    (contDiff_const.mul (hχ2.mul contDiff_id))
  have hpD := hp.differentiable (by norm_num)
  have hpDD := (hp.deriv' (n:=1)).differentiable (by norm_num)
  have hhD (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ h r :=
    (hb.diff r hr).differentiableAt (Ioi_mem_nhds hr)
  have haD (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ a r := (hpD r).add (hhD r hr)
  constructor
  · intro r hr
    exact ((div_radius_hasDerivAt a hr (haD r hr)).congr_of_eventuallyEq
      (radial_rep_eventually a hr)).differentiableAt
  · filter_upwards [dirichlet_second_differentiable_ae h hb,
      ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hh hr
    have hr0 : 0 < r := hr
    have hda : deriv a =ᶠ[𝓝 r] fun t => deriv p t + deriv h t := by
      filter_upwards [Ioi_mem_nhds hr0] with t ht
      exact ((hpD t).hasDerivAt.add (hhD t ht).hasDerivAt).deriv
    have haDD := (((hpDD r).hasDerivAt.add hh.hasDerivAt).congr_of_eventuallyEq hda).differentiableAt
    have he : deriv (realRadialRepresentative a) =ᶠ[𝓝 r] deriv (fun t => a t/t) := by
      filter_upwards [Ioi_mem_nhds hr0] with t ht
      exact (radial_rep_eventually a ht).deriv_eq
    exact ((div_radius_second_hasDerivAt a haD hr0 haDD).congr_of_eventuallyEq he).differentiableAt

#print axioms original19_correction_physical_data

#check @original19_linear_real_family
#print axioms original19_linear_real_family
end HBL.V7.Item19
