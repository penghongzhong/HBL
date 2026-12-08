import HBL.PhaseRotationEnergy
import HBL.PhaseBubbleKernel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.TypeIIDynamicSelection
open HBL.Modulation HBL.Modulation.Monopole

private abbrev μ := (volume : Measure ℝ).restrict (Ioi 0)

private theorem bubble_coordinate (a : ℝ) :
    (bubbleAtLogScaleRadialDotH1 a : ℝ → ℝ) =ᵐ[μ] scaledBubbleRadialEnergyDerivative a := by
  filter_upwards [smoothToRadialDotH1_ae (bubbleAtLogScale a)
    (radialU_bubbleAtLogScale_deriv_memLp a)] with r hr
  exact hr.trans (radialU_bubbleAtLogScale_deriv a r)

/-- The change of physical scale preserves the norm of the actual bubble
in the half-line energy coordinate (rW)'. -/
theorem scaled_bubble_energy_norm (a : ℝ) :
    ‖bubbleAtLogScaleRadialDotH1 a‖ = ‖fullBubbleRadialEnergyL2‖ := by
  have hsq : ‖bubbleAtLogScaleRadialDotH1 a‖ ^ 2 = ‖fullBubbleRadialEnergyL2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
    have hL : (∫ r, inner ℝ (bubbleAtLogScaleRadialDotH1 a r)
        (bubbleAtLogScaleRadialDotH1 a r) ∂μ) =
        ∫ r in Ioi (0:ℝ), Real.exp a * bubbleRadialEnergyDerivative (Real.exp a*r)^2 := by
      apply integral_congr_ae
      filter_upwards [bubble_coordinate a] with r hr
      rw [hr,Real.inner_apply]
      unfold scaledBubbleRadialEnergyDerivative
      have he : Real.exp (a/2) * Real.exp (a/2) = Real.exp a := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← he]
      ring
    have hR : (∫ r, inner ℝ (fullBubbleRadialEnergyL2 r) (fullBubbleRadialEnergyL2 r) ∂μ) =
        ∫ r in Ioi (0:ℝ), bubbleRadialEnergyDerivative r ^ 2 := by
      apply integral_congr_ae
      filter_upwards [bubbleRadialEnergyDerivative_memLp.coeFn_toLp] with r hr
      change fullBubbleRadialEnergyL2 r = bubbleRadialEnergyDerivative r at hr
      rw [hr,Real.inner_apply,pow_two]
    rw [hL,hR,integral_const_mul]
    have hchg : (∫ r in Ioi (0:ℝ), bubbleRadialEnergyDerivative (Real.exp a*r)^2) =
        (Real.exp a)⁻¹ * ∫ r in Ioi (0:ℝ), bubbleRadialEnergyDerivative r^2 := by
      simpa only [mul_zero,smul_eq_mul] using
        (integral_comp_mul_left_Ioi (fun r => bubbleRadialEnergyDerivative r ^ 2) 0 (Real.exp_pos a))
    rw [hchg,← mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero a),one_mul]
  nlinarith [norm_nonneg (bubbleAtLogScaleRadialDotH1 a),norm_nonneg fullBubbleRadialEnergyL2]

/-- Uniform in bounded scalar amplitudes. The energy coordinate tends to zero
at each fixed positive radius as the core concentrates. -/
private theorem scaled_coordinate_vanishes {ι : Type*} {l : Filter ι}
    (a c : ι → ℝ) (ha : Tendsto a l atTop) (hb : ∀ t, |c t| ≤ 1) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => c t * scaledBubbleRadialEnergyDerivative (a t) r) l (𝓝 0) := by
  have ht : Tendsto (fun t => a t/2) l atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 ha) (2*b)] with t h
    linarith
  have hlim : Tendsto (fun t => Real.exp (-(a t/2))/r) l (𝓝 0) := by
    simpa only [Function.comp_def,zero_div] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).div_const r
  apply squeeze_zero_norm' _ hlim
  filter_upwards with t
  let v := Real.exp (a t)*r
  let S := Real.sqrt (1+v^2)
  have hv : 0 < v := mul_pos (Real.exp_pos _) hr
  have hs0 : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hs1 : 1 ≤ S := by
    dsimp [S]
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg v]
  have hx : v ≤ S := by
    have hh : S^2 = 1+v^2 := Real.sq_sqrt (by positivity)
    nlinarith [hs0.le,hv.le]
  have hS3 : v ≤ S^3 := hx.trans (by nlinarith [mul_nonneg (show 0 ≤ S^2-1 by nlinarith) hs0.le])
  have nonneg : 0 ≤ scaledBubbleRadialEnergyDerivative (a t) r := by
    unfold scaledBubbleRadialEnergyDerivative bubbleRadialEnergyDerivative
    positivity
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg nonneg]
  calc
    _ ≤ scaledBubbleRadialEnergyDerivative (a t) r :=
      mul_le_of_le_one_left nonneg (hb t)
    _ = Real.exp (a t/2)/S^3 := by
      simp only [scaledBubbleRadialEnergyDerivative,bubbleRadialEnergyDerivative,S,v,div_eq_mul_inv]
    _ ≤ Real.exp (a t/2)/v := div_le_div_of_nonneg_left (Real.exp_pos _).le hv hS3
    _ = _ := by
      dsimp [v]
      have ex : Real.exp (-(a t/2)) * Real.exp (a t) = Real.exp (a t/2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      field_simp [hr.ne',Real.exp_ne_zero]
      nlinarith [congrArg (fun z : ℝ => z*r) ex]

private theorem coordinate_limit_zero {ι : Type*} {l : Filter ι} [NeBot l] [IsCountablyGenerated l]
    (a c : ι → ℝ) (ha : Tendsto a l atTop) (hb : ∀ t, |c t| ≤ 1)
    (z : RadialDotH1) (hz : Tendsto (fun t => c t • bubbleAtLogScaleRadialDotH1 (a t)) l (𝓝 z)) :
    z = 0 := by
  let B := fun t => c t • bubbleAtLogScaleRadialDotH1 (a t)
  obtain ⟨ns,hns,hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae'
  have he (n : ℕ) : (B (ns n) : ℝ → ℝ) =ᵐ[μ]
      fun r => c (ns n)*scaledBubbleRadialEnergyDerivative (a (ns n)) r := by
    filter_upwards [Lp.coeFn_smul (c (ns n)) (bubbleAtLogScaleRadialDotH1 (a (ns n))),
      bubble_coordinate (a (ns n))] with r h1 h2
    change (c (ns n) • bubbleAtLogScaleRadialDotH1 (a (ns n))) r = _
    rw [h1,Pi.smul_apply,h2,smul_eq_mul]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr he,hpt,ae_restrict_mem (μ := volume) measurableSet_Ioi,
    Lp.coeFn_zero ℝ 2 μ] with r hh ht hr h0
  have hto : Tendsto (fun n => B (ns n) r) atTop (𝓝 0) := by
    have h := (scaled_coordinate_vanishes a c ha hb (show 0 < r from hr)).comp hns
    exact h.congr' (Filter.Eventually.of_forall fun n => (hh n).symm)
  rw [h0]
  exact tendsto_nhds_unique ht hto

/-- Every concentrating sequence or physical-time filter has an energy
obstruction to strong convergence, uniformly in its changing phase. -/
theorem phased_bubble_no_strong_limit {ι : Type*} {l : Filter ι} [NeBot l] [IsCountablyGenerated l]
    (a γ : ι → ℝ) (ha : Tendsto a l atTop) (z : ComplexRadialDotH1) :
    ¬ Tendsto (fun t => phasedBubbleRadialDotH1 (a t) (γ t)) l (𝓝 z) := by
  intro hz
  have h1 := coordinate_limit_zero a (fun t => Real.cos (γ t)) ha
    (fun t => Real.abs_cos_le_one _) z.1 ((continuous_fst.tendsto z).comp hz)
  have h2 := coordinate_limit_zero a (fun t => Real.sin (γ t)) ha
    (fun t => Real.abs_sin_le_one _) z.2 ((continuous_snd.tendsto z).comp hz)
  have hfst : Tendsto (fun t => Real.cos (γ t) • bubbleAtLogScaleRadialDotH1 (a t)) l (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp hz
  have hsnd : Tendsto (fun t => Real.sin (γ t) • bubbleAtLogScaleRadialDotH1 (a t)) l (𝓝 z.2) :=
    (continuous_snd.tendsto z).comp hz
  rw [h1] at hfst
  rw [h2] at hsnd
  have hlim := (hfst.norm.pow 2).add (hsnd.norm.pow 2)
  have hid (t : ι) : ‖Real.cos (γ t) • bubbleAtLogScaleRadialDotH1 (a t)‖^2 +
      ‖Real.sin (γ t) • bubbleAtLogScaleRadialDotH1 (a t)‖^2 = ‖fullBubbleRadialEnergyL2‖^2 := by
    rw [norm_smul,norm_smul,scaled_bubble_energy_norm,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,sq_abs]
    rw [← add_mul,add_comm (Real.cos (γ t)^2) _,Real.sin_sq_add_cos_sq,one_mul]
  have hc : Tendsto (fun _ : ι => ‖fullBubbleRadialEnergyL2‖^2) l (𝓝 (0:ℝ)) := by
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,hid] using hlim
  have hz0 : ‖fullBubbleRadialEnergyL2‖^2 = 0 := tendsto_nhds_unique tendsto_const_nhds hc
  exact (sq_pos_of_pos (norm_pos_iff.mpr phaseBubble_energy_ne_zero)).ne' hz0

/-- Radiation may converge to any energy datum. Scales are taken from the
path itself and only have to diverge. No separation assumption or rate
profile is needed to rule out a strong terminal extension. -/
theorem selected_bubble_radiation_nonextension {ι : Type*} {l : Filter ι} [NeBot l] [IsCountablyGenerated l]
    (a γ : ι → ℝ) (u η : ι → ComplexRadialDotH1) (ηT : ComplexRadialDotH1)
    (ha : Tendsto a l atTop) (hη : Tendsto η l (𝓝 ηT))
    (hdec : ∀ᶠ t in l, u t = phasedBubbleRadialDotH1 (a t) (γ t) + η t) :
    ∀ z : ComplexRadialDotH1, ¬ Tendsto u l (𝓝 z) := by
  intro z hz
  apply phased_bubble_no_strong_limit a γ ha (z-ηT)
  apply (hz.sub hη).congr'
  filter_upwards [hdec] with t ht
  rw [ht,add_sub_cancel_right]

#print axioms scaled_bubble_energy_norm
#print axioms phased_bubble_no_strong_limit
#print axioms selected_bubble_radiation_nonextension
end HBL.TypeIIDynamicSelection
