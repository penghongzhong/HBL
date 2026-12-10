import HBL.V7.Item14CartesianScaling
import HBL.MonopoleStaticRadialBound
import HBL.AffineTailLogIntegralEvaluation

/-! Prescribed-rate v7, item 14: the actual Cartesian ground state and
the complete half-line leading forcing, including the zero-phase case. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace HBL.V7.Item14

open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.V7.Item19PhysicalRieszRow HBL.V7.Item19

/-- The physical three-dimensional bubble, viewed as a complex-valued field. -/
def ground : Field := fun x => (bubble ‖x‖ : ℂ)

private theorem real_ground_smooth : ContDiff ℝ 2 (fun x : X => bubble ‖x‖) := by
  have hA : ContDiff ℝ 2 (fun x : X => 1 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hS : ContDiff ℝ 2 (fun x : X => Real.sqrt (1 + ‖x‖ ^ 2)) :=
    hA.sqrt (by intro x; positivity)
  exact hS.inv (by intro x; positivity)

theorem ground_smooth : ContDiff ℝ 2 ground :=
  Complex.ofRealCLM.contDiff.comp real_ground_smooth

theorem ground_norm (x : X) : ‖ground x‖ = bubble ‖x‖ := by
  have hb : 0 ≤ bubble ‖x‖ := by unfold bubble; positivity
  rw [ground, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]

theorem ground_row_integrable (x : X) (hx : x ≠ 0) :
    Integrable (densityRow ground x) := by
  change Integrable (fun y : X => physicalHartreeKernel (y-x) * ‖ground y‖ ^ 4)
  simp only [ground_norm]
  exact (physical_bubble_four_row x hx).1

theorem ground_hartree (x : X) (hx : x ≠ 0) :
    hartree ground x = (radialHartreeNonlinearity bubble ‖x‖ : ℂ) := by
  have hr := norm_pos_iff.mpr hx
  have he := (physical_riesz_row x hx (fun t => bubble t^4)
    (bubble_contDiff_infty.continuous.measurable.pow_const 4)
    (radialHartreeBubble_four_integrable hr)).2
  unfold hartree densityRow radialHartreeNonlinearity
  simp only [ground_norm]
  rw [he]
  unfold ground
  push_cast
  ring

theorem ground_laplacian (x : X) (hx : x ≠ 0) :
    Laplacian.laplacian ground x = (radialLaplacian bubble ‖x‖ : ℂ) := by
  have hb1 := (contDiff_infty_iff_deriv.mp bubble_contDiff_infty).1
  have hb2 := (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp bubble_contDiff_infty).2).1
  change Laplacian.laplacian (Complex.ofRealCLM ∘ fun y : X => bubble ‖y‖) x = _
  rw [real_ground_smooth.contDiffAt.laplacian_CLM_comp_left, Function.comp_apply,
    cartesian_laplacian_radial bubble (fun r _ => hb1 r) x hx (hb2 ‖x‖)]
  rfl

theorem ground_stationary (x : X) (hx : x ≠ 0) :
    Laplacian.laplacian ground x + hartree ground x = 0 := by
  rw [ground_laplacian x hx, ground_hartree x hx, ← Complex.ofReal_add,
    bubble_radialHartree_stationary (norm_pos_iff.mpr hx), Complex.ofReal_zero]

/-- The Cartesian dilation field equals the radial scaling generator. -/
theorem dil_ground (x : X) (hx : x ≠ 0) :
    dil ground x = (dilationGenerator bubble ‖x‖ : ℂ) := by
  have hb1 := (contDiff_infty_iff_deriv.mp bubble_contDiff_infty).1
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    (cartesian_radial_hasFDerivAt bubble x hx (hb1 ‖x‖))
  change HasFDerivAt ground _ x at hd
  have he : deriv bubble ‖x‖ / ‖x‖ * ‖x‖ ^ 2 = ‖x‖ * deriv bubble ‖x‖ := by
    field_simp [norm_ne_zero_iff.mpr hx]
  rw [dil, hd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, he, ground, dilationGenerator]
  push_cast
  ring

/-- The full half-line conjugate of the unscaled leading source. -/
def halfLineForcing (ν γ : ℝ) (r : ℝ) : ℂ :=
  ((omega ν γ * resonanceMinus r : ℝ) : ℂ) +
    Complex.I * ((beta ν * resonancePlus r : ℝ) : ℂ)

theorem halfLineForcing_re (ν γ r : ℝ) :
    (halfLineForcing ν γ r).re = omega ν γ * resonanceMinus r := by
  simp [halfLineForcing]

theorem halfLineForcing_im (ν γ r : ℝ) :
    (halfLineForcing ν γ r).im = beta ν * resonancePlus r := by
  simp [halfLineForcing]

theorem ground_forcing_cartesian (ν γ : ℝ) (x : X) (r : ℝ) (hr : 0 < r)
    (hx : ‖x‖ = r) :
    (r : ℂ) * ((omega ν γ : ℂ) * ground x + Complex.I * (beta ν : ℂ) * dil ground x) =
      halfLineForcing ν γ r := by
  have hn : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hr)
  rw [dil_ground x hn, ground, hx, halfLineForcing, resonanceMinus_def, resonancePlus_def]
  push_cast
  ring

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

theorem ground_forcing_limits (ν γ : ℝ) :
    Tendsto (fun r => (halfLineForcing ν γ r).re) atTop (𝓝 (omega ν γ)) ∧
    Tendsto (fun r => (halfLineForcing ν γ r).im) atTop (𝓝 (-beta ν / 2)) := by
  constructor
  · simp only [halfLineForcing_re]
    simpa only [mul_one] using resonanceMinus_tendsto_one.const_mul (omega ν γ)
  · simp only [halfLineForcing_im]
    convert resonancePlus_tendsto_neg_half.const_mul (beta ν) using 2
    ring

theorem beta_positive (ν : ℝ) (hν : 1 < ν) : 0 < beta ν := by
  have hν' : 0 < ν := by linarith
  unfold beta
  positivity

theorem ground_forcing_not_L2 (ν γ : ℝ) (hν : 1 < ν) :
    ¬ MemLp (halfLineForcing ν γ) 2 halfLineMeasure := by
  have hβ := beta_positive ν hν
  have him := (ground_forcing_limits ν γ).2
  intro hm
  exact nonzero_tail_not_L2 _ _ (by linarith : -beta ν / 2 ≠ 0) him hm.im

/-- Restoring the factor 1/s also in the limiting constants. -/
theorem ground_timed_forcing_limits (ν γ s : ℝ) :
    Tendsto (fun r => ((s : ℂ)⁻¹ * halfLineForcing ν γ r).re) atTop
      (𝓝 (omega ν γ / s)) ∧
    Tendsto (fun r => ((s : ℂ)⁻¹ * halfLineForcing ν γ r).im) atTop
      (𝓝 ((-beta ν / 2) / s)) := by
  obtain ⟨hr,hi⟩ := ground_forcing_limits ν γ
  constructor
  · simpa only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, div_eq_mul_inv, mul_comm] using hr.const_mul s⁻¹
  · simpa only [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, div_eq_mul_inv, mul_comm] using hi.const_mul s⁻¹

/-- All positive times, including the phase-free case gamma = 0. The
imaginary threshold coefficient always obstructs square integrability. -/
theorem ground_threshold_forcing (ν γ s : ℝ) (hν : 1 < ν) (hs : 0 < s) :
    (∀ (x : X) (r : ℝ), 0 < r → ‖x‖ = r →
      (r : ℂ) * ((omega ν γ : ℂ) * ground x + Complex.I * (beta ν : ℂ) * dil ground x) =
        halfLineForcing ν γ r) ∧
    (∀ r : ℝ, 0 < r → hMinusApply resonanceMinus r = 0 ∧ hPlusApply resonancePlus r = 0) ∧
    (∀ r : ℝ, (halfLineForcing ν γ r).re = omega ν γ * resonanceMinus r ∧
      (halfLineForcing ν γ r).im = beta ν * resonancePlus r) ∧
    Tendsto (fun r => (halfLineForcing ν γ r).re) atTop (𝓝 (omega ν γ)) ∧
    Tendsto (fun r => (halfLineForcing ν γ r).im) atTop (𝓝 (-beta ν / 2)) ∧
    (omega ν γ = 0 ↔ γ = 0) ∧ 0 < beta ν ∧
    (γ = 0 → ∀ r : ℝ, (halfLineForcing ν γ r).re = 0) ∧
    ¬ MemLp (halfLineForcing ν γ) 2 halfLineMeasure ∧
    ¬ MemLp (fun r => (s : ℂ)⁻¹ * halfLineForcing ν γ r) 2 halfLineMeasure := by
  obtain ⟨hr, hi⟩ := ground_forcing_limits ν γ
  have hn : 0 < ν := by linarith
  have hω : omega ν γ = 0 ↔ γ = 0 := by
    unfold omega
    rw [div_eq_zero_iff, or_iff_left (by positivity : 2 * ν ≠ 0)]
  have hnot := ground_forcing_not_L2 ν γ hν
  refine ⟨ground_forcing_cartesian ν γ, ?_, fun r => ⟨halfLineForcing_re ν γ r,
    halfLineForcing_im ν γ r⟩, hr, hi, hω, beta_positive ν hν, ?_, hnot, ?_⟩
  · exact fun r h => ⟨hMinus_resonanceMinus_zero r, hPlus_resonancePlus_zero r h⟩
  · intro hγ r
    rw [halfLineForcing_re, hω.mpr hγ, zero_mul]
  · intro hm
    apply hnot
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simpa only [← mul_assoc, mul_inv_cancel₀ hs', one_mul] using hm.const_mul (s : ℂ)

#print axioms ground_smooth
#print axioms ground_row_integrable
#print axioms ground_stationary
#print axioms ground_timed_forcing_limits
#print axioms ground_threshold_forcing

end HBL.V7.Item14
