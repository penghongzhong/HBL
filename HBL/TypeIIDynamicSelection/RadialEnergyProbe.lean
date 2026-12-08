import HBL.WeightedVolterraProfileBridge
import Mathlib.Tactic

/-! The continuous trace at radius one on the homogeneous radial energy
space, in the energy coordinate `q = (r f)'`. -/

noncomputable section
open Set MeasureTheory
namespace HBL.TypeIIDynamicSelection
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private theorem unit_interval_half_measure :
    halfLineMeasure (Ioo (0 : ℝ) 1) = 1 := by
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
    Real.volume_Ioo]
  norm_num

/-- Riesz vector for the primitive at unit radius. -/
def unitRadialTraceVector : RadialDotH1 :=
  indicatorConstLp 2 measurableSet_Ioo
    (by rw [unit_interval_half_measure]; norm_num : halfLineMeasure (Ioo (0 : ℝ) 1) ≠ ⊤)
    (1 : ℝ)

theorem unitRadialTraceVector_norm : ‖unitRadialTraceVector‖ = 1 := by
  unfold unitRadialTraceVector
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def,
    unit_interval_half_measure]
  norm_num

def unitRadialEnergyTrace : RadialDotH1 →L[ℝ] ℝ := innerSL ℝ unitRadialTraceVector

theorem unitRadialEnergyTrace_integral (q : RadialDotH1) :
    unitRadialEnergyTrace q = ∫ r in Ioo (0 : ℝ) 1, q r := by
  have hfin : halfLineMeasure (Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [unit_interval_half_measure]; norm_num
  have h := L2.inner_indicatorConstLp_one measurableSet_Ioo hfin q
  refine h.trans ?_
  change (∫ r, q r ∂((volume.restrict (Ioi (0 : ℝ))).restrict (Ioo 0 1))) = _
  rw [Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]

theorem unitRadialEnergyTrace_bound (q : RadialDotH1) :
    |unitRadialEnergyTrace q| ≤ ‖q‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) unitRadialTraceVector q
  rw [unitRadialTraceVector_norm, one_mul, Real.norm_eq_abs] at h
  exact h

theorem unitRadialEnergyTrace_smooth (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hmem : MemLp (deriv (radialU f)) 2 halfLineMeasure) :
    unitRadialEnergyTrace (smoothToRadialDotH1 f hmem) = f 1 := by
  rw [unitRadialEnergyTrace_integral,
    smoothToRadialDotH1_integral_Ioo f hf hmem 1 zero_le_one]
  simp [radialU]

/-- In the project's product model of two real channels the norm is the max
of the channel norms. This gives a constant two for the ordinary complex
modulus of the pointwise output. -/
theorem unit_complex_radial_trace_operator_bound
    (H : ComplexRadialDotH1 →L[ℝ] ComplexRadialDotH1) (g : ComplexRadialDotH1)
    (z : ℂ) (hr : unitRadialEnergyTrace (H g).1 = z.re)
    (hi : unitRadialEnergyTrace (H g).2 = z.im) :
    ‖z‖ ≤ 2 * (‖H‖ * ‖g‖) := by
  have h1 := unitRadialEnergyTrace_bound (H g).1
  have h2 := unitRadialEnergyTrace_bound (H g).2
  rw [hr] at h1
  rw [hi] at h2
  have hf : ‖(H g).1‖ ≤ ‖H g‖ := le_max_left _ _
  have hs : ‖(H g).2‖ ≤ ‖H g‖ := le_max_right _ _
  linarith [Complex.norm_le_abs_re_add_abs_im z, H.le_opNorm g]

/-- For regular physical outputs only the equality in the actual energy
space is needed. Equality of classical point values follows from the
finite-interval primitive theorem. -/
theorem smooth_hessian_output_at_one_le_operator_norm
    (H : ComplexRadialDotH1 →L[ℝ] ComplexRadialDotH1) (g : ComplexRadialDotH1)
    (F : ℝ → ℂ) (hr : ContDiff ℝ 1 (fun r => (F r).re))
    (hi : ContDiff ℝ 1 (fun r => (F r).im))
    (hRm : MemLp (deriv (radialU (fun r => (F r).re))) 2 halfLineMeasure)
    (hIm : MemLp (deriv (radialU (fun r => (F r).im))) 2 halfLineMeasure)
    (hact : H g = (smoothToRadialDotH1 _ hRm, smoothToRadialDotH1 _ hIm)) :
    ‖F 1‖ ≤ 2 * (‖H‖ * ‖g‖) := by
  apply unit_complex_radial_trace_operator_bound H g (F 1)
  · rw [hact]
    exact unitRadialEnergyTrace_smooth _ hr hRm
  · rw [hact]
    exact unitRadialEnergyTrace_smooth _ hi hIm

end HBL.TypeIIDynamicSelection

#print axioms HBL.TypeIIDynamicSelection.unitRadialEnergyTrace_smooth
#print axioms HBL.TypeIIDynamicSelection.smooth_hessian_output_at_one_le_operator_norm
