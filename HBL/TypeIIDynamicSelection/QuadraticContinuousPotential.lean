import HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Continuity at every positive radius for the genuine Hartree
potential of continuous densities with bounded r² f(r). -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticContinuousPotential
open HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity

private theorem rescale (F : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialHartreePotential F r = (2*Real.pi*hartreeKappa/r)*
      ∫ z in Ioi (0:ℝ), row 1 z *((r*z)^2*F (r*z)) := by
  have h := integral_comp_mul_left_Ioi' (fun y => y*hartreeRadialLog r y*F y) 0 hr
  have e (z : ℝ) : r*(r*z*hartreeRadialLog r (r*z)*F (r*z)) = row 1 z*((r*z)^2*F (r*z)) := by
    have hh : hartreeRadialLog r (r*z) = hartreeRadialLog 1 z := by
      unfold hartreeRadialLog
      rw [show r+r*z=r*(1+z) by ring,show r-r*z=r*(1-z) by ring,abs_mul,abs_of_pos hr,
        mul_div_mul_left _ _ hr.ne']
    rw [hh]
    unfold row
    by_cases hz : z=0
    · simp [hz]
    · field_simp
  rw [radialHartreePotential]
  congr 1
  simp only [mul_zero,smul_eq_mul] at h
  rw [← h,← integral_const_mul]
  exact integral_congr_ae (.of_forall e)

theorem true_potential_continuousAt {F : ℝ → ℝ} {C r : ℝ} (hr : 0 < r)
    (hf : Measurable F) (hc : ∀ y, 0 < y → ContinuousAt F y)
    (hb : ∀ y, 0 < y → |y^2*F y| ≤ C) :
    ContinuousAt (radialHartreePotential F) r := by
  let A := fun x z : ℝ => row 1 z*((x*z)^2*F (x*z))
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have mm : ∀ᶠ x in 𝓝 r, AEStronglyMeasurable (A x) μ := by
    apply Eventually.of_forall
    intro x
    apply Measurable.aestronglyMeasurable
    unfold A row hartreeRadialLog
    fun_prop
  have dom : ∀ᶠ x in 𝓝 r, ∀ᵐ z ∂μ, ‖A x z‖ ≤ C*row 1 z := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with z hz
    have hrow : 0 ≤ row 1 z := div_nonneg (hartreeRadialLog_nonneg _ _ zero_lt_one hz) hz.le
    change ‖row 1 z*((x*z)^2*F (x*z))‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hrow,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb (x*z) (mul_pos hx hz)) hrow
  have pt : ∀ᵐ z ∂μ, Tendsto (fun x => A x z) (𝓝 r) (𝓝 (A r z)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with z hz
    have hmul : ContinuousAt (fun x : ℝ => x*z) r := continuousAt_id.mul_const z
    have ff : ContinuousAt (fun x : ℝ => F (x*z)) r := (hc _ (mul_pos hr hz)).comp (f:=fun n : ℝ => n*z) hmul
    exact (continuousAt_const.mul ((hmul.pow 2).mul ff)).tendsto
  have lim := tendsto_integral_filter_of_dominated_convergence (fun z => C*row 1 z) mm dom
    (unit_row_integrable.const_mul C) pt
  let c := 2*Real.pi*hartreeKappa
  have hcc : ContinuousAt (fun x : ℝ => c/x) r := continuousAt_const.div continuousAt_id hr.ne'
  have hc' : ContinuousAt (fun x => c/x*∫ z, A x z ∂μ) r := hcc.mul lim
  apply hc'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx using rescale F hx

#print axioms true_potential_continuousAt
end HBL.TypeIIDynamicSelection.QuadraticContinuousPotential
