import HBL.TypeIIDynamicSelection.QuadraticWeakLimit
import HBL.AffineTailLogLocalIntegrability
import HBL.AffineTailLogFarBound
import HBL.HartreeKernelShortRange
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Sequential weak continuity of the actual radial Hartree forcing on positive
radii. The dilation-invariant logarithmic row handles all source radii even
when the energy derivatives converge only weakly. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
open HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII

open HBL.TypeIIDynamicSelection.QuadraticWeakLimit

def row (r y : ℝ) := hartreeRadialLog r y / y

private theorem row_meas (r : ℝ) : Measurable (row r) := by
  unfold row hartreeRadialLog
  fun_prop

private theorem row_nn {r y : ℝ} (hr : 0 < r) (hy : 0 < y) : 0 ≤ row r y :=
  div_nonneg (hartreeRadialLog_nonneg _ _ hr hy) hy.le

private theorem unit_log_middle : IntervalIntegrable (hartreeRadialLog 1) volume (1/2) 2 := by
  apply (splitRadialLog_intervalIntegrable 1 (1/2) 2).congr_ae
  apply ae_restrict_of_ae
  filter_upwards [show ∀ᵐ y : ℝ, y ≠ 1 by simp [ae_iff],
    show ∀ᵐ y : ℝ, y ≠ -1 by simp [ae_iff]] with y h1 h2
  unfold hartreeRadialLog
  rw [Real.log_div (by intro h; apply h2; linarith)
    (abs_ne_zero.mpr (by intro h; apply h1; linarith)), Real.log_abs]

theorem unit_row_integrable : IntegrableOn (row 1) (Ioi 0) := by
  have small : IntegrableOn (row 1) (Ioc 0 (1/2)) := by
    apply (integrableOn_const (C := (4:ℝ)) (s := Ioc 0 (1/2:ℝ)) (by simp)).mono'
      (row_meas 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=0) (b:=(1/2:ℝ)))] with y hy
    rw [Real.norm_of_nonneg (row_nn zero_lt_one hy.1)]
    apply (div_le_iff₀ hy.1).2
    simpa only [div_one] using hartreeRadialLog_separated_ordered 1 y zero_lt_one hy.1 (by linarith [hy.2])
  have middle : IntegrableOn (row 1) (Ioc (1/2) 2) := by
    have h := unit_log_middle.mul_continuousOn
      (g := fun y : ℝ => y⁻¹) (by
        apply continuousOn_id.inv₀
        intro x hx
        rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hx
        change x ≠ 0
        linarith [hx.1])
    change IntegrableOn (fun y : ℝ => hartreeRadialLog 1 y / y) _
    simpa only [div_eq_mul_inv] using h.1
  have far : IntegrableOn (row 1) (Ioi 2) := by
    have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (by norm_num : (0:ℝ) < 2)).const_mul 4
    apply h.mono' (row_meas 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(2:ℝ)))] with y hy
    have hp : 0 < y := lt_trans (by norm_num : (0:ℝ)<2) hy
    rw [Real.norm_of_nonneg (row_nn zero_lt_one hp)]
    have hk := (radialLog_far_inv_bound 1 y zero_lt_one (by linarith [show 2 < y from hy])).2
    have h1 : hartreeRadialLog 1 y ≤ 4/y := by simpa [hartreeRadialLog] using hk
    dsimp only [row]
    calc
      hartreeRadialLog 1 y / y ≤ (4 / y) / y := div_le_div_of_nonneg_right h1 hp.le
      _ = 4*y^(-2:ℝ) := by
        rw [Real.rpow_neg hp.le, Real.rpow_two]
        ring
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 2 by norm_num),
    ← Ioc_union_Ioc_eq_Ioc (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 2 by norm_num)]
  exact (small.union middle).union far

private theorem row_scale {r : ℝ} (hr : 0 < r) (y : ℝ) :
    row r (r*y) = r⁻¹ * row 1 y := by
  have hh : hartreeRadialLog r (r*y) = hartreeRadialLog 1 y := by
    unfold hartreeRadialLog
    rw [show r+r*y=r*(1+y) by ring, show r-r*y=r*(1-y) by ring, abs_mul, abs_of_pos hr,
      mul_div_mul_left _ _ hr.ne']
  unfold row
  rw [hh]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem row_integrable_mass {r : ℝ} (hr : 0 < r) :
    IntegrableOn (row r) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), row r y) = ∫ y in Ioi (0:ℝ), row 1 y := by
  constructor
  · simpa only [mul_zero] using
      (integrableOn_Ioi_comp_mul_left_iff (row r) 0 hr).mp
        (by
          change IntegrableOn (fun x : ℝ => row r (r*x)) _
          simp only [row_scale hr]
          exact unit_row_integrable.const_mul r⁻¹)
  · have h := integral_comp_mul_left_Ioi' (row r) 0 hr
    simpa only [row_scale hr, integral_const_mul, smul_eq_mul, mul_zero,
      ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] using h.symm


def rowMass : ℝ := ∫ y in Ioi (0:ℝ), row 1 y

theorem rowMass_nonneg : 0 ≤ rowMass := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
  exact row_nn zero_lt_one hy

private theorem ray_meas (q : RayL2) : Measurable (rayField q) :=
  (continuous_primitive q).measurable.div Complex.continuous_ofReal.measurable

private theorem ray_bound {q : RayL2} {M y : ℝ} (hq : ‖q‖ ≤ M) (hy : 0 < y) :
    ‖rayField q y‖ ≤ M / Real.sqrt y := by
  have hs := Real.sqrt_pos.mpr hy
  have hp := (primitive_estimate q y).trans (mul_le_mul_of_nonneg_left hq hs.le)
  rw [rayField, norm_div, Complex.norm_real, Real.norm_of_nonneg hy.le]
  calc
    ‖energyPrimitive q y‖ / y ≤ (Real.sqrt y * M) / y := div_le_div_of_nonneg_right hp hy.le
    _ = M / Real.sqrt y := by
      apply (div_eq_div_iff hy.ne' hs.ne').2
      calc
        Real.sqrt y * M * Real.sqrt y = M * (Real.sqrt y)^2 := by ring
        _ = M*y := by rw [Real.sq_sqrt hy.le]

private def density (q : RayL2) (r y : ℝ) := y * hartreeRadialLog r y * ‖rayField q y‖^4

private theorem measurable_density (q : RayL2) : Measurable (fun p : ℝ × ℝ => density q p.1 p.2) := by
  have h : Measurable (fun p : ℝ × ℝ => rayField q p.2) := (ray_meas q).comp measurable_snd
  unfold density hartreeRadialLog
  fun_prop

private theorem density_dom {q : RayL2} {M r y : ℝ} (hq : ‖q‖ ≤ M) (hr : 0 < r) (hy : 0 < y) :
    ‖density q r y‖ ≤ M^4 * row r y := by
  have hL := hartreeRadialLog_nonneg _ _ hr hy
  have hs := Real.sqrt_pos.mpr hy
  have hd : 0 ≤ density q r y := mul_nonneg (mul_nonneg hy.le hL) (by positivity)
  rw [Real.norm_of_nonneg hd]
  unfold density row
  calc
    y * hartreeRadialLog r y * ‖rayField q y‖^4 ≤ y * hartreeRadialLog r y * (M/Real.sqrt y)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ray_bound hq hy) _) (mul_nonneg hy.le hL)
    _ = _ := by
      rw [div_pow, show (Real.sqrt y)^4 = y^2 by
        rw [show 4=2*2 by decide, pow_mul, Real.sq_sqrt hy.le]]
      field_simp

private theorem measurable_potential (q : RayL2) :
    Measurable (radialHartreePotential (fun y => ‖rayField q y‖^4)) := by
  have h := ((measurable_density q).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0:ℝ)))).measurable
  exact (measurable_const.div measurable_id).mul h

theorem measurable_nonlinearity (q : RayL2) :
    Measurable (complexRadialHartreeNonlinearity (rayField q)) := by
  unfold complexRadialHartreeNonlinearity
  exact ((Complex.continuous_ofReal.measurable.comp (measurable_potential q)).mul
    (Complex.continuous_ofReal.measurable.comp ((ray_meas q).norm.pow_const 2))).mul (ray_meas q)

private theorem potential_bound {q : RayL2} {M r : ℝ} (hq : ‖q‖ ≤ M) (hr : 0 < r) :
    ‖radialHartreePotential (fun y => ‖rayField q y‖^4) r‖ ≤
        |2*Real.pi*hartreeKappa| * M^4 * rowMass / r := by
  obtain ⟨hrow, hmass⟩ := row_integrable_mass hr
  have hDom : ∀ᵐ y ∂volume.restrict (Ioi 0), ‖density q r y‖ ≤ M^4 * row r y := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    exact density_dom hq hr hy
  have hmeas : Measurable (density q r) := (measurable_density q).comp (measurable_const.prodMk measurable_id)
  have hD := (hrow.const_mul (M^4)).mono' hmeas.aestronglyMeasurable hDom
  have hint : ‖∫ y in Ioi (0:ℝ), density q r y‖ ≤ M^4 * rowMass := by
    calc
      _ ≤ ∫ y in Ioi (0:ℝ), ‖density q r y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioi (0:ℝ), M^4 * row r y := integral_mono_ae hD.norm (hrow.const_mul _) hDom
      _ = _ := by rw [integral_const_mul, hmass, rowMass]
  unfold radialHartreePotential
  rw [norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos hr]
  calc
    _ ≤ (|2*Real.pi*hartreeKappa|/r) * (M^4*rowMass) :=
      mul_le_mul_of_nonneg_left hint (div_nonneg (abs_nonneg _) hr.le)
    _ = _ := by ring

theorem nonlinearity_bound {q : RayL2} {M r : ℝ} (hq : ‖q‖ ≤ M) (hr : 0 < r) :
    ‖complexRadialHartreeNonlinearity (rayField q) r‖ ≤
      (|2*Real.pi*hartreeKappa| * M^4 * rowMass / r) * (M / Real.sqrt r)^3 := by
  rw [complexRadialHartreeNonlinearity, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ = ‖radialHartreePotential (fun y => ‖rayField q y‖^4) r‖ * ‖rayField q r‖^3 := by ring
    _ ≤ _ := mul_le_mul (potential_bound hq hr) (pow_le_pow_left₀ (norm_nonneg _) (ray_bound hq hr) _)
      (by positivity) ((norm_nonneg _).trans (potential_bound hq hr))

private theorem potential_at_of_weak {q : ℕ → RayL2} {z : RayL2}
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w,q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ))
    {r : ℝ} (hr : 0 < r) : Tendsto (fun n => radialHartreePotential (fun y => ‖rayField (q n) y‖^4) r)
      atTop (𝓝 (radialHartreePotential (fun y => ‖rayField z y‖^4) r)) := by
  obtain ⟨M, hM⟩ := energy_bounded_of_weak hw
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun y => M^4 * row r y)
  · intro n
    exact ((measurable_density (q n)).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact (row_integrable_mass hr).1.const_mul _
  · intro n
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    exact density_dom (hM n) hr hy
  · apply Eventually.of_forall
    intro y
    exact (((primitive_at_of_weak hw y).div_const (y : ℂ)).norm.pow 4).const_mul _

theorem nonlinearity_at_of_weak {q : ℕ → RayL2} {z : RayL2}
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w,q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => complexRadialHartreeNonlinearity (rayField (q n)) r)
      atTop (𝓝 (complexRadialHartreeNonlinearity (rayField z) r)) := by
  have hu := (primitive_at_of_weak hw r).div_const (r : ℂ)
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (potential_at_of_weak hw hr)).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hu.norm.pow 2))).mul hu

#print axioms row_integrable_mass
#print axioms nonlinearity_bound
#print axioms nonlinearity_at_of_weak
end HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
