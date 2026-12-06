import HBL.AffineTailLemmaClosed
import Mathlib.Tactic

/-! Product integrability for the genuine Hartree kernel paired with the
scale resonance and an arbitrary bounded measurable function.
In particular this covers a compact cutoff difference and bounded Green
solutions. The proof uses an integrable diagonal majorant and separable
tails, not a formal interchange of divergent integrals. -/

noncomputable section
open Set MeasureTheory
namespace HBL.V7.Env19Fubini
open HBL.Modulation HBL.Modulation.AffineTail

def w (r : ℝ) : ℝ := (1 + r ^ 2)⁻¹

private theorem w_nonneg (r : ℝ) : 0 ≤ w r := by
  unfold w
  positivity

private theorem w_le_one (r : ℝ) : w r ≤ 1 := by
  unfold w
  exact (inv_le_one₀ (by positivity : 0 < 1 + r ^ 2)).2 (by nlinarith)

private theorem w_cont : Continuous w := by
  unfold w
  fun_prop (discharger := intro; positivity)

private theorem w_int : Integrable w := integrable_inv_one_add_sq

theorem bubble_cube_le_weight (r : ℝ) : bubble r ^ 3 ≤ w r := by
  have hp : 0 < Real.sqrt (1 + r ^ 2) := by positivity
  have h1 : 1 ≤ Real.sqrt (1 + r ^ 2) := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by positivity)]
    nlinarith
  have hi : (Real.sqrt (1 + r ^ 2))⁻¹ ≤ 1 := (inv_le_one₀ hp).2 h1
  have hs : (Real.sqrt (1 + r ^ 2))⁻¹ ^ 2 = w r := by
    unfold w
    rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + r ^ 2)]
  calc
    bubble r ^ 3 = (Real.sqrt (1 + r ^ 2))⁻¹ *
        (Real.sqrt (1 + r ^ 2))⁻¹ ^ 2 := by unfold bubble; ring
    _ ≤ 1 * (Real.sqrt (1 + r ^ 2))⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    _ = w r := by rw [one_mul, hs]

theorem sqrt_bubble_cube_le_weight (r : ℝ) :
    Real.sqrt r * bubble r ^ 3 ≤ w r := by
  have hp : 0 < Real.sqrt (1 + r ^ 2) := by positivity
  have h1 : Real.sqrt r ≤ Real.sqrt (1 + r ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (r - 1 / 2)])
  have hi : Real.sqrt r * (Real.sqrt (1 + r ^ 2))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hp]
    exact h1
  have hs : (Real.sqrt (1 + r ^ 2))⁻¹ ^ 2 = w r := by
    unfold w
    rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + r ^ 2)]
  calc
    Real.sqrt r * bubble r ^ 3 =
        (Real.sqrt r * (Real.sqrt (1 + r ^ 2))⁻¹) *
          (Real.sqrt (1 + r ^ 2))⁻¹ ^ 2 := by unfold bubble; ring
    _ ≤ 1 * (Real.sqrt (1 + r ^ 2))⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    _ = w r := by rw [one_mul, hs]

def major (p : ℝ × ℝ) : ℝ :=
  w p.1 * w p.2 * (diagonalSqrtKernel (p.1 - p.2) + 1)

theorem major_integrable : Integrable major (volume.prod volume) := by
  have hconv : Integrable (fun p : ℝ × ℝ =>
      w p.2 * diagonalSqrtKernel (p.1 - p.2)) (volume.prod volume) := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      w_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
        diagonalSqrtKernel_integrable
  have hnear := hconv.bdd_mul
    (w_cont.comp continuous_fst).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p : ℝ × ℝ => by
      change ‖w p.1‖ ≤ (1 : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (w_nonneg p.1)]
      exact w_le_one p.1)
  have hfar := w_int.mul_prod w_int
  refine (hnear.add hfar).congr ?_
  filter_upwards with p
  change w p.1 * (w p.2 * diagonalSqrtKernel (p.1 - p.2)) +
    w p.1 * w p.2 = major p
  unfold major
  ring

theorem bounded_real_pairing_majorant
    (d : ℝ → ℝ) (B : ℝ)
    (hb : ∀ x, |d x| ≤ B)
    (r rho : ℝ) (hr : 0 < r) (hrho : 0 < rho) :
    ‖resonancePlus r * hartreeKernel r rho * d rho‖ ≤
      (4 * |8 * Real.pi * hartreeKappa| * B) * major (r, rho) := by
  let a := scaleHartreeWeight r
  let b := |bubble rho ^ 3 * d rho|
  let C := |8 * Real.pi * hartreeKappa|
  let D := diagonalSqrtKernel (r - rho)
  have ha0 : 0 ≤ a := scaleHartreeWeight_nonneg r
  have hb0 : 0 ≤ b := abs_nonneg _
  have hC : 0 ≤ C := abs_nonneg _
  have hD : 0 ≤ D := diagonalSqrtKernel_nonneg _
  have ha : a ≤ w r := by
    have h := scaleHartreeWeight_le r
    change a ≤ w r / 2 at h
    linarith [w_nonneg r]
  have has : Real.sqrt r * a ≤ w r := by
    have h := scaleHartreeSqrtWeight_le r
    change Real.sqrt r * a ≤ w r / 2 at h
    linarith [w_nonneg r]
  have hb' : b ≤ B * w rho := by
    change |bubble rho ^ 3 * d rho| ≤ _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ bubble rho ^ 3 by unfold bubble; positivity)]
    calc
      bubble rho ^ 3 * |d rho| ≤ w rho * B :=
        mul_le_mul (bubble_cube_le_weight rho) (hb rho) (abs_nonneg _) (w_nonneg rho)
      _ = B * w rho := by ring
  have hbs : Real.sqrt rho * b ≤ B * w rho := by
    change Real.sqrt rho * |bubble rho ^ 3 * d rho| ≤ _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ bubble rho ^ 3 by unfold bubble; positivity), ← mul_assoc]
    calc
      Real.sqrt rho * bubble rho ^ 3 * |d rho| ≤ w rho * B :=
        mul_le_mul (sqrt_bubble_cube_le_weight rho) (hb rho) (abs_nonneg _) (w_nonneg rho)
      _ = B * w rho := by ring
  have hlog : hartreeRadialLog r rho ≤
      2 * (Real.sqrt r + Real.sqrt rho) * (D + 1) := by
    have hpos : 0 ≤ 2 * (Real.sqrt r + Real.sqrt rho) := by positivity
    by_cases hn : |r - rho| < 1
    · exact (hartreeRadialLog_near_bound r rho hr hrho hn).trans
        (mul_le_mul_of_nonneg_left (by linarith : D ≤ D + 1) hpos)
    · have hh := hartreeRadialLog_far_bound r rho hr hrho (le_of_not_gt hn)
      calc
        hartreeRadialLog r rho ≤ 2 * (Real.sqrt r + Real.sqrt rho) := hh
        _ ≤ 2 * (Real.sqrt r + Real.sqrt rho) * (D + 1) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (show 1 ≤ D + 1 by linarith) hpos
  have he : ‖resonancePlus r * hartreeKernel r rho * d rho‖ =
      C * a * b * hartreeRadialLog r rho := by
    rw [Real.norm_eq_abs]
    unfold C a b hartreeKernel scaleHartreeWeight hartreeRadialLog
    have hz := hartreeRadialLog_nonneg r rho hr hrho
    unfold hartreeRadialLog at hz
    simp only [abs_mul, abs_of_nonneg hz]
    ring
  have hs1 : (Real.sqrt r * a) * b ≤ w r * (B * w rho) :=
    mul_le_mul has hb' hb0 (w_nonneg r)
  have hs2 : a * (Real.sqrt rho * b) ≤ w r * (B * w rho) :=
    mul_le_mul ha hbs (mul_nonneg (Real.sqrt_nonneg _) hb0) (w_nonneg r)
  rw [he]
  calc
    C * a * b * hartreeRadialLog r rho ≤
      C * a * b * (2 * (Real.sqrt r + Real.sqrt rho) * (D + 1)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (2 * C * (D + 1)) * ((Real.sqrt r * a) * b + a * (Real.sqrt rho * b)) := by ring
    _ ≤ (2 * C * (D + 1)) * (w r * (B * w rho) + w r * (B * w rho)) :=
      mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity)
    _ = (4 * |8 * Real.pi * hartreeKappa| * B) * major (r, rho) := by
      unfold major C D
      ring

theorem bounded_real_pairing_integrable
    (d : ℝ → ℝ) (hd : Measurable d) (B : ℝ)
    (hb : ∀ x, |d x| ≤ B) :
    Integrable (Function.uncurry (fun r rho =>
      resonancePlus r * hartreeKernel r rho * d rho))
      (halfLineMeasure.prod halfLineMeasure) := by
  change Integrable _ ((volume.restrict (Ioi (0 : ℝ))).prod
    (volume.restrict (Ioi (0 : ℝ))))
  rw [Measure.prod_restrict]
  have hm : Measurable (Function.uncurry (fun r rho =>
      resonancePlus r * hartreeKernel r rho * d rho)) :=
    ((resonancePlus_measurable.comp measurable_fst).mul
      hartreeKernel_uncurry_measurable).mul (hd.comp measurable_snd)
  have hmajor : Integrable (fun p => (4 * |8 * Real.pi * hartreeKappa| * B) * major p)
      ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
    (major_integrable.const_mul (4 * |8 * Real.pi * hartreeKappa| * B)).integrableOn
  refine hmajor.mono' hm.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  exact bounded_real_pairing_majorant d B hb p.1 p.2 hp.1 hp.2

#print axioms bubble_cube_le_weight
#print axioms sqrt_bubble_cube_le_weight
#print axioms major_integrable
#print axioms bounded_real_pairing_majorant
#print axioms bounded_real_pairing_integrable
end HBL.V7.Env19Fubini
