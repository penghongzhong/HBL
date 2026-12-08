import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The regular half-line Poisson seed for a radial source dominated
by (1+r²)⁻¹. The profile has at most physical logarithmic growth and
lies in the concrete weighted Hilbert space of the Hartree inverse. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticPoissonSeed

def seed (F : ℝ → ℝ) (r : ℝ) := - ∫ y in Ioi (0:ℝ), max (r-y) 0*y*F y

theorem seed_measurable {F : ℝ → ℝ} (hf : Measurable F) : Measurable (seed F) := by
  have h : StronglyMeasurable (Function.uncurry (fun r y : ℝ => max (r-y) 0*y*F y)) :=
    (show Measurable (fun z : ℝ × ℝ => max (z.1-z.2) 0*z.2*F z.2) by fun_prop).stronglyMeasurable
  exact h.integral_prod_right'.measurable.neg

theorem seed_interval (F : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    seed F r = - ∫ y in (0:ℝ)..r, (r-y)*y*F y := by
  unfold seed
  rw [intervalIntegral.integral_of_le hr]
  congr 1
  calc
    _ = ∫ y in Ioi (0:ℝ), (Ioc 0 r).indicator (fun y => (r-y)*y*F y) y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
      by_cases h : y ≤ r
      · rw [indicator_of_mem (show y ∈ Ioc (0:ℝ) r from ⟨hy,h⟩),max_eq_left (sub_nonneg.mpr h)]
      · rw [indicator_of_notMem (show y ∉ Ioc (0:ℝ) r from fun H => h H.2),max_eq_right (by linarith)]
        ring
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc (0:ℝ) r ⊆ Ioi 0 from fun _ h => h.1)]

private theorem mass {r : ℝ} (_hr : 0 ≤ r) :
    (∫ y in (0:ℝ)..r, y/(1+y^2)) = Real.log (1+r^2)/2 := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => Real.log (1+y^2)/2) (x/(1+x^2)) x := by
    apply ((((hasDerivAt_id x).pow 2).const_add 1).log (by positivity : 1+x^2 ≠ 0) |>.div_const 2).congr_deriv
    dsimp; ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x (_ : x ∈ uIcc (0:ℝ) r) => h x)
    ((continuous_id.div (continuous_const.add (continuous_id.pow 2)) (by intro x; change 1+x^2 ≠ 0; positivity)).intervalIntegrable 0 r)
  simpa using H

theorem seed_log_bound {F : ℝ → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hf : Measurable F)
    (hb : ∀ y, 0 < y → |F y| ≤ C/(1+y^2)) :
    |seed F r| ≤ C*r*Real.log (1+r^2)/2 := by
  rw [seed_interval F hr,abs_neg,intervalIntegral.integral_of_le hr]
  let a := fun y : ℝ => C*r*(y/(1+y^2))
  have hc : Continuous a := (continuous_id.div (continuous_const.add (continuous_id.pow 2))
      (by intro y; change 1+y^2 ≠ 0; positivity)).const_mul _
  have ha : IntegrableOn a (Ioc 0 r) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have H : ∀ᵐ y ∂volume.restrict (Ioc (0:ℝ) r), ‖(r-y)*y*F y‖ ≤ a y := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := r))] with y hy
    obtain ⟨hy,hyR⟩ := hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hyR) hy.le)]
    have b := mul_le_mul_of_nonneg_left (hb y hy) (mul_nonneg (sub_nonneg.mpr hyR) hy.le)
    have e := mul_le_mul_of_nonneg_right (show r-y ≤ r by linarith) (mul_nonneg hy.le (div_nonneg hC (by positivity : 0 ≤ 1+y^2)))
    unfold a
    calc
      _ ≤ (r-y)*y*(C/(1+y^2)) := b
      _ ≤ r*y*(C/(1+y^2)) := by linear_combination e
      _ = _ := by ring
  have ih := ha.mono' (show Measurable (fun y : ℝ => (r-y)*y*F y) by fun_prop).aestronglyMeasurable H
  have hI := (norm_integral_le_integral_norm (fun y => (r-y)*y*F y) (μ := volume.restrict (Ioc (0:ℝ) r))).trans
    (integral_mono_ae ih.norm ha H)
  rw [Real.norm_eq_abs] at hI
  refine hI.trans_eq ?_
  dsimp only [a]
  rw [integral_const_mul,← intervalIntegral.integral_of_le hr,mass hr]
  ring

theorem seed_weighted_memLp {F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : Measurable F)
    (hb : ∀ y, 0 < y → |F y| ≤ C/(1+y^2)) :
    MemLp (fun r : ℝ => (1+r^2)⁻¹*seed F r) 2 (volume.restrict (Ioi 0)) := by
  have ms := seed_measurable hf
  have m : Measurable (fun r : ℝ => (1+r^2)⁻¹*seed F r) := by fun_prop
  apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).2
  have hi := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3/2)
    (by rw [Module.finrank_self]; norm_num)
  have hi' : Integrable (fun r : ℝ => (1+r^2)^(-(3/4):ℝ)) := by
    simpa only [Real.norm_eq_abs,sq_abs,show -(3/2:ℝ)/2 = -(3/4) by norm_num] using hi
  apply (hi'.integrableOn (s := Ioi (0:ℝ))).const_mul (16*C^2) |>.mono'
    (m.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  change 0 < r at hr
  let d := 1+r^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hL := Real.log_le_rpow_div hd.le (show 0 < (1/8:ℝ) by norm_num)
  have h0 := seed_log_bound hC hr.le hf hb
  have hq : |seed F r| ≤ 4*C*r*d^(1/8:ℝ) := by
    nlinarith only [h0,mul_le_mul_of_nonneg_left hL (mul_nonneg hC hr.le)]
  have h1 := (sq_le_sq₀ (abs_nonneg (seed F r)) (by positivity)).2 hq
  rw [sq_abs] at h1
  have hpow : (d^(1/8:ℝ))^2 = d^(1/4:ℝ) := by
    rw [← Real.rpow_mul_natCast hd.le]; norm_num
  have he : d⁻¹^2*(d*d^(1/4:ℝ)) = d^(-(3/4):ℝ) := by
    calc
      _ = d⁻¹*d^(1/4:ℝ) := by field_simp
      _ = _ := by rw [← Real.rpow_neg_one,← Real.rpow_add hd]; norm_num
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (d⁻¹*seed F r)^2 ≤ (16*C^2)*(d^(-(3/4):ℝ))
  rw [mul_pow,← he]
  have j1 := mul_le_mul_of_nonneg_left (show r^2 ≤ d by dsimp [d]; linarith)
    (show 0 ≤ 16*C^2*d^(1/4:ℝ) by positivity)
  have j2 : (seed F r)^2 ≤ 16*C^2*r^2*d^(1/4:ℝ) := by
    rw [← hpow]; nlinarith only [h1]
  have j3 : seed F r^2 ≤ 16*C^2*d*d^(1/4:ℝ) := by nlinarith only [j1,j2]
  nlinarith only [mul_le_mul_of_nonneg_left j3 (sq_nonneg d⁻¹)]

#print axioms seed_weighted_memLp
end HBL.TypeIIDynamicSelection.QuadraticPoissonSeed
