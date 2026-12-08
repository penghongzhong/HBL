import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item17Reuse

theorem integrable_Ioi_inv_sq {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => (r^2)⁻¹) (Ioi R) := by
  apply (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hR).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have hp : 0 < r := hR.trans hr
  rw [show (-2:ℝ) = -(2:ℝ) by rfl, Real.rpow_neg hp.le]
  norm_num

theorem primitive_converges_of_inv_sq_bound (F f : ℝ → ℝ)
    (hf : Continuous f) (hD : ∀ᶠ r in atTop, HasDerivAt F (f r) r)
    {M : ℝ} (_hM : 0 ≤ M)
    (hb : ∀ᶠ r in atTop, |f r| ≤ M * (r^2)⁻¹) :
    ∃ L : ℝ, Tendsto F atTop (𝓝 L) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hD.and hb)
  let R := max 1 a
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hI : IntegrableOn f (Ioi R) := by
    apply ((integrable_Ioi_inv_sq hR).const_mul M).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    change R < r at hr
    rw [Real.norm_eq_abs]
    exact (ha r ((le_max_right _ _).trans hr.le)).2
  have hT := intervalIntegral_tendsto_integral_Ioi R hI
    (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop)
  refine ⟨F R + (∫ r in Ioi R, f r), ?_⟩
  apply (hT.const_add (F R)).congr'
  filter_upwards [eventually_ge_atTop R] with s hs
  have hEq : (∫ r in R..s, f r) = F s - F R := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hf.intervalIntegrable R s)
    intro r hr
    rw [uIcc_of_le hs] at hr
    exact (ha r ((le_max_right _ _).trans hr.1)).1
  rw [id_eq, hEq]
  ring

theorem eventual_inv_sq_bound_of_tendsto (f : ℝ → ℝ) (L : ℝ)
    (h : Tendsto (fun r => r^2 * f r) atTop (𝓝 L)) :
    ∀ᶠ r in atTop, |f r| ≤ (|L| + 1) * (r^2)⁻¹ := by
  have H := (Metric.tendsto_atTop.1 h) 1 zero_lt_one
  obtain ⟨R,hR⟩ := H
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0:ℝ)] with r hr hp
  apply (le_div_iff₀ (sq_pos_of_pos hp)).2
  have h1 : |r^2 * f r - L| < 1 := by simpa only [Real.dist_eq] using hR r hr
  have h2 : |r^2*f r| ≤ |L|+1 := by
    calc
      _ = |(r^2*f r-L)+L| := by ring_nf
      _ ≤ |r^2*f r-L|+|L| := abs_add_le _ _
      _ ≤ _ := by linarith
  rw [abs_mul, abs_of_nonneg (sq_nonneg r)] at h2
  exact (mul_comm |f r| (r^2)).trans_le h2

theorem inv_power_atTop_zero (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun r : ℝ => (r^n)⁻¹) atTop (𝓝 0) := by
  simpa only [inv_pow, zero_pow hn] using (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).pow n

theorem scale_limit_of_deriv_scale (F f : ℝ → ℝ) (n : ℕ) (hn : n ≠ 0) (L : ℝ)
    (hF : Tendsto F atTop (𝓝 0)) (hD : ∀ᶠ r in atTop, HasDerivAt F (f r) r)
    (hf : Tendsto (fun r => r^(n+1) * f r) atTop (𝓝 L)) :
    Tendsto (fun r => r^n * F r) atTop (𝓝 (-L/(n:ℝ))) := by
  have hg : ∀ᶠ r in atTop, HasDerivAt (fun r : ℝ => (r^n)⁻¹)
      (-(n:ℝ) / r^(n+1)) r := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hd := ((hasDerivAt_id r).pow n).inv (pow_ne_zero n hr.ne')
    convert hd using 1
    · rfl
    · have he : n+1+(n-1)=n*2 := by omega
      simp only [id_eq, mul_one, Pi.pow_apply]
      field_simp [hr.ne']
      rw [← pow_add, he, pow_mul]
  have hgn : ∀ᶠ r in atTop, -(n:ℝ)/r^(n+1) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)) (pow_ne_zero _ hr.ne')
  have hq : Tendsto (fun r => f r / (-(n:ℝ) / r^(n+1))) atTop (𝓝 (-L/(n:ℝ))) := by
    apply ((hf.neg).div_const (n:ℝ)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    field_simp [hr.ne', Nat.cast_ne_zero.mpr hn]
  apply (HasDerivAt.lhopital_zero_atTop hD hg hgn hF (inv_power_atTop_zero n hn) hq).congr'
  filter_upwards with r
  simp [div_inv_eq_mul, mul_comm]

#print axioms primitive_converges_of_inv_sq_bound
#print axioms scale_limit_of_deriv_scale
end HBL.V7.Item17Reuse
