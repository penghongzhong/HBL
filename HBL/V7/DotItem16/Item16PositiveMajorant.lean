import HBL.V7.DotItem16.Item16ExactSlice
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set MeasureTheory Filter
namespace HBL.V7.Item16Reuse
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

theorem layerSlice_nonnegative {r t x : ℝ} (hr : 0 < r) (ht : 0 < t) (hx : 0 < x) :
    0 ≤ layerSlice r t x := by
  have hn := hartreeRadialLog_nonneg r x hr hx
  unfold layerSlice
  positivity

theorem arctanLayer_integrable (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.pi*r/(t^2+r^2)) (Ioi 1) := by
  let f := fun x : ℝ => (1+x^2)⁻¹
  have h : IntegrableOn f (Ioi (1*r⁻¹)) := integrable_inv_one_add_sq.integrableOn
  have hh := (integrableOn_Ioi_comp_mul_right_iff f 1 (inv_pos.mpr hr)).2 h
  have hhh := hh.const_mul (Real.pi*r⁻¹)
  apply hhh.congr
  filter_upwards with t
  change Real.pi * r⁻¹ * (1+(t*r⁻¹)^2)⁻¹ = _
  have h1 : t^2+r^2 ≠ 0 := by positivity
  have h2 : 1+(t*r⁻¹)^2 ≠ 0 := by positivity
  field_simp
  ring

theorem layerSpace_integrable (r : ℝ) (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ => layerSlice r p.1 p.2)
      ((volume.restrict (Ioi (1:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hM : Measurable (fun p : ℝ × ℝ => layerSlice r p.1 p.2) := by
    unfold layerSlice hartreeRadialLog
    fun_prop
  apply (integrable_prod_iff hM.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact layerSlice_integrable r t hr (zero_lt_one.trans ht)
  · apply (arctanLayer_integrable r hr).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [← layerSlice_exact r t hr ht0]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact (Real.norm_of_nonneg (layerSlice_nonnegative hr ht0 hx)).symm

def positiveMajorantDensity (r ρ : ℝ) : ℝ :=
  (ρ/(1+ρ^2))*hartreeRadialLog r ρ

/-- The physical logarithmic majorant is the exact integral of the historical
verified bubble slices, not a comparison against an abstract Riesz integral. -/
theorem positiveMajorant_exact_integrable (r : ℝ) (hr : 0 < r) :
    IntegrableOn (positiveMajorantDensity r) (Ioi 0) ∧
      (∫ ρ in Ioi (0:ℝ), positiveMajorantDensity r ρ) = Real.pi * Real.arctan r := by
  have hL := layerSpace_integrable r hr
  have hRow (ρ : ℝ) : (∫ t in Ioi (1:ℝ), layerSlice r t ρ) =
      positiveMajorantDensity r ρ := by
    unfold layerSlice positiveMajorantDensity
    calc
      _ = ∫ t in Ioi (1:ℝ), (ρ*hartreeRadialLog r ρ) * (2*t/(t^2+ρ^2)^2) := by
        apply integral_congr_ae
        filter_upwards with t
        ring
      _ = _ := by
        rw [integral_const_mul, reciprocal_rational_layer ρ]
        ring
  constructor
  · simpa only [IntegrableOn, hRow] using hL.integral_prod_right
  · calc
      _ = ∫ ρ in Ioi (0:ℝ), ∫ t in Ioi (1:ℝ), layerSlice r t ρ := by
        simp_rw [hRow]
      _ = ∫ t in Ioi (1:ℝ), ∫ ρ in Ioi (0:ℝ), layerSlice r t ρ :=
        (integral_integral_swap hL).symm
      _ = ∫ t in Ioi (1:ℝ), Real.pi*r/(t^2+r^2) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        exact layerSlice_exact r t hr (zero_lt_one.trans ht)
      _ = _ := arctan_rational_tail r hr

#print axioms positiveMajorant_exact_integrable
end HBL.V7.Item16Reuse
