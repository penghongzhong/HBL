import HBL.V7.DotItem16.Item16ImproperLayers
import HBL.RadialHartreeBubbleExact

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace HBL.V7.Item16Reuse
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

theorem radialLog_on_dilate (r t x : ℝ) (ht : 0 < t) :
    hartreeRadialLog r (t*x) = hartreeRadialLog (r/t) x := by
  unfold hartreeRadialLog
  have hn : r+t*x = t*(r/t+x) := by field_simp
  have hd : r-t*x = t*(r/t-x) := by field_simp
  rw [hn,hd,abs_mul, abs_of_pos ht]
  congr 1
  exact mul_div_mul_left _ _ ht.ne'

def layerSlice (r t ρ : ℝ) : ℝ :=
  2*t*(ρ/(t^2+ρ^2)^2*hartreeRadialLog r ρ)

theorem layerSlice_dilation (r t x : ℝ) (ht : 0 < t) :
    layerSlice r t (t*x) = (2/t^2) * bubbleLogDensity (r/t) x := by
  unfold layerSlice bubbleLogDensity
  rw [radialLog_on_dilate r t x ht]
  have ht2 : t^2+(t*x)^2 = t^2*(1+x^2) := by ring
  rw [ht2,mul_pow]
  have hx : (1+x^2) ≠ 0 := by positivity
  field_simp

theorem layerSlice_integrable (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    IntegrableOn (layerSlice r t) (Ioi 0) := by
  have hs : IntegrableOn (bubbleLogDensity (r/t)) (Ioi 0) :=
    bubbleLogDensity_integrableOn_pos (div_pos hr ht)
  have hC : IntegrableOn (fun x => (2/t^2) * bubbleLogDensity (r/t) x) (Ioi 0) :=
    hs.const_mul _
  have hh : IntegrableOn (fun x => layerSlice r t (t*x)) (Ioi 0) := by
    simpa only [layerSlice_dilation r t _ ht] using hC
  simpa only [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff (layerSlice r t) 0 ht).1 hh

/-- Each positive layer is evaluated by the historical Lean-certified native
bubble logarithm integral, with actual dilation in Lebesgue measure. -/
theorem layerSlice_exact (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    (∫ ρ in Ioi (0:ℝ), layerSlice r t ρ) = Real.pi*r/(t^2+r^2) := by
  have hchange := integral_comp_mul_left_Ioi' (layerSlice r t) 0 ht
  rw [mul_zero, smul_eq_mul] at hchange
  rw [← hchange]
  simp_rw [layerSlice_dilation r t _ ht]
  rw [integral_const_mul, bubbleLogDensity_integral_eq (div_pos hr ht)]
  have ht' : t^2+r^2 ≠ 0 := by positivity
  have hs' : 1+(r/t)^2 ≠ 0 := by positivity
  field_simp

#print axioms layerSlice_integrable
#print axioms layerSlice_exact
end HBL.V7.Item16Reuse
