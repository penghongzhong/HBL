import HBL.TypeIIDynamicSelection.ConformalRadialGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Stereographic lift of compactly supported radial energy tests.
At a pole of the tangent the compact support makes the extension locally zero. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.ConformalRadialLift
open ConformalRadialGap (edge)

def lift (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if Real.cos x = 0 then 0 else Real.sin x * g (Real.tan x)

theorem lift_arctan (g : ℝ → ℝ) (r : ℝ) :
    lift g (Real.arctan r) = r*(Real.sqrt (1+r^2))⁻¹*g r := by
  simp [lift,(Real.cos_arctan_pos r).ne',Real.tan_arctan,Real.sin_arctan,div_eq_mul_inv]

theorem lift_zero (g : ℝ → ℝ) : lift g 0 = 0 := by simp [lift]

theorem lift_edge (g : ℝ → ℝ) : lift g edge = 0 := by simp [lift,edge]

private theorem support_bound {g : ℝ → ℝ} (hc : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, R ≤ |r| → g r = 0 := by
  obtain ⟨C,hC⟩ := hc.isBounded.subset_closedBall (0:ℝ)
  refine ⟨|C|+1,by positivity,?_⟩
  intro r hr
  by_contra h
  have hh := hC (subset_tsupport g (Function.mem_support.mpr h))
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hh
  linarith [le_abs_self C]

private theorem locally_zero {g : ℝ → ℝ} (hc : HasCompactSupport g) {x : ℝ}
    (hx : Real.cos x = 0) : lift g =ᶠ[𝓝 x] fun _ => 0 := by
  obtain ⟨R,hR,bound⟩ := support_bound hc
  have sin0 : (1:ℝ)/2 < |Real.sin x| := by
    have h := Real.sin_sq_add_cos_sq x
    rw [hx] at h
    nlinarith [sq_abs (Real.sin x),abs_nonneg (Real.sin x)]
  have cos0 : |Real.cos x| < 1/(2*R) := by rw [hx,abs_zero]; positivity
  filter_upwards [(Real.continuous_sin.abs.continuousAt.eventually_const_lt sin0),
    (Real.continuous_cos.abs.continuousAt.eventually_lt_const cos0)] with y hs hy
  by_cases hz : Real.cos y = 0
  · simp [lift,hz]
  simp only [lift,hz,ite_false]
  rw [bound, mul_zero]
  rw [Real.tan_eq_sin_div_cos,abs_div,le_div_iff₀ (abs_pos.mpr hz)]
  have hp := (lt_div_iff₀ (by positivity : 0<2*R)).mp hy
  linarith

theorem lift_regular {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    ContDiff ℝ 1 (lift g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : Real.cos x = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (locally_zero hs hx)
  · apply (Real.contDiff_sin.contDiffAt.mul (hg.contDiffAt.comp x
      (Real.contDiffAt_tan.mpr hx))).congr_of_eventuallyEq
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hx] with y hy
    simp [lift,hy]

#print axioms lift_arctan
#print axioms lift_regular
end HBL.TypeIIDynamicSelection.ConformalRadialLift
