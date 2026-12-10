module
public import HBL.V7.Original29Green
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import all HBL.V7.Original29Coordinates
import all HBL.V7.Original27Localized
import all HBL.V7.Original27Resonance
import all HBL.V7.Original22Frobenius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Complex HBL.V7.Original22 HBL.V7.Original27
open scoped Topology
namespace HBL.V7.Original29

variable {γ : ℝ} {q : ℂ} {p o g u : Row} {x : ℝ}

/-- Subtract a known comparison density. Its error, not the growing
coordinate itself, must have finite absolute mass and zero total mass. -/
structure Balanced (p o g u : Row) : Prop where
  finite : IntegrableOn (wb p o g - u) (Ioi 0)
  cancel : ∫ t in Ioi (0:ℝ), (wb p o g - u) t = 0

def acc (u : Row) (y : ℝ) : ℂ := ∫ t in (0:ℝ)..y, u t

def tail (f : Row) (y : ℝ) := ∫ t in Ioi y, ‖f t‖
def headMass (f : Row) (y : ℝ) := ∫ t in Ioc 0 y, ‖f t‖
def both (f : Row) (y : ℝ) := min (headMass f y) (tail f y)

theorem Balanced.bound (h : Balanced p o g u) (d : Data p o g) (hx : 0 < x) :
    ‖B p o g x - acc u x‖ ≤ both (wb p o g - u) x := by
  let f := wb p o g - u
  have e : IntegrableOn f (Ioc 0 x) := h.finite.mono_set Ioc_subset_Ioi_self
  have hi : IntegrableOn u (Ioc 0 x) := by
    have uu := (d.low x hx).sub e
    simp only [f,sub_sub_cancel] at uu
    exact uu
  have he : B p o g x - acc u x = ∫ t in (0:ℝ)..x, f t := by
    unfold B acc
    rw [intervalIntegral.integral_of_le hx.le,intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_of_le hx.le,← integral_sub (d.low x hx) hi]
    rfl
  have hz : (∫ t in (0:ℝ)..x, f t) = -(∫ t in Ioi x, f t) := by
    apply eq_neg_of_add_eq_zero_left
    rw [intervalIntegral.integral_interval_add_Ioi h.finite
      (h.finite.mono_set (Ioi_subset_Ioi hx.le))]
    exact h.cancel
  rw [he]
  apply le_min
  · rw [intervalIntegral.integral_of_le hx.le]
    exact norm_integral_le_integral_norm _
  · rw [hz,norm_neg]
    exact norm_integral_le_integral_norm _

def major (p o g u : Row) (P O S T : ℂ) (x : ℝ) : ℝ :=
  ‖P‖ * tail (wa p o g) x + ‖O‖ * both (wb p o g - u) x + ‖O*acc u x + S - T‖

theorem majorizes (d : Data p o g) (h : Balanced p o g u)
    (P O S T : ℂ) (hx : 0 < x) :
    ‖P*A p o g x + O*B p o g x + S - T‖ ≤ major p o g u P O S T x := by
  have ha : ‖A p o g x‖ ≤ tail (wa p o g) x := norm_integral_le_integral_norm _
  rw [show P*A p o g x + O*B p o g x + S - T =
    (P*A p o g x + O*(B p o g x - acc u x)) + (O*acc u x + S - T) by ring]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h.bound d hx) (norm_nonneg _))

/-- A concrete way to balance any prescribed far-end model. The adjustment
uses a density of unit integral, usually localized in the matching annulus. -/
theorem balance (u b : Row) (hf : IntegrableOn (wb p o g - u) (Ioi 0))
    (hb : IntegrableOn b (Ioi 0)) (hi : ∫ t in Ioi (0:ℝ), b t = 1) :
    Balanced p o g (u + fun t => (∫ x in Ioi (0:ℝ), (wb p o g - u) x) * b t) := by
  let c := ∫ x in Ioi (0:ℝ), (wb p o g - u) x
  have hd : IntegrableOn (fun t => c*b t) (Ioi 0) := hb.const_mul c
  constructor
  · rw [← sub_sub]
    exact hf.sub hd
  · rw [← sub_sub]
    change (∫ t in Ioi (0:ℝ), (wb p o g - u) t - c*b t) = 0
    rw [integral_sub hf hd,integral_const_mul,hi,mul_one]
    exact sub_self _

#print axioms Balanced.bound
#print axioms majorizes
#print axioms balance
end HBL.V7.Original29

