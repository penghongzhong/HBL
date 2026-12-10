module
public import HBL.V7.Original29Coordinates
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

/-- Explicit weighted source conditions. The growing member may fail
to be integrable at infinity. Neither condition mentions the output. -/
def wa (p o g : Row) (x : ℝ) := o x*g x/W p o x
def wb (p o g : Row) (x : ℝ) := p x*g x/W p o x

structure Data (p o g : Row) : Prop where
  smooth : ContinuousOn g (Ioi 0)
  high : ∀ y : ℝ, 0 < y → IntegrableOn (wa p o g) (Ioi y)
  low : ∀ y : ℝ, 0 < y → IntegrableOn (wb p o g) (Ioc 0 y)

def A (p o g : Row) (x : ℝ) : ℂ := ∫ t in Ioi x, wa p o g t
def B (p o g : Row) (x : ℝ) : ℂ := ∫ t in (0:ℝ)..x, wb p o g t
def green (p o g : Row) (x : ℝ) : ℂ := p x*A p o g x + o x*B p o g x

variable {γ : ℝ} {q : ℂ} {p o f g : Row} {x : ℝ}

theorem high_ftc {u : Row} (hc : ContinuousOn u (Ioi 0))
    (hi : ∀ y : ℝ, 0 < y → IntegrableOn u (Ioi y)) (hx : 0 < x) :
    HasDerivAt (fun y => ∫ t in Ioi y, u t) (-u x) x := by
  let c := x/2
  have h₀ : 0 < c := by unfold c; linarith
  have hc' : c ≤ x := by unfold c; linarith
  have ii : IntervalIntegrable u volume c x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc').mpr
      ((hi c h₀).mono_set Ioc_subset_Ioi_self)
  have d := intervalIntegral.integral_hasDerivAt_right ii
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc.continuousAt (lt_mem_nhds hx))
  apply (d.const_sub (∫ t in Ioi c, u t)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_interval_add_Ioi (hi c h₀)
    (hi y hy)))

theorem Pair.dAB (H : Pair γ q p o) (d : Data p o g) (hx : 0 < x) :
    HasDerivAt (A p o g) (-(o x*g x/W p o x)) x ∧
    HasDerivAt (B p o g) (p x*g x/W p o x) x := by
  have hp : ContinuousOn p (Ioi 0) :=
    fun y hy => (H.regular y hy).1.continuousAt.continuousWithinAt
  have ho : ContinuousOn o (Ioi 0) :=
    fun y hy => (H.outgoing y hy).1.continuousAt.continuousWithinAt
  have hw : ContinuousOn (W p o) (Ioi 0) :=
    fun y hy => (W_derivative H.regular H.outgoing hy).continuousAt.continuousWithinAt
  have ha : ContinuousOn (wa p o g) (Ioi 0) := (ho.mul d.smooth).div hw H.independent
  have hb : ContinuousOn (wb p o g) (Ioi 0) := (hp.mul d.smooth).div hw H.independent
  exact ⟨high_ftc ha d.high hx,intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr (d.low x hx))
    (hb.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hb.continuousAt (lt_mem_nhds hx))⟩

theorem Data.coeff_limits (d : Data p o g) :
    Tendsto (A p o g) atTop (𝓝 0) ∧ Tendsto (B p o g) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨tendsto_integral_Ioi_zero (b := fun x : ℝ => x) tendsto_id,?_⟩
  have h : IntegrableOn (wb p o g) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioc]
    exact d.low 1 one_pos
  have hh : Tendsto (B p o g) (𝓝[>] 0) (𝓝 (B p o g 0)) :=
    (intervalIntegral.continuousOn_primitive_interval h _ left_mem_uIcc).mono_left
      (nhdsWithin_le_of_mem (by rw [uIcc_of_le zero_le_one]
                                exact mem_of_superset (Ioc_mem_nhdsGT zero_lt_one)
                                  Ioc_subset_Icc_self))
  simpa only [B,intervalIntegral.integral_same] using hh

theorem Pair.green_deriv (H : Pair γ q p o) (d : Data p o g) (hx : 0 < x) :
    HasDerivAt (green p o g) (deriv p x*A p o g x + deriv o x*B p o g x) x := by
  obtain ⟨da,db⟩ := H.dAB d hx
  apply (((H.regular x hx).1.hasDerivAt.mul da).add
    ((H.outgoing x hx).1.hasDerivAt.mul db)).congr_deriv
  ring

theorem Pair.green_solves (H : Pair γ q p o) (d : Data p o g) :
    Solves γ q (green p o g) g := by
  intro y hy
  obtain ⟨da,db⟩ := H.dAB d hy
  obtain ⟨_,hp,h⟩ := H.regular y hy
  obtain ⟨_,ho,k⟩ := H.outgoing y hy
  have hh : HasDerivAt (deriv (green p o g))
      (deriv (deriv p) y * A p o g y + deriv (deriv o) y * B p o g y + g y) y := by
    apply HasDerivAt.congr_of_eventuallyEq (f := fun x =>
      deriv p x * A p o g x + deriv o x * B p o g x)
    · apply ((hp.hasDerivAt.mul da).add (ho.hasDerivAt.mul db)).congr_deriv
      have hw := H.independent y hy
      field_simp
      unfold W
      ring
    filter_upwards [lt_mem_nhds hy] with x hx
    exact (H.green_deriv d hx).deriv
  refine ⟨(H.green_deriv d hy).differentiableAt,hh.differentiableAt,?_⟩
  simp only [radialOp,Pi.zero_apply] at h k
  rw [radialOp,hh.deriv,(H.green_deriv d hy).deriv]
  unfold green
  linear_combination A p o g y*h + B p o g y*k

theorem Pair.green_frame (H : Pair γ q p o) (d : Data p o g) (hx : 0 < x) :
    left p o (green p o g) x = A p o g x ∧
    right p o (green p o g) x = B p o g x := by
  simp only [left,right,Pi.div_apply,div_eq_iff (H.independent x hx)]
  simp only [W,(H.green_deriv d hx).deriv]
  unfold green
  constructor <;> ring

theorem Pair.green_normal (H : Pair γ q p o) (d : Data p o g) :
    Normal p o (green p o g) := by
  refine ⟨d.coeff_limits.1.congr' ?_,d.coeff_limits.2.congr' ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with y hy using (H.green_frame d hy).1.symm
  · filter_upwards [self_mem_nhdsWithin] with y hy using (H.green_frame d hy).2.symm

#print axioms Pair.green_solves
#print axioms Pair.green_normal
end HBL.V7.Original29

