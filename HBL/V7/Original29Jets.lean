module
public import HBL.V7.Original29Moments
public import HBL.V7.Original29Inversion
public import HBL.V7.Original36Endpoint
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

variable {γ : ℝ} {q : ℂ} {p o f g T : Row} {x : ℝ}
abbrev d₂ (f : Row) := deriv (deriv f)
abbrev d₃ (f : Row) := deriv (d₂ f)

structure Three (f : Row) extends Item36.Regular f where
  ddd : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (d₂ f) x
  c3 : ContinuousOn (d₃ f) (Ioi 0)

structure Inputs (p o g : Row) extends Data p o g where
  regP : Three p
  regO : Three o
  dg : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ g x
  cg : ContinuousOn (deriv g) (Ioi 0)

def third (p o g : Row) (x : ℝ) : ℂ :=
  deriv g x - d₂ p x * wa p o g x + d₂ o x * wb p o g x

theorem Pair.second (H : Pair γ q p o) (d : Data p o g) (hx : 0 < x) :
    d₂ (green p o g) x = d₂ p x*A p o g x + d₂ o x*B p o g x + g x := by
  have hp := (H.regular x hx).2.2
  have ho := (H.outgoing x hx).2.2
  have hu := (H.green_solves d x hx).2.2
  simp only [radialOp,Pi.zero_apply] at hp ho hu
  rw [(H.green_deriv d hx).deriv] at hu
  change deriv (deriv (green p o g)) x + _ + _ + _ = g x at hu
  have he : green p o g x = p x*A p o g x + o x*B p o g x := rfl
  rw [he] at hu
  unfold d₂
  linear_combination hu - A p o g x*hp - B p o g x*ho

theorem Pair.third_deriv (H : Pair γ q p o) (d : Inputs p o g) (hx : 0 < x) :
    HasDerivAt (d₂ (green p o g))
      (d₃ p x*A p o g x + d₃ o x*B p o g x + third p o g x) x := by
  obtain ⟨da,db⟩ := H.dAB d.toData hx
  have h := (((d.regP.ddd x hx).hasDerivAt.mul da).add
    ((d.regO.ddd x hx).hasDerivAt.mul db)).add (d.dg x hx).hasDerivAt
  apply h.congr_deriv ?_ |>.congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds hx] with t ht using H.second d.toData ht
  unfold d₃ third wa wb
  ring

theorem Pair.third_cont (H : Pair γ q p o) (d : Inputs p o g) :
    ContinuousOn (third p o g) (Ioi 0) := by
  have hp : ContinuousOn p (Ioi 0) :=
    fun y hy => (H.regular y hy).1.continuousAt.continuousWithinAt
  have ho : ContinuousOn o (Ioi 0) :=
    fun y hy => (H.outgoing y hy).1.continuousAt.continuousWithinAt
  have hw : ContinuousOn (W p o) (Ioi 0) :=
    fun y hy => (W_derivative H.regular H.outgoing hy).continuousAt.continuousWithinAt
  have ha : ContinuousOn (wa p o g) (Ioi 0) := (ho.mul d.smooth).div hw H.independent
  have hb : ContinuousOn (wb p o g) (Ioi 0) := (hp.mul d.smooth).div hw H.independent
  have cp : ContinuousOn (d₂ p) (Ioi 0) :=
    fun y hy => (d.regP.ddd y hy).continuousAt.continuousWithinAt
  have co : ContinuousOn (d₂ o) (Ioi 0) :=
    fun y hy => (d.regO.ddd y hy).continuousAt.continuousWithinAt
  exact (d.cg.sub (cp.mul ha)).add (co.mul hb)

theorem Pair.green_three (H : Pair γ q p o) (d : Inputs p o g) :
    Three (green p o g) := by
  have ha : ContinuousOn (A p o g) (Ioi 0) :=
    fun y hy => (H.dAB d.toData hy).1.continuousAt.continuousWithinAt
  have hb : ContinuousOn (B p o g) (Ioi 0) :=
    fun y hy => (H.dAB d.toData hy).2.continuousAt.continuousWithinAt
  have h := H.green_solves d.toData
  refine ⟨⟨fun y hy => (h y hy).1,fun y hy => (h y hy).2.1⟩,
    fun _ hy => (H.third_deriv d hy).differentiableAt,?_⟩
  apply (((d.regP.c3.mul ha).add (d.regO.c3.mul hb)).add (H.third_cont d)).congr
  exact fun _ hy => (H.third_deriv d hy).deriv

theorem Three.sub_jet (h : Three f) (k : Three T) (hx : 0 < x) :
    HasDerivAt (f-T) (deriv f x - deriv T x) x ∧
    HasDerivAt (deriv (f-T)) (d₂ f x - d₂ T x) x ∧
    HasDerivAt (d₂ (f-T)) (d₃ f x - d₃ T x) x := by
  have h₁ (y : ℝ) (hy : 0 < y) : HasDerivAt (f-T) (deriv f y - deriv T y) y :=
    (h.d y hy).hasDerivAt.sub (k.d y hy).hasDerivAt
  have h₂ (y : ℝ) (hy : 0 < y) :
      HasDerivAt (deriv (f-T)) (d₂ f y - d₂ T y) y := by
    apply ((h.dd y hy).hasDerivAt.sub (k.dd y hy).hasDerivAt).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with z hz using (h₁ z hz).deriv
  refine ⟨h₁ x hx,h₂ x hx,?_⟩
  apply ((h.ddd x hx).hasDerivAt.sub (k.ddd x hx).hasDerivAt).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with z hz using (h₂ z hz).deriv

theorem Three.sub (h : Three f) (k : Three T) : Three (f-T) := by
  refine ⟨⟨fun _ hy => (h.sub_jet k hy).1.differentiableAt,
    fun _ hy => (h.sub_jet k hy).2.1.differentiableAt⟩,
    fun _ hy => (h.sub_jet k hy).2.2.differentiableAt,?_⟩
  exact (h.c3.sub k.c3).congr (fun _ hy => (h.sub_jet k hy).2.2.deriv)

#print axioms Pair.second
#print axioms Pair.third_deriv
#print axioms Pair.green_three
#print axioms Three.sub
end HBL.V7.Original29

