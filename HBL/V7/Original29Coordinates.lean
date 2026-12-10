module
public import HBL.V7.Original27Localized
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import all HBL.V7.Original27Localized
import all HBL.V7.Original27Resonance
import all HBL.V7.Original22Frobenius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Complex HBL.V7.Original22 HBL.V7.Original27
open scoped Topology
namespace HBL.V7.Original29

abbrev Row := ℝ → ℂ

def W (u v : Row) (x : ℝ) : ℂ := u x * deriv v x - deriv u x * v x

structure Pair (γ : ℝ) (q : ℂ) (p o : Row) : Prop where
  regular : Solves γ q p 0
  outgoing : Solves γ q o 0
  independent : ∀ x : ℝ, 0 < x → W p o x ≠ 0

def left (p o f : Row) : Row := W f o / W p o
def right (p o f : Row) : Row := W p f / W p o

/-- Normalization eliminates the algebraic coordinate at infinity and
the singular coordinate at zero, in the specified homogeneous frame. -/
def Normal (p o f : Row) : Prop :=
  Tendsto (left p o f) atTop (𝓝 0) ∧ Tendsto (right p o f) (𝓝[>] 0) (𝓝 0)

variable {γ : ℝ} {q : ℂ} {p o f g : Row} {x : ℝ}

def drift (x : ℝ) : ℂ := 2/(x:ℂ) + I/2*(x:ℂ)

theorem W_derivative {a b : Row} (ha : Solves γ q p a) (hb : Solves γ q o b)
    (hx : 0 < x) :
    HasDerivAt (W p o) (p x*b x - a x*o x - drift x*W p o x) x := by
  obtain ⟨u,v,h⟩ := ha x hx
  obtain ⟨s,t,k⟩ := hb x hx
  have hh := (u.hasDerivAt.mul t.hasDerivAt).sub (v.hasDerivAt.mul s.hasDerivAt)
  apply hh.congr_deriv
  unfold radialOp at h k
  unfold W drift
  linear_combination p x*k - o x*h

theorem Pair.left_derivative (B : Pair γ q p o) (hf : Solves γ q f g) (hx : 0 < x) :
    HasDerivAt (left p o f) (-(o x*g x/W p o x)) x := by
  have h := B.independent x hx
  have H := (W_derivative hf B.outgoing hx).div (W_derivative B.regular B.outgoing hx) h
  apply H.congr_deriv
  simp only [Pi.zero_apply]
  field_simp
  ring

theorem Pair.right_derivative (B : Pair γ q p o) (hf : Solves γ q f g) (hx : 0 < x) :
    HasDerivAt (right p o f) (p x*g x/W p o x) x := by
  have h := B.independent x hx
  have H := (W_derivative B.regular hf hx).div (W_derivative B.regular B.outgoing hx) h
  apply H.congr_deriv
  simp only [Pi.zero_apply]
  field_simp
  ring

theorem Pair.recover (B : Pair γ q p o) (f : Row) (hx : 0 < x) :
    f x = p x * left p o f x + o x * right p o f x := by
  have h := B.independent x hx
  simp only [left,right, Pi.div_apply]
  field_simp
  unfold W
  ring

theorem pin {l : Filter ℝ} [l.NeBot] {u v d : Row}
    (hu : ∀ x : ℝ, 0 < x → HasDerivAt u (d x) x)
    (hv : ∀ x : ℝ, 0 < x → HasDerivAt v (d x) x)
    (hl : ∀ᶠ x in l, 0 < x)
    (tu : Tendsto u l (𝓝 0)) (tv : Tendsto v l (𝓝 0)) :
    EqOn u v (Ioi 0) := by
  have h : EqOn (deriv u) (deriv v) (Ioi 0) :=
    fun y hy => (hu y hy).deriv.trans (hv y hy).deriv.symm
  obtain ⟨c,hc⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi
    (fun y hy => (hu y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hv y hy).differentiableAt.differentiableWithinAt) h
  have hh : (fun y => v y+c) =ᶠ[l] u := hl.mono (fun y hy => (hc hy).symm)
  have he : (0:ℂ) + c = 0 := tendsto_nhds_unique ((tv.add_const c).congr' hh) tu
  rw [zero_add] at he
  intro y hy
  simpa only [he,add_zero] using hc hy

theorem Pair.unique (B : Pair γ q p o) {u v : Row}
    (hu : Solves γ q u g) (hv : Solves γ q v g) (h : Normal p o u) (k : Normal p o v) :
    EqOn u v (Ioi 0) := by
  have hl := pin (d := fun x => -(o x*g x/W p o x))
    (fun _ hx => B.left_derivative hu hx) (fun _ hx => B.left_derivative hv hx)
    (eventually_gt_atTop 0) h.1 k.1
  have hr := pin (l := 𝓝[>] (0:ℝ)) (d := fun x => p x*g x/W p o x)
    (fun _ hx => B.right_derivative hu hx) (fun _ hx => B.right_derivative hv hx)
    self_mem_nhdsWithin h.2 k.2
  intro y hy
  exact (B.recover u hy).trans (by rw [hl hy,hr hy]; exact (B.recover v hy).symm)

#print axioms W_derivative
#print axioms Pair.unique
end HBL.V7.Original29

