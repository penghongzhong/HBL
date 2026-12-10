module
public import HBL.V7.Original45Gluing
import all HBL.V7.Original35Corrected
/-! Physical residual rescaling in the same norm and at the same time
as the finite-correction and gluing arguments. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item46
open Item36 (dilate)
open Item35 Item40 Item45 Original38

/-- E(s,r) is the physical residual at physical time t(s), divided by
the intended decay (2νs)^(-B). -/
def physical (ν B : ℝ) (E : Shape) (s r : ℝ) :=
  (((2*ν*s)^(-B) : ℝ) : ℂ) * E (s,r)

def pulled (ν B : ℝ) (E : Shape) (s R : ℝ) :=
  ((lengthScale ν s ^ ((5:ℝ)/2) : ℝ) : ℂ) *
    physical ν B E s (lengthScale ν s * R)

theorem pull_eq {ν s : ℝ} (hν : 1 < ν) (hs : 0 < s) (B : ℝ) (E : Shape) :
    pulled ν B E s = scaled (2*ν) (B+5/2*exponent ν) (exponent ν) E s := by
  have hv : 0 < ν := by linarith
  have hx : 0 < 2*ν*s := by positivity
  funext R
  unfold pulled physical lengthScale scaled
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.rpow_mul hx.le,← Real.rpow_add hx,
    show -exponent ν * (5/2) + -B = -(B+5/2*exponent ν) by ring]

theorem transport_formula (E : Shape) (d a s r : ℝ) :
    transported d a E 1 s r = -(d:ℂ)*E (s,r) +
      fderiv ℝ E (s,r) (s,0) - (a:ℂ)*fderiv ℝ E (s,r) (0,r) := by
  have h : (s,-a*r) = (s,(0:ℝ)) - a • ((0:ℝ),r) := by
    ext <;> simp
  rw [transported,ite_eq_right (by decide : (1:ℕ) ≠ 0),h,map_sub,
    ContinuousLinearMap.map_smul,Complex.real_smul,add_sub_assoc]

/-- Exact powers for j=0,1. In particular the second physical derivative
in the input is multiplied by L³ rather than by L². -/
theorem pull_rates {ν B s : ℝ} {E : Shape} (hν : 1 < ν) (hs : 1 ≤ s)
    (h : Rows (B+5/2*exponent ν) (exponent ν) E) (j : ℕ) (hj : j ≤ 1) :
    let f := transported (B+5/2*exponent ν) (exponent ν) E j s
    let g := timeJet (pulled ν B E) j s
    valid g ∧
    hNorm g 1 = (2*ν*s)^(-B-2*exponent ν) * hNorm f 1 ∧
    hNorm g 2 = (2*ν*s)^(-B-3*exponent ν) * hNorm f 2 := by
  have hv : 0 < 2*ν := by linarith
  have hp : 0 < s := by linarith
  have hx : 1 ≤ 2*ν*s := by nlinarith
  let d := B+5/2*exponent ν
  let a := exponent ν
  let f := transported d a E j s
  let u := dilate f ((2*ν*s)^(-d)) ((2*ν*s)^(-a))
  have he : EqOn (timeJet (pulled ν B E) j s) u (Ioi 0) := by
    intro R hR
    have hpos : 0 < R := hR
    have hE := h.diff s hs ((2*ν*s)^(-a)*R) (by positivity)
    have htr := (transport (d := d) (α := a) (r := R) hp hv hE).2 j
    have eq : (fun t => pulled ν B E t R) =ᶠ[𝓝 s] fun t => scaled (2*ν) d a E t R := by
      filter_upwards [Ioi_mem_nhds hp] with t ht using congrFun (pull_eq hν ht B E) R
    apply Eq.trans _ htr
    unfold timeJet
    split
    · exact eq.eq_of_nhds
    rw [eq.deriv_eq]
  obtain ⟨_,_,hh⟩ := h.finite
  obtain ⟨hu,hu1,hu2⟩ := scale_pair (α := a) (d := d) hx (hh s hs j hj).1
  have hn (m : ℕ) : hNorm (timeJet (pulled ν B E) j s) m = hNorm u m := by
    unfold hNorm energy
    congr 1
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hh := he.eventuallyEq_of_mem (Ioi_mem_nhds hr)
    rw [density,density,hh.deriv.deriv_eq,hh.deriv_eq]
  refine ⟨(localize he hu).1,(hn 1).trans (hu1.trans ?_),(hn 2).trans (hu2.trans ?_)⟩
  · rw [show -d+a/2 = -B-2*exponent ν by unfold d a; ring]
  rw [show -d-a/2 = -B-3*exponent ν by unfold d a; ring]

theorem residual {ν B A : ℝ} {E : Shape} (hν : 1 < ν) (hA : 0 ≤ A)
    (ht : A ≤ B+2*exponent ν) (h : Rows (B+5/2*exponent ν) (exponent ν) E) :
    controlled (pulled ν B E) (-A) ∧ errorBound (pulled ν B E) A := by
  have hc := scaled_control (K := 2*ν) (by linarith)
    (show 0 ≤ exponent ν by linarith [(exponent_range hν).2.1]) hA (by linarith) h
  have he : controlled (pulled ν B E) (-A) := by
    apply Item33.controlled_transfer hc
    intro s hs r _
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with t ht' using
      congrFun (pull_eq hν ht' B E) r
  exact ⟨he,both he⟩

#print axioms transport_formula
#print axioms pull_rates
#print axioms residual
end HBL.V7.Item46
