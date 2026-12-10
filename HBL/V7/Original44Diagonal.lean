module
public import HBL.V7.Original44Phase

/-! Invert one normalized row, reading the higher logarithmic degree
in the zero channel as part of the source. -/
@[expose] public section
noncomputable section
open Complex Filter
open scoped Topology
namespace HBL.V7.Item44.Slot

def D (x : Slot) (γ : ℝ) (g : Row) (r : ℝ) :=
  if x.k = -1 then euler (x.a γ) g r
  else if x.k = 0 then x.z*g r
  else leading x.k 1 (g r) r

def normed (x : Slot) (γ : ℝ) (p : Row) (b : ℂ) (g : Row) :=
  blank g ∧ (x.k = -1 → (∀ r : ℝ, 0 < r → DifferentiableAt ℝ g r) ∧
    Tendsto (coord (x.a γ) b p g) (𝓝[>] 0) (𝓝 0))

def answer (x : Slot) (γ : ℝ) (p : Row) (b : ℂ) (F g : Row) :=
  x.normed γ p b g ∧ ∀ r : ℝ, 0 < r → x.D γ g r = F r

variable {x : Slot} {γ : ℝ} {p F : Row} {b : ℂ}

theorem euler_iff (h : x.k = -1) (g : Row) :
    x.answer γ p b F g ↔ EulerRow (x.a γ) b p F g := by
  simp only [answer,normed,h,forall_const,D,ite_true]
  exact ⟨fun ⟨⟨v,d,t⟩,e⟩ => ⟨v,d,e,t⟩,fun a => ⟨⟨a.van,a.diff,a.trace⟩,a.eqn⟩⟩

def algebra (x : Slot) (r : ℝ) (u : ℂ) :=
  if x.k = 0 then x.z*u else leading x.k 1 u r

theorem algebra_inverse (hx : 0 < x.w) (hk : x.k ≠ -1) {r : ℝ} (hr : 0 < r) (f : ℂ) :
    ∃! u, x.algebra r u = f := by
  by_cases hn : x.k = 0
  · simp only [algebra,hn,ite_true]
    refine ⟨f/x.z,mul_div_cancel₀ _ (z_ne hx),fun u hu => ?_⟩
    exact mul_left_cancel₀ (z_ne hx) (hu.trans (mul_div_cancel₀ _ (z_ne hx)).symm)
  simp only [algebra,ite_eq_right hn]
  exact generic_inverse (by exact_mod_cast hn) (by exact_mod_cast hk)
    (Complex.ofReal_ne_zero.mpr hr.ne') f

theorem invert (hx : 0 < x.w) (h : x.k = -1 → Source (x.a γ) p F) (b : ℂ) :
    ∃! g, x.answer γ p b F g := by
  by_cases hk : x.k = -1
  · exact ⟨inverseEuler _ b _ _,(euler_iff hk _).mpr (inverse_spec (h hk) b),
      fun g hg => ((euler_iff hk _).mp hg).identify (h hk)⟩
  have ha (r : ℝ) (hr : 0 < r) := algebra_inverse hx hk hr (F r)
  let g : Row := fun r => if hr : 0 < r then (ha r hr).choose else 0
  have hg : x.answer γ p b F g := by
    refine ⟨⟨fun r hr => dite_eq_right (not_lt.mpr hr),fun hn => (hk hn).elim⟩,?_⟩
    intro r hr
    simp only [D,ite_eq_right hk,g,dite_eq_left hr]
    exact (ha r hr).choose_spec.1
  refine ⟨g,hg,?_⟩
  intro u hu
  funext r
  by_cases hr : 0 < r
  · have he := hu.2 r hr
    simp only [D,ite_eq_right hk] at he
    dsimp only [g]
    rw [dite_eq_left hr]
    exact (ha r hr).choose_spec.2 _ he
  · exact (hu.1.1 r (le_of_not_gt hr)).trans (hg.1.1 r (le_of_not_gt hr)).symm

#print axioms algebra_inverse
#print axioms invert

end HBL.V7.Item44.Slot
