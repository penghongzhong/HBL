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

variable {γ : ℝ} {q : ℂ} {p o g ζ P : Row}

/-- The source is corrected *before* computing the Green integrals. -/
def full (γ : ℝ) (q : ℂ) (p o g ζ P : Row) (x : ℝ) : ℂ :=
  ζ x*P x + green p o (corrected γ q g ζ P) x

theorem subtract {f : Row} (hz : Twice ζ) (hp : Twice P) (hf : Solves γ q f g) :
    Solves γ q (fun x => f x - ζ x*P x) (corrected γ q g ζ P) := by
  let t (x : ℝ) := ζ x*P x
  have ht : Twice t := (local_product γ q hz hp).1
  intro y hy
  obtain ⟨a,b,c⟩ := hf y hy
  obtain ⟨u,v⟩ := ht y hy
  have d₁ : HasDerivAt (fun x => f x-t x) (deriv f y-deriv t y) y :=
    a.hasDerivAt.sub u.hasDerivAt
  have d₂ : HasDerivAt (deriv (fun x => f x-t x))
      (deriv (deriv f) y-deriv (deriv t) y) y := by
    apply (b.hasDerivAt.sub v.hasDerivAt).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with x hx
    exact ((hf x hx).1.hasDerivAt.sub (ht x hx).1.hasDerivAt).deriv
  refine ⟨d₁.differentiableAt,d₂.differentiableAt,?_⟩
  rw [corrected_eq γ q g hz hp hy,←c]
  change radialOp γ q (fun x => f x - t x) y = radialOp γ q f y - radialOp γ q t y
  rw [radialOp,d₁.deriv,d₂.deriv,radialOp,radialOp]
  ring

theorem original29_green (H : Pair γ q p o) (hz : Twice ζ) (hp : Twice P)
    (d : Data p o (corrected γ q g ζ P)) :
    let F := full γ q p o g ζ P
    Solves γ q F g ∧
    Normal p o (fun x => F x - ζ x*P x) ∧
    (∀ f : Row, Solves γ q f g → Normal p o (fun x => f x - ζ x*P x) →
      EqOn f F (Ioi 0)) ∧
    (∀ x : ℝ, ζ x = 0 → F x = green p o (corrected γ q g ζ P) x) := by
  dsimp only
  have hn : (fun x => full γ q p o g ζ P x - ζ x * P x) = green p o (corrected γ q g ζ P) := by
    ext x
    simp only [full,add_sub_cancel_left]
  refine ⟨reassemble γ q g hz hp (H.green_solves d),hn.symm ▸ H.green_normal d,?_,?_⟩
  · intro f hf hnf y hy
    have h := H.unique (subtract hz hp hf) (H.green_solves d) hnf (H.green_normal d) hy
    exact sub_eq_iff_eq_add'.mp h
  intro y hy
  simp only [full,hy,zero_mul,zero_add]

/-- The finite singular subtraction from item 27 supplies the actual local
counterterm. All following conditions are on the source and the frame. -/
theorem finite_green (H : Pair γ q p o) {ι : Type*} (s : Finset ι)
    (a σ : ι → ℂ) (l : ι → ℕ) (G G_reg ζ : Row) (r : ℝ) (hr : 0 < r)
    (hz : Twice ζ)
    (hone : ∀ y : ℝ, 0 < y → y < r → ζ y = 1)
    (hzero : ∀ y : ℝ, 2 ≤ y → ζ y = 0)
    (hnear : ∀ y : ℝ, 0 < y → y < r →
      G y = (∑ i ∈ s, a i * ((y:ℂ)^(σ i) * (Real.log y : ℂ)^(l i))) + G_reg y) :
    ∃ P : Row, Twice P ∧
      (∀ y : ℝ, 0 < y → radialOp γ q P y =
        ∑ i ∈ s, a i * ((y:ℂ)^(σ i) * (Real.log y : ℂ)^(l i))) ∧
      (∀ y : ℝ, 0 < y → y < r → corrected γ q G ζ P y = G_reg y) ∧
      (∀ y : ℝ, 2 < y → corrected γ q G ζ P y = G y) ∧
      (Data p o (corrected γ q G ζ P) →
        let F := full γ q p o G ζ P
        Solves γ q F G ∧ Normal p o (fun x => F x - ζ x*P x) ∧
        (∀ f : Row, Solves γ q f G → Normal p o (fun x => f x - ζ x*P x) →
          EqOn f F (Ioi 0)) ∧
        ∀ y : ℝ, 2 ≤ y → F y = green p o (corrected γ q G ζ P) y) := by
  obtain ⟨P,hP,_,heq,_,h₀,hInf,_⟩ :=
    localized_subtraction γ q s a σ l G G_reg ζ r hr hz hone hzero hnear
  refine ⟨P,hP,heq,h₀,hInf,?_⟩
  intro d
  obtain ⟨hu,hv,hw,hh⟩ := original29_green H hz hP d
  exact ⟨hu,hv,hw,fun y hy => hh y (hzero y hy)⟩

#print axioms original29_green
#print axioms finite_green
end HBL.V7.Original29

