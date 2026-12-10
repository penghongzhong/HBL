module
public import HBL.V7.Original29Jets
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

variable {γ : ℝ} {q : ℂ} {p o g u T : Row} {x : ℝ}

/-- Absolute source integrals and the prescribed comparison row control
the first three ordinary derivatives of the endpoint-subtracted inverse. -/
def Bounds (p o g u T : Row) (x a b c d : ℝ) : Prop :=
  major p o g u (p x) (o x) 0 (T x) x ≤ a ∧
  major p o g u (deriv p x) (deriv o x) 0 (deriv T x) x ≤ b ∧
  major p o g u (d₂ p x) (d₂ o x) (g x) (d₂ T x) x * x ≤ c ∧
  major p o g u (d₃ p x) (d₃ o x) (third p o g x) (d₃ T x) x * x^2 ≤ d

theorem kernel_bound (H : Pair γ q p o) (d : Inputs p o g)
    (e : Balanced p o g u) (h : Three T) (hx : 0 < x) :
    let f := green p o g - T
    ‖f x‖ ≤ major p o g u (p x) (o x) 0 (T x) x ∧
    ‖deriv f x‖ ≤ major p o g u (deriv p x) (deriv o x) 0 (deriv T x) x ∧
    ‖d₂ f x‖ ≤ major p o g u (d₂ p x) (d₂ o x) (g x) (d₂ T x) x ∧
    ‖d₃ f x‖ ≤ major p o g u (d₃ p x) (d₃ o x) (third p o g x) (d₃ T x) x := by
  obtain ⟨h₁,h₂,h₃⟩ := (H.green_three d).sub_jet h hx
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Pi.sub_apply,green,add_zero] using
      majorizes d.toData e (p x) (o x) 0 (T x) hx
  · rw [h₁.deriv,(H.green_deriv d.toData hx).deriv]
    simpa only [add_zero] using majorizes d.toData e (deriv p x) (deriv o x) 0 (deriv T x) hx
  · change ‖deriv (deriv (green p o g - T)) x‖ ≤ _
    rw [h₂.deriv,H.second d.toData hx]
    exact majorizes d.toData e _ _ _ _ hx
  · change ‖deriv (d₂ (green p o g - T)) x‖ ≤ _
    have ht : d₃ (green p o g) x =
        d₃ p x*A p o g x + d₃ o x*B p o g x + third p o g x := (H.third_deriv d hx).deriv
    rw [h₃.deriv,ht]
    exact majorizes d.toData e _ _ _ _ hx

def Weighted (p o g u T : Row) (d₀ C : ℝ) (L : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → Bounds p o g u T x
    (C*(x+1)^(-d₀)*(1+Real.log (x+1))^L)
    (C*(x+1)^(1-d₀)*(1+Real.log (x+1))^L)
    (C*(x+1)^(3-d₀)*(1+Real.log (x+1))^L)
    (C*(x+1)^(5-d₀)*(1+Real.log (x+1))^L)

theorem output_symbol {d₀ C : ℝ} {L : ℕ} (H : Pair γ q p o) (d : Inputs p o g)
    (e : Balanced p o g u) (h : Three T) (w : Weighted p o g u T d₀ C L) :
    Item36.LogOscSymbol (green p o g - T) d₀ C L := by
  have hf := (H.green_three d).sub h
  refine ⟨hf.toRegular,hf.ddd,hf.c3,?_⟩
  intro y hy
  obtain ⟨a,b,c,k⟩ := kernel_bound H d e h hy
  obtain ⟨a',b',c',k'⟩ := w y hy
  exact ⟨a.trans a',b.trans b',(mul_le_mul_of_nonneg_right c hy.le).trans c',
    (mul_le_mul_of_nonneg_right k (sq_nonneg y)).trans k'⟩

/-- A single theorem passes from the corrected source and an independent
homogeneous pair to the unique normalized solution of the original equation,
then to the time-differentiated X₂ bound in the filtration of item 36. -/
theorem original29_to_36 {ν Q C : ℝ} {L : ℕ} {ζ P G : Row}
    (hν : 1 < ν) (hQ : ν/2 ≤ Q) (hC : 0 < C)
    (H : Pair γ Q p o) (hz : Twice ζ) (hp : Twice P)
    (d : Inputs p o (corrected γ Q G ζ P))
    (e : Balanced p o (corrected γ Q G ζ P) u) (h : Three T)
    (w : Weighted p o (corrected γ Q G ζ P) u T (2*Q+5/2+2) C L) :
    let F := full γ Q p o G ζ P
    let f := fun x => F x - ζ x*P x - T x
    Solves γ Q F G ∧ Normal p o (fun x => F x - ζ x*P x) ∧
    (∀ v : Row, Solves γ Q v G → Normal p o (fun x => v x - ζ x*P x) →
      EqOn v F (Ioi 0)) ∧
    Item36.LogOscSymbol f (2*Q+5/2+2) C L ∧ Item36.Endpoint f ∧
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 1 ≤ s → ∀ j : ℕ, j ≤ 1 →
      Item36.radial (Item36.jet f Q ν j s) ∧
      Item35.xNorm (Item36.jet f Q ν j s) ≤ D * s ^ (-(Q/(2*ν))) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := original29_green H hz hp d.toData
  let f : Row := fun x => full γ Q p o G ζ P x - ζ x*P x - T x
  have he : f = green p o (corrected γ Q G ζ P) - T := by
    ext y
    simp only [f,full,Pi.sub_apply,add_sub_cancel_left]
  have hf : Item36.LogOscSymbol f (2*Q+5/2+2) C L := by
    rw [he]
    exact output_symbol H d e h w
  obtain ⟨D,hD,hj⟩ := Item36.one_term_to_filtration hf hC hν hQ
  exact ⟨h₁,h₂,h₃,hf,Item36.one_term_log hf hC hν hQ,D,hD,
    fun s hs j hj' => (hj s hs j hj').2⟩

#print axioms kernel_bound
#print axioms output_symbol
#print axioms original29_to_36
end HBL.V7.Original29

