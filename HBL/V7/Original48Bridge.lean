import HBL.V7.Original48Trichotomy
import HBL.V7.Original48Links

/-! A direct construction of the two kernels used in item 49 from
the diagonal bounds of item 48. -/
noncomputable section
open Real
namespace HBL.V7.Item48

variable {S μ e₀ K A B L m : ℝ}
variable {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {c : ℝ → ℝ}

theorem split_of_trichotomy (b : Block E X S L) (z : Block E Pair S L)
    (p n : Block E ℝ S L)
    (hS : 0 < S) (hA : 0 < A) (hB : 0 < B) (hK : 1 ≤ K)
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (he : 0 < e₀/2)
    (C : Center Y S μ K A B (fun s t => b.flow s t))
    (H : Threshold S μ K c (fun s t => z.flow s t))
    (P : Channel S (e₀/2) (fun s t => p.flow s t) false)
    (N : Channel S (e₀/2) (fun s t => n.flow s t) true) :
    ∃ D : ℝ, 0 < D ∧ ∀ m > μ, ∀ R ≥ S, 2*m-μ ≤ (e₀/2)*R →
    ∃ F : Item49.Split E R m μ (e₀/2) (splitCost D L),
      F.U = (fun s t => b.transfer s t + z.transfer s t + p.transfer s t) ∧
      F.V = n.transfer := by
  obtain ⟨D,hD,hd⟩ := original48_corrected hS hA hB hK C H P N
  have h (u v : ℝ) (hu : S ≤ u) (hv : u ≤ v) (x : E) :=
    combine_blocks b z p n hL hD hS hμ he (fun s hs t ht => by
      obtain ⟨hc,_,hz,_,hp,hn⟩ := hd s hs t ht
      exact ⟨hc,hz,hp,hn⟩) hu hv x
  refine ⟨D,hD,?_⟩
  intro m hm R hR late
  let F : Item49.Split E R m μ (e₀/2) (splitCost D L) :=
    { hS := hS.trans_le hR, hc := by unfold splitCost; positivity
      hμ, hm, he, late
      U := fun s t => b.transfer s t + z.transfer s t + p.transfer s t
      V := n.transfer
      terminal := fun _ hs _ ht x => (h _ _ (hR.trans hs) ht x).1
      stable := fun _ hs _ ht x => (h _ _ (hR.trans hs) ht x).2 }
  exact ⟨F,rfl,rfl⟩

#print axioms split_of_trichotomy
end HBL.V7.Item48
