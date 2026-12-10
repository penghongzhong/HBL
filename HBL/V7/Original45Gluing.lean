module
public import HBL.V7.Original45Separated
public import HBL.V7.Original33Cutoff
import all HBL.V7.Original35Corrected

/-! The inputs are differentiated coefficient identities, pointwise bounds
and exterior masses. The conclusions are in the two radial energies. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace HBL.V7.Item45
open Item35 Item40 Original32

def Factor (s β p B C : ℝ) (J : ℕ) (g : ℝ → ℂ) : Prop :=
  ∃ χ f : ℝ → ℂ, g = mask χ f ∧ Cap χ B ∧ (∀ y : ℝ, 2 < y → χ y = 0) ∧
    (Cap f C ∨ ∃ (b : ℝ) (z : ℝ → ℂ), Far z s β p b C ∧ f = remainder logModes J b z)

theorem Factor.bound {s β p B C : ℝ} {J : ℕ} {g : ℝ → ℂ}
    (h : Factor s β p B C J g) (hs : 1 ≤ s) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : p ≤ β*(2*(J:ℝ)+2)) :
    valid g ∧ xNorm g ≤ 24*B*(C+farConstant J*C) := by
  obtain ⟨χ,f,rfl,hχ,hz,hf⟩ := h
  have he := farConstant_pos J
  have ht : Cap f (C+farConstant J*C) := by
    rcases hf with h | ⟨b,z,h,rfl⟩
    · intro y hy hy'
      obtain ⟨i,j,k,l,m⟩ := h y hy hy'
      exact ⟨i,j,k.trans (le_add_of_nonneg_right (by positivity)),
        l.trans (le_add_of_nonneg_right (by positivity)),m.trans (le_add_of_nonneg_right (by positivity))⟩
    intro y hy hy'
    obtain ⟨i,j,k,l,m⟩ := h.cap hs hc J hd y hy hy'
    exact ⟨i,j,k.trans (le_add_of_nonneg_left hc),l.trans (le_add_of_nonneg_left hc),
      m.trans (le_add_of_nonneg_left hc)⟩
  obtain ⟨hv,hn⟩ := mask_bound hb (by positivity) hχ hz ht
  exact ⟨hv,(xNorm_add _).trans (by linarith only [hn 1 (.inl rfl),hn 2 (.inr rfl)])⟩

structure CompactRows (d α : ℝ) (P : Shape) : Prop where
  diff : ∀ s : ℝ, 1 ≤ s → ∀ y : ℝ, 0 < y → DifferentiableAt ℝ P (s,y)
  repr : ∃ (β p B C : ℝ) (J : ℕ), 0 < β ∧ 0 < B ∧ 0 < C ∧ p ≤ β*(2*(J:ℝ)+2) ∧
    ∀ s : ℝ, 1 ≤ s → ∀ j : ℕ, j ≤ 1 → ∃ f g : ℝ → ℂ,
      Factor s β p B C J f ∧ Factor s β p B C J g ∧
      ∀ y : ℝ, 0 < y → transported d α P j s y = f y + g y

theorem h_le (f : ℝ → ℂ) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    hNorm f m ≤ xNorm f := by
  have hn (i : ℕ) : 0 ≤ energy f i := integral_nonneg (by
    intro r; unfold density; split <;> positivity)
  apply Real.sqrt_le_sqrt
  rcases hm with rfl | rfl
  · exact le_add_of_nonneg_right (hn _)
  exact le_add_of_nonneg_left (hn _)

theorem CompactRows.rows {d α : ℝ} {P : Shape} (h : CompactRows d α P) : Rows d α P := by
  obtain ⟨β,p,B,C,J,_,hb,hc,hd,hg⟩ := h.repr
  have hJ := farConstant_pos J
  refine ⟨h.diff,96*B*(C+farConstant J*C),by positivity,?_⟩
  intro s hs j hj
  obtain ⟨f,g,hf,hg',he⟩ := hg s hs j hj
  obtain ⟨vf,nf⟩ := hf.bound hs hb.le hc.le hd
  obtain ⟨vg,ng⟩ := hg'.bound hs hb.le hc.le hd
  obtain ⟨v,n⟩ := valid_add vf vg he
  exact ⟨v,fun m hm => (h_le _ m hm).trans (by linarith only [n,nf,ng])⟩

/-- Single error pieces, with no bound on the glued output as a hypothesis. -/
inductive Piece (ν A : ℝ) : Field → Prop
| compact (K d α : ℝ) (P : Shape) (hk : 1 ≤ K) (ha : 0 ≤ α) (hd : A ≤ d-α/2)
    (h : CompactRows d α P) : Piece ν A (scaled K d α P)
| outer (K d α : ℝ) (P : Shape) (hk : 1 ≤ K) (ha : 0 ≤ α) (hd : A ≤ d-α/2)
    (h : Envelopes d α P) : Piece ν A (scaled K d α P)
| kummer (χ F : ℝ → ℂ) (q θ N : ℝ)
    (hq : 0 < q) (ht : 0 ≤ θ) (hN : 0 ≤ N)
    (hc : Item33.Cutoff χ) (hf : Item33.Tail F N) (ha : A ≤ q/(2*ν)+θ*N) :
    Piece ν A (Item33.moving χ F q ν θ)
| correction (w : ℝ) (F : Field) (hw : A < w) (h : Term ν w F) : Piece ν A F

theorem Piece.estimate {ν A : ℝ} {F : Field} (hν : 1 < ν) (hA : 0 ≤ A)
    (h : Piece ν A F) : controlled F (-A) := by
  cases h with
  | compact K d α P hk ha hd h => exact scaled_control hk ha hA hd h.rows
  | outer K d α P hk ha hd h => exact scaled_control hk ha hA hd h.rows
  | kummer χ F q θ N hq ht hN hc hf ha => exact Item33.enough_depth hν hq ht hN hc hf ha
  | correction w F hw h =>
    have e := control_term (A := w) (ε := w-A) hν le_rfl (by linarith) h
    rwa [show -w+(w-A) = -A by ring] at e

def Family (ν A : ℝ) (E : Field) : Prop :=
  ∃ (n : ℕ) (G : Fin n → Field), (∀ i, Piece ν A (G i)) ∧ E = ∑ i, G i

theorem Family.control {ν A : ℝ} {E : Field} (hν : 1 < ν) (hA : 0 ≤ A)
    (h : Family ν A E) : controlled E (-A) := by
  obtain ⟨n,G,hg,rfl⟩ := h
  exact controlled_sum Finset.univ G (fun i _ => (hg i).estimate hν hA)

def errorBound (E : Field) (A : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
    xNorm (timeJet E 0 s) + xNorm (timeJet E 1 s) ≤ C*s^(-A)

theorem both {A : ℝ} {E : Field} (h : controlled E (-A)) : errorBound E A := by
  obtain ⟨_,C,hc,hb⟩ := h
  refine ⟨C+C,by positivity,fun s hs => ?_⟩
  rw [add_mul]
  exact add_le_add (hb s hs 0 (by decide)).2 (hb s hs 1 (by decide)).2

theorem original45_gluing {ν A : ℝ} (hν : 1 < ν) (hA : 0 ≤ A)
    {L M K R : Field} (hl : Family ν A L) (hm : Family ν A M)
    (hk : Family ν A K) (hr : Family ν A R) :
    errorBound L A ∧ errorBound M A ∧ errorBound K A ∧ errorBound R A ∧
    controlled (L+M+K+R) (-A) ∧ errorBound (L+M+K+R) A := by
  have a := hl.control hν hA
  have b := hm.control hν hA
  have c := hk.control hν hA
  have d := hr.control hν hA
  have h := controlled_add (controlled_add (controlled_add a b) c) d
  exact ⟨both a, both b, both c, both d, h, both h⟩

#print axioms Factor.bound
#print axioms CompactRows.rows
#print axioms Piece.estimate
#print axioms original45_gluing
end HBL.V7.Item45
