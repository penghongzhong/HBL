module
public import HBL.V7.Original44Sources

/-! Finite recursion by increasing real weight, then decreasing logarithmic
degree. Invertibility in the Euler channel needs source tests only after
all preceding equations have been imposed. -/
@[expose] public section
noncomputable section
open scoped Classical
open Complex
namespace HBL.V7.Item44.System

variable {S : Finset Slot} (P : System S)

def Down (S U : Finset Slot) :=
  (U ⊆ S) ∧ ∀ x ∈ U, ∀ y ∈ S, y.rank < x.rank → y ∈ U

def Complete (u : Table) :=
  (∀ x ∉ S, u x = 0) ∧ ∀ x ∈ S, P.solved u x

theorem sweep (h : P.valid) (U : Finset Slot) (hu : Down S U) :
    ∃ u : Table, (∀ x ∉ U, u x = 0) ∧ ∀ x ∈ U, P.solved u x := by
  induction U using Finset.induction_on_max_value Slot.rank with
  | empty => exact ⟨0,fun _ _ => rfl,by simp⟩
  | insert x t hx hm ih =>
    have hsub : t ⊆ S := fun _ hy => hu.1 (Finset.mem_insert_of_mem hy)
    have less (y : Slot) (hy : y ∈ S) (hlt : y.rank < x.rank) : y ∈ t := by
      have he : y ≠ x := fun e => hlt.ne (congrArg Slot.rank e)
      exact (Finset.mem_insert.mp
        (hu.2 x (Finset.mem_insert_self _ _) y hy hlt)).resolve_left he
    have ht : Down S t :=
      ⟨hsub,fun y hy z hz hlt => less z hz (hlt.trans_le (hm y hy))⟩
    obtain ⟨u,hz,hs⟩ := ih ht
    have hxS := hu.1 (Finset.mem_insert_self _ _)
    have hf := fun hk => h x hxS hk u (fun y hy ht' => hs y (less y hy ht'))
    obtain ⟨g,hg,_⟩ := Slot.invert (P.pos _ hxS) hf (P.trace x)
    let v := Function.update u x g
    have he (y : Slot) (hy : y ≠ x) : v y = u y := Function.update_of_ne hy _ _
    have hv (y : Slot) (hy : y.rank < x.rank) : v y = u y :=
      he y (fun e => hy.ne (congrArg Slot.rank e))
    refine ⟨v,?_,?_⟩
    · intro y hy
      rw [Finset.mem_insert,not_or] at hy
      exact (he y hy.1).trans (hz y hy.2)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · unfold solved
      rw [P.rhs_congr v u _ (fun z _ hlt => hv z hlt),show v y = g from Function.update_self _ _ _]
      exact hg
    · have hn : y ≠ x := fun e => hx (e ▸ hy)
      exact (P.solved_congr v u y (he y hn)
        (fun z _ hlt => hv z (hlt.trans_le (hm y hy)))).mpr (hs y hy)

theorem unique (h : P.valid) {u v : Table} (hu : P.Complete u) (hv : P.Complete v) :
    u = v := by
  funext x
  by_cases hxs : x ∈ S
  · by_contra hn
    let t := S.filter fun y => u y ≠ v y
    have ht : t.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hxs,hn⟩⟩
    obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image t Slot.rank ht
    obtain ⟨hys,hn'⟩ := Finset.mem_filter.mp hy
    have he : P.rhs v y = P.rhs u y := by
      apply P.rhs_congr
      intro z hz hlt
      by_contra hne
      exact hlt.not_ge (hmin z (Finset.mem_filter.mpr ⟨hz,Ne.symm hne⟩))
    have hf := fun hk => h y hys hk u (fun z hz _ => hu.2 z hz)
    have ha := hv.2 y hys
    unfold solved at ha
    rw [he] at ha
    exact hn' ((Slot.invert (P.pos _ hys) hf (P.trace y)).unique (hu.2 y hys) ha)
  exact (hu.1 x hxs).trans (hv.1 x hxs).symm

def discrepancy (u : Table) (x : Slot) (r : ℝ) :=
  (if x.k = 0 ∨ x.k = -1 then -I else 1) * (x.D P.γ (u x) r - P.rhs u x r)

def lowPart (u : Table) (T t r : ℝ) :=
  ∑ x ∈ S, ({ x with w := x.w - x.drop } : Slot).wave (P.discrepancy u x) P.γ T t r

theorem cancellation {u : Table} (hu : P.Complete u) :
    (∀ x ∈ S, ∀ r : ℝ, 0 < r → P.discrepancy u x r = 0) ∧
    ∀ T t r : ℝ, 0 < r → P.lowPart u T t r = 0 := by
  have hd (x : Slot) (hx : x ∈ S) (r : ℝ) (hr : 0 < r) :
      P.discrepancy u x r = 0 := by
    rw [discrepancy,(hu.2 x hx).2 _ hr,sub_self,mul_zero]
  refine ⟨hd,?_⟩
  intro T t r hr
  apply Finset.sum_eq_zero
  intro x hx
  simp only [Slot.wave,atom,logRow,hd x hx r hr,mul_zero]

theorem original44_corrected (h : P.valid) :
    (∃! u, P.Complete u) ∧
    ∃ u, P.Complete u ∧
      (∀ x ∈ S, ∀ r : ℝ, 0 < r → P.discrepancy u x r = 0) ∧
      ∀ T t r : ℝ, 0 < r → P.lowPart u T t r = 0 := by
  obtain ⟨u,hu⟩ := P.sweep h S ⟨Finset.Subset.refl _,fun _ _ _ hy _ => hy⟩
  exact ⟨⟨u,hu,fun _ hv => P.unique h hv hu⟩,u,hu,P.cancellation hu⟩

#print axioms sweep
#print axioms unique
#print axioms cancellation
#print axioms original44_corrected

end HBL.V7.Item44.System
