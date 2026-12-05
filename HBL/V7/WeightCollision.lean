import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
The arithmetic and regrouping layer of the v7 finite collision lemma.
The index n denotes twice the positive half-integral exponent j.
No existence of Hartree profiles or resonance inverse is asserted here.
-/
noncomputable section
open scoped BigOperators
namespace HBL.V7

def weight (ν : ℝ) (p : ℕ × ℕ) : ℝ :=
  ν * (p.1 : ℝ) + (p.2 : ℝ) / 2

def admissible (ν A : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (Nat.floor (A / ν) + 1)).product
    (Finset.range (Nat.floor (2 * A) + 1))).filter
      (fun p => 0 < p.2 ∧ weight ν p ≤ A)

theorem mem_admissible_iff {ν A : ℝ} (hν : 0 < ν) (p : ℕ × ℕ) :
    p ∈ admissible ν A ↔ 0 < p.2 ∧ weight ν p ≤ A := by
  classical
  simp only [admissible, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, hn, hw⟩
    exact ⟨hn, hw⟩
  · rintro ⟨hn, hw⟩
    have hq : 0 ≤ (p.1 : ℝ) := by positivity
    have hn' : 0 ≤ (p.2 : ℝ) := by positivity
    have hqle : (p.1 : ℝ) ≤ A / ν := (le_div_iff₀ hν).2 (by
      unfold weight at hw
      rw [mul_comm]
      linarith)
    have hnle : (p.2 : ℝ) ≤ 2 * A := by
      unfold weight at hw
      have hprod := mul_nonneg hν.le hq
      linarith
    have hAf : 0 ≤ A / ν := le_trans hq hqle
    have hAn : 0 ≤ 2 * A := le_trans hn' hnle
    exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hAf).2 hqle),
      Nat.lt_succ_of_le ((Nat.le_floor_iff hAn).2 hnle)⟩, hn, hw⟩

def weights (ν A : ℝ) : Finset ℝ := by
  classical
  exact (admissible ν A).image (weight ν)

def representations (ν w : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (admissible ν w).filter (fun p => weight ν p = w)

theorem mem_representations_iff {ν w : ℝ} (hν : 0 < ν) (p : ℕ × ℕ) :
    p ∈ representations ν w ↔ 0 < p.2 ∧ weight ν p = w := by
  classical
  simp only [representations, Finset.mem_filter, mem_admissible_iff hν]
  exact ⟨fun ⟨⟨h, _⟩, he⟩ => ⟨h, he⟩,
    fun ⟨h, he⟩ => ⟨⟨h, he.le⟩, he⟩⟩

theorem mem_weights_iff {ν A w : ℝ} (hν : 0 < ν) :
    w ∈ weights ν A ↔ ∃ p : ℕ × ℕ, 0 < p.2 ∧ weight ν p = w ∧ w ≤ A := by
  classical
  simp only [weights, Finset.mem_image, mem_admissible_iff hν]
  constructor
  · rintro ⟨p, ⟨hn, hle⟩, he⟩
    exact ⟨p, hn, he, he ▸ hle⟩
  · rintro ⟨p, hn, he, hle⟩
    exact ⟨p, ⟨hn, he.symm ▸ hle⟩, he⟩

theorem representations_eq_fiber {ν A w : ℝ}
    (hν : 0 < ν) (hw : w ≤ A) :
    representations ν w =
      (admissible ν A).filter (fun p => weight ν p = w) := by
  classical
  ext p
  simp only [mem_representations_iff hν, Finset.mem_filter, mem_admissible_iff hν]
  constructor
  · rintro ⟨hn, he⟩
    exact ⟨⟨hn, he.symm ▸ hw⟩, he⟩
  · rintro ⟨⟨hn, _⟩, he⟩
    exact ⟨hn, he⟩

theorem representations_card_le {ν w : ℝ} (hν : 0 < ν) :
    (representations ν w).card ≤ Nat.floor (w / ν) + 1 := by
  classical
  have hm : Set.MapsTo Prod.fst
      (↑(representations ν w) : Set (ℕ × ℕ))
      (↑(Finset.range (Nat.floor (w / ν) + 1)) : Set ℕ) := by
    intro p hp
    change p ∈ representations ν w at hp
    change p.1 ∈ Finset.range (Nat.floor (w / ν) + 1)
    have hp' : p ∈ admissible ν w := by
      unfold representations at hp
      exact (Finset.mem_filter.mp hp).1
    unfold admissible at hp'
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1
  have hi : Set.InjOn Prod.fst (↑(representations ν w) : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    change p ∈ representations ν w at hp
    change q ∈ representations ν w at hq
    have hpw := ((mem_representations_iff hν p).1 hp).2
    have hqw := ((mem_representations_iff hν q).1 hq).2
    change p.1 = q.1 at he
    unfold weight at hpw hqw
    rw [he] at hpw
    have hn : (p.2 : ℝ) = (q.2 : ℝ) := by linarith
    exact Prod.ext he (by exact_mod_cast hn)
  simpa using Finset.card_le_card_of_injOn Prod.fst hm hi

theorem weight_injective_of_irrational {ν : ℝ} (hi : Irrational ν) :
    Function.Injective (weight ν) := by
  intro p q he
  by_cases hq : p.1 = q.1
  · unfold weight at he
    rw [hq] at he
    have hn : (p.2 : ℝ) = (q.2 : ℝ) := by linarith
    exact Prod.ext hq (by exact_mod_cast hn)
  · exfalso
    have hd : (p.1 : ℤ) - (q.1 : ℤ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hq)
    have hdR : (p.1 : ℝ) - (q.1 : ℝ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hq)
    apply hi.ne_rational ((q.2 : ℤ) - (p.2 : ℤ))
      (2 * ((p.1 : ℤ) - (q.1 : ℤ))) (mul_ne_zero (by norm_num) hd)
    push_cast
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hdR)).2
    unfold weight at he
    linarith

theorem irrational_representations_card {ν A w : ℝ}
    (hν : 0 < ν) (hi : Irrational ν) (hw : w ∈ weights ν A) :
    (representations ν w).card = 1 := by
  classical
  obtain ⟨p, hn, he, _⟩ := (mem_weights_iff hν).1 hw
  have hp : p ∈ representations ν w := (mem_representations_iff hν p).2 ⟨hn, he⟩
  have hs : representations ν w = {p} := by
    ext q
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      exact weight_injective_of_irrational hi
        (((mem_representations_iff hν q).1 hq).2.trans he.symm)
    · rintro rfl
      exact hp
  rw [hs]
  simp

theorem rational_diophantine {ν w : ℝ} (hν : 0 < ν)
    (a b : ℕ) (hb : 0 < b) (hrat : ν = (a : ℝ) / (b : ℝ))
    (p : ℕ × ℕ) (hp : p ∈ representations ν w) :
    2 * (a : ℝ) * (p.1 : ℝ) + (b : ℝ) * (p.2 : ℝ) =
      2 * (b : ℝ) * w := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hab : ν * (b : ℝ) = (a : ℝ) := (eq_div_iff hbR).1 hrat
  calc
    _ = 2 * (b : ℝ) * weight ν p := by
      rw [← hab]
      unfold weight
      ring
    _ = _ := by rw [((mem_representations_iff hν p).1 hp).2]

theorem group_sum {E : Type*} [AddCommMonoid E]
    {ν A : ℝ} (hν : 0 < ν) (F : ℕ × ℕ → E) :
    ∑ p ∈ admissible ν A, F p =
      ∑ w ∈ weights ν A, ∑ p ∈ representations ν w, F p := by
  classical
  symm
  calc
    _ = ∑ w ∈ weights ν A,
        ∑ p ∈ (admissible ν A).filter (fun p => weight ν p = w), F p := by
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨_, _, _, hle⟩ := (mem_weights_iff hν).1 hw
      rw [representations_eq_fiber hν hle]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun p hp => Finset.mem_image_of_mem (weight ν) hp) F

theorem group_weighted_sum {R : Type*} [Semiring R]
    {ν A : ℝ} (hν : 0 < ν) (g : ℝ → R) (h : ℕ × ℕ → R) :
    ∑ p ∈ admissible ν A, g (weight ν p) * h p =
      ∑ w ∈ weights ν A, g w * (∑ p ∈ representations ν w, h p) := by
  classical
  rw [group_sum hν (fun p => g (weight ν p) * h p)]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [((mem_representations_iff hν p).1 hp).2]

/-- Regrouping is an identity of functions; any operator on those functions
(including differential and nonlocal polynomial operators) preserves it.
This is not a construction of a resonance inverse. -/
theorem group_operator {R X Y : Type*} [Semiring R]
    {ν A : ℝ} (hν : 0 < ν) (g : ℝ → X → R) (h : ℕ × ℕ → X → R)
    (P : (X → R) → Y) :
    P (fun x => ∑ p ∈ admissible ν A, g (weight ν p) x * h p x) =
      P (fun x => ∑ w ∈ weights ν A, g w x *
        (∑ p ∈ representations ν w, h p x)) := by
  congr 1
  funext x
  exact group_weighted_sum hν (fun w => g w x) (fun p => h p x)

#print axioms mem_admissible_iff
#print axioms mem_weights_iff
#print axioms mem_representations_iff
#print axioms representations_card_le
#print axioms weight_injective_of_irrational
#print axioms irrational_representations_card
#print axioms rational_diophantine
#print axioms group_sum
#print axioms group_weighted_sum
#print axioms group_operator

end HBL.V7
