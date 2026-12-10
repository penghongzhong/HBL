module
public import HBL.V7.Original47Clock
import all HBL.V7.Original35Corrected

/-! A single choice of matched coefficients works simultaneously for all
small terminal times. The coefficient identity is an input before elimination,
on both low and frontier labels. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item47
open Item35 Item40 Original38

variable {X I : Type*} [Finite I]

structure Expansion {ν N : ℝ} (P : System X I) (C : P.Coefficients)
    (R : X → ℂ → Field) (u : X → ℂ) (res η : Field)
    (w : ℝ → ℂ) (B : ℝ) (E : Item45.Shape)
    (L M K H : Field) (n : ℕ) (F : Fin n → Field) : Prop where
  loc : Item45.Family ν N L
  nonloc : Item45.Family ν N M
  kummer : Item45.Family ν N K
  extra : Item45.Family ν N H
  order : N ≤ B+2*exponent ν
  rows : Item45.Rows (B+5/2*exponent ν) (exponent ν) E
  identity : res = (∑ x ∈ (P.finite_low (N+2)).toFinset, R x (P.equation (N+2) C u x))
    + (∑ x ∈ (P.finite_frontier (N+2)).toFinset, R x (P.equation (N+2) C u x))
    + (L+M+K+H) + Item46.pulled ν B E
  transients : ∀ i, Transient ν (F i)
  radiation : ∀ s, η s = w + (∑ i, F i) s

theorem support_of_run (P : System X I) (C : P.Coefficients) {A : ℝ} {n : ℕ}
    {u : X → ℂ} (h : P.Run (P.correction A C) n u) :
    ∀ x ∉ P.low A, u x = 0 := by
  classical
  induction h with
  | init => exact fun _ _ => rfl
  | apply h x hx ih =>
    intro y hy
    have hne : y ≠ x := fun eq => hy (eq.symm ▸ hx)
    rw [System.correction]
    simp only [Function.update_of_ne hne]
    exact ih y hy

theorem original47_corrected {ν N m ε : ℝ} (hν : 1 < ν) (hN : 0 ≤ N)
    (hm : m+1 < N) (he : 0 < ε)
    (P : System X I) (C : P.Coefficients)
    (R : X → ℂ → Field) (h0 : ∀ x, R x 0 = 0)
    (hR : ∀ x ∈ P.frontier (N+2), ∀ b : ℂ, b ≠ 0 → Term ν (P.ord x) (R x b))
    (V : (X → ℂ) → Field) (res η : Field → Field)
    (w : ℝ → ℂ) (ht : valid w) (hn : xNorm w ≤ ε)
    (hexp : ∀ u, (∀ x ∉ P.low (N+2), u x = 0) → ∃ B E L M K H n F,
      Expansion (ν := ν) (N := N) P C R u (res (V u)) (η (V u)) w B E L M K H n F) :
    ∃ u, P.Run (P.correction (N+2) C) (P.finite_low (N+2)).toFinset.card u ∧
      (∀ x ∈ P.low (N+2), P.equation (N+2) C u x = 0) ∧
      (∀ v, (∀ x ∈ P.low (N+2), P.equation (N+2) C v x = 0) →
        ∀ x ∈ P.low (N+2), v x = u x) ∧
      controlled (res (V u)) (-N) ∧ Item45.errorBound (res (V u)) N ∧
      (∃ D : ℝ, 0 < D ∧ Tendsto (fun S : ℝ => D*S^(m+1-N)) atTop (𝓝 0) ∧
        ∀ S ≥ (1:ℝ), ∀ s ≥ S, s^(m+1)*xNorm (res (V u) s) ≤ D*S^(m+1-N)) ∧
      ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀,
        (∀ t ∈ Ico 0 T, valid (η (V u) (clock T ν t)) ∧
          xNorm (η (V u) (clock T ν t)) ≤ 4*ε) ∧
        Tendsto (fun t => xNorm (η (V u) (clock T ν t) - w)) (𝓝[<] T) (𝓝 0) := by
  classical
  obtain ⟨_,_,_,u,hu,hz,unique,_,hc⟩ := P.coefficient_elimination (N+2) C hν R hR
  obtain ⟨B,E,L,M,K,H,n,F,h⟩ := hexp u (support_of_run P C hu)
  have hl : (∑ x ∈ (P.finite_low (N+2)).toFinset, R x (P.equation (N+2) C u x)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hz x (by simpa using hx),h0]
  have eq : P.assemble (P.correction (N+2) C) R u =
      ∑ x ∈ (P.finite_frontier (N+2)).toFinset, R x (P.equation (N+2) C u x) := by
    unfold System.assemble System.active
    change (∑ x ∈ (P.finite_frontier (N+2)).toFinset.filter
      (fun x => P.equation (N+2) C u x ≠ 0), R x (P.equation (N+2) C u x)) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hq : P.equation (N+2) C u x = 0
    · simp [hq,h0]
    simp [hq]
  obtain ⟨_,_,_,_,hg,_⟩ := Item45.original45_gluing hν hN h.loc h.nonloc h.kummer h.extra
  have core := hc 2 (by norm_num)
  rw [show -(N+2)+2 = -N by ring] at core
  have hr := (Item46.residual hν hN h.order h.rows).1
  have control : controlled (res (V u)) (-N) := by
    rw [h.identity,hl,zero_add,← eq]
    exact controlled_add (controlled_add core hg) hr
  have hb := Item45.both control
  refine ⟨u,hu,hz,unique,control,hb,source_order hb hm,?_⟩
  obtain ⟨htend,S,_,hS⟩ := terminal_limit hν he ht hn F h.transients h.radiation
  obtain ⟨a,ha,hi⟩ := whole_interval hν S
  exact ⟨a,ha,fun T hT =>
    ⟨fun t ht => hS _ (hi T hT t ht), htend.comp (clock_limit hν T)⟩⟩

#print axioms support_of_run
#print axioms original47_corrected
end HBL.V7.Item47
