module
public import HBL.V7.Original46Pullback
public import HBL.V7.Original47Sum
import all HBL.V7.Original35Corrected
/-! Assembly implication for a common candidate u. It is necessary to
verify the residual identity and the profiles for the physical problem.
The residual map below is a parameter, not an existence proof for the PDE. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item47
open Item35 Item40 Original38

theorem terminal_limit {ν ε : ℝ} (hν : 1 < ν) (he : 0 < ε)
    {T : ℝ → ℂ} (ht : valid T) (hn : xNorm T ≤ ε)
    {η : Field} {n : ℕ} (F : Fin n → Field) (hf : ∀ i, Transient ν (F i))
    (hη : ∀ s, η s = T + (∑ i, F i) s) :
    Tendsto (fun s => xNorm (η s - T)) atTop (𝓝 0) ∧
      ∃ S : ℝ, 1 ≤ S ∧ ∀ s ≥ S, valid (η s) ∧ xNorm (η s) ≤ 4*ε := by
  have h := decays_sum Finset.univ F (fun i _ => (hf i).decays hν)
  have ht' := h.2.eventually (gt_mem_nhds he)
  constructor
  · have heq : (fun s => xNorm (η s - T)) = fun s => xNorm ((∑ i, F i) s) := by
      funext s
      rw [hη,add_sub_cancel_left]
    rw [heq]
    exact h.2
  have hh : ∀ᶠ s in atTop, 1 ≤ s ∧ valid (η s) ∧ xNorm (η s) ≤ 4*ε := by
    filter_upwards [eventually_ge_atTop (1:ℝ),ht',h.1] with s hs hu hv
    have hle : xNorm ((∑ i, F i) s) < ε := hu
    obtain ⟨v,b⟩ := valid_add (h := η s) ht hv (fun r _ => congrFun (hη s) r)
    exact ⟨hs,v,by linarith⟩
  obtain ⟨S,hS⟩ := eventually_atTop.1 hh
  exact ⟨S,(hS S le_rfl).1,fun s hs => (hS s hs).2⟩

variable {X I : Type*} [Finite I]

/-- All four families and the radiation are tied to the same coefficient
vector. Identities are required only after the low equations vanish.
No smallness estimate on the final residual or convergence of η is assumed. -/
structure Matches {ν N : ℝ} (P : System X I) (C : P.Coefficients)
    (R : X → ℂ → Field) (u : X → ℂ)
    (res η : Field) (T : ℝ → ℂ) (B : ℝ) (E : Item45.Shape)
    (L M K H : Field) (n : ℕ) (F : Fin n → Field) : Prop where
  loc : Item45.Family ν N L
  nonloc : Item45.Family ν N M
  kummer : Item45.Family ν N K
  extra : Item45.Family ν N H
  order : N ≤ B+2*exponent ν
  rows : Item45.Rows (B+5/2*exponent ν) (exponent ν) E
  residual : res = P.assemble (P.correction (N+2) C) R u + (L+M+K+H) + Item46.pulled ν B E
  transients : ∀ i, Transient ν (F i)
  physical : ∀ s, η s = T + (∑ i, F i) s

theorem assembly_handoff {ν N ε : ℝ} (hν : 1 < ν) (hN : 0 ≤ N) (he : 0 < ε)
    (P : System X I) (C : P.Coefficients)
    (R : X → ℂ → Field)
    (hR : ∀ x ∈ P.frontier (N+2), ∀ b : ℂ, b ≠ 0 → Term ν (P.ord x) (R x b))
    (res η : (X → ℂ) → Field) (T : ℝ → ℂ) (ht : valid T) (hn : xNorm T ≤ ε)
    (hmatch : ∀ u, P.Run (P.correction (N+2) C) (P.finite_low (N+2)).toFinset.card u →
        (∀ x ∈ P.low (N+2), P.equation (N+2) C u x = 0) →
        ∃ B E L M K H n F,
          Matches (ν := ν) (N := N) P C R u (res u) (η u) T B E L M K H n F) :
    ∃ u, P.Run (P.correction (N+2) C) (P.finite_low (N+2)).toFinset.card u ∧
      (∀ x ∈ P.low (N+2), P.equation (N+2) C u x = 0) ∧
      Item45.errorBound (res u) N ∧
      Tendsto (fun s => xNorm (η u s - T)) atTop (𝓝 0) ∧
      ∃ S : ℝ, 1 ≤ S ∧ ∀ s ≥ S, valid (η u s) ∧ xNorm (η u s) ≤ 4*ε := by
  classical
  obtain ⟨_,_,_,u,hu,h0,_,_,hc⟩ := P.coefficient_elimination (N+2) C hν R hR
  obtain ⟨B,E,L,M,K,H,n,F,hm⟩ := hmatch u hu h0
  obtain ⟨_,_,_,_,hg,_⟩ := Item45.original45_gluing hν hN hm.loc hm.nonloc hm.kummer hm.extra
  have hcore := hc 2 (by norm_num)
  rw [show -(N+2)+2 = -N by ring] at hcore
  have hr := (Item46.residual hν hN hm.order hm.rows).1
  refine ⟨u,hu,h0,?_,terminal_limit hν he ht hn F hm.transients hm.physical⟩
  rw [hm.residual]
  exact Item45.both (controlled_add (controlled_add hcore hg) hr)

#print axioms terminal_limit
#print axioms assembly_handoff
end HBL.V7.Item47
