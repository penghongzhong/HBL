module
public import HBL.V7.Original40Sum
public import HBL.V7.Original36Kummer
import all HBL.V7.Original35Corrected

/-!
Exact handoff of the two radial profile estimates to finite elimination.
This theorem takes a tested list of rules and local correction identities
as data. The application to the full Hartree residual is separate.
-/
@[expose] public section
noncomputable section
open Set
namespace HBL.V7.Item40

/-- The coefficient of a term may be included in the radial factor. -/
inductive Term (ν : ℝ) : ℝ → (ℝ → ℝ → ℂ) → Prop
| inner (χ P : ℝ → ℂ) (ρ μ : ℝ) (a L : ℕ)
    (hχ : ContDiff ℝ 3 χ) (hz : ∀ x : ℝ, 2 < x → χ x = 0)
    (hP : ∃ C : ℝ, 0 < C ∧ Item35.SymbolBound P μ L C) :
    Term ν (Item35.order ρ (1/4) μ) (Item35.profile χ P ρ (1/4) a)
| selfsimilar (f : ℝ → ℂ) (q : ℝ) (hq : 0 < q) (hf : Item36.Endpoint f) :
    Term ν (q/(2*ν)) (Item36.profile f q ν)

theorem control_term {ν A ε w : ℝ} {F : ℝ → ℝ → ℂ} (hν : 1 < ν)
    (ha : A ≤ w) (hε : 0 < ε) (ht : Term ν w F) : controlled F (-A+ε) := by
  cases ht with
  | inner χ P ρ μ a L hc hz hp => exact inner_control χ P ρ μ a L hc hz hp ha hε
  | selfsimilar f q hq hf =>
    obtain ⟨C,hC,hb⟩ := Item36.for_filtration hν hq hf
    refine ⟨fun s hs r hr => Item36.time_diff hν hf hs r hr, C,hC,?_⟩
    intro s hs j hj
    obtain ⟨h1,h2,h3⟩ := hb s hs j hj
    exact ⟨⟨h1,h2⟩, h3.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith)) hC.le)⟩

namespace System
variable {X I U : Type*} [Finite I] (P : System X I) {A : ℝ}

/-- No decay hypothesis on the assembled remainder. A label is used only
if its final coefficient is nonzero. -/
def active (S : P.Solver A U) (u : U) : Finset X := by
  classical
  exact (P.finite_frontier A).toFinset.filter (fun x => S.residual u x ≠ 0)

def assemble (S : P.Solver A U) (R : X → ℂ → ℝ → ℝ → ℂ) (u : U) :=
  ∑ x ∈ P.active S u, R x (S.residual u x)

/-- Revised Item 40. The count is of labels, not just real exponents.
The run uses current coefficients. The estimate is on an actual sum
in Item 35's two radial energies with its time derivative. -/
theorem original40_staged {ν : ℝ} (hν : 1 < ν)
    (S : P.Solver A U) (R : X → ℂ → ℝ → ℝ → ℂ)
    (hR : ∀ x ∈ P.frontier A, ∀ b : ℂ, b ≠ 0 → Term ν (P.ord x) (R x b)) :
    (P.low A).Finite ∧ (P.frontier A).Finite ∧
      ∃ u, P.Run S (P.finite_low A).toFinset.card u ∧
        (∀ x, x ∈ P.active S u ↔ S.residual u x ≠ 0) ∧
        (∀ x ∈ P.active S u, A ≤ P.ord x) ∧
        ∀ ε : ℝ, 0 < ε → controlled (P.assemble S R u) (-A+ε) := by
  classical
  obtain ⟨u,hu,hr⟩ := P.terminate S
  have he (x : X) : x ∈ P.active S u ↔ S.residual u x ≠ 0 := by
    simp only [active, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨And.right, fun h => ⟨(hr x h).1,h⟩⟩
  refine ⟨P.finite_low A,P.finite_frontier A,u,hu,he,
    fun x hx => (hr x ((he x).mp hx)).2,fun ε hε => ?_⟩
  apply controlled_sum (P.active S u) (fun x => R x (S.residual u x))
  intro x hx
  have hb := (he x).mp hx
  obtain ⟨hf,hw⟩ := hr x hb
  exact control_term hν hw hε (hR x hf _ hb)

/-- Input for the core portion of item 47 at the manuscript's N+2
cutoff. Gluing terms and physical radiation estimates remain separate. -/
theorem core_for_assembly {ν N : ℝ} (hν : 1 < ν)
    (S : P.Solver (N+2) U) (R : X → ℂ → ℝ → ℝ → ℂ)
    (hR : ∀ x ∈ P.frontier (N+2), ∀ b : ℂ, b ≠ 0 → Term ν (P.ord x) (R x b)) :
    ∃ u, P.Run S (P.finite_low (N+2)).toFinset.card u ∧
      (∀ x ∈ P.low (N+2), S.residual u x = 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
        Item35.xNorm (timeJet (P.assemble S R u) 0 s) +
        Item35.xNorm (timeJet (P.assemble S R u) 1 s) ≤ C*s^(-N) := by
  obtain ⟨_,_,u,hr,ha,hh,he⟩ := P.original40_staged hν S R hR
  obtain ⟨_,C,hC,h⟩ := he 1 one_pos
  refine ⟨u,hr,?_,C+C,by positivity,fun s hs => ?_⟩
  · intro x hx
    by_contra hn
    exact hx.2.not_ge (hh x ((ha x).mpr hn))
  · rw [add_mul]
    have hw := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (show -(N+2)+1 ≤ -N by linarith)) hC.le
    exact add_le_add ((h s hs 0 (by decide)).2.trans hw) ((h s hs 1 (by decide)).2.trans hw)

#print axioms HBL.V7.Item40.control_term
#print axioms original40_staged
#print axioms core_for_assembly

end System
end HBL.V7.Item40
