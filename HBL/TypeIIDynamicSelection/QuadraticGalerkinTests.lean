import HBL.TypeIIDynamicSelection.QuadraticWeakEnergyClosure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Data.Nat.Pairing

/-! Countably many smooth, radially compact tests whose finite initial spans
approximate every admissible weak Hartree test in the uniform two-jet norm
with one common annulus. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinTests

def Test (φ : ℝ → ℝ) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioi 0
def lower (k : ℕ) : ℝ := ((k:ℝ)+1)⁻¹
def upper (k : ℕ) : ℝ := (k:ℝ)+1
def window (k : ℕ) := Icc (lower k) (upper k)

theorem lower_pos (k : ℕ) : 0<lower k := by unfold lower; positivity

theorem test_window {φ : ℝ → ℝ} (t : Test φ) : ∃ k, tsupport φ ⊆ window k := by
  by_cases h : (tsupport φ).Nonempty
  · obtain ⟨a,ha⟩ := t.2.1.exists_isLeast h
    obtain ⟨b,hb⟩ := t.2.1.bddAbove
    obtain ⟨n,hn⟩ := exists_nat_gt (max a⁻¹ b)
    have plus : (n:ℝ)≤(n:ℝ)+1 := le_add_of_nonneg_right zero_le_one
    have pa : 0<a := t.2.2 ha.1
    have pn : 0<(n:ℝ)+1 := by positivity
    have lo : lower n ≤ a := by
      apply (inv_le_comm₀ pn pa).2
      exact (le_max_left _ _).trans (hn.le.trans plus)
    refine ⟨n,?_⟩
    intro r hr
    exact ⟨lo.trans (ha.2 hr),(hb hr).trans ((le_max_right a⁻¹ b).trans (hn.le.trans plus))⟩
  · exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩

private abbrev SmoothOnWindow (k : ℕ) := {φ : ℝ → ℝ // ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ window k}
private instance windowCompact (k : ℕ) : CompactSpace (window k) := isCompact_iff_compactSpace.mp isCompact_Icc
private def jet (k : ℕ) (φ : SmoothOnWindow k) : C(window k,ℝ) × C(window k,ℝ) :=
  (⟨fun x => φ.val x,φ.prop.1.continuous.comp continuous_subtype_val⟩,
   ⟨fun x => deriv (deriv φ.val) x,
    ((contDiff_infty_iff_deriv.mp φ.prop.1).2.continuous_deriv (by simp)).comp continuous_subtype_val⟩)
private instance (k : ℕ) : Nonempty (SmoothOnWindow k) :=
  ⟨⟨0,contDiff_const,by simp⟩⟩
private instance (k : ℕ) : Nonempty (Set.range (jet k)) := ⟨⟨_,mem_range_self (Classical.arbitrary _)⟩⟩

private def entry (k i : ℕ) : SmoothOnWindow k :=
  (denseSeq (Set.range (jet k)) i).property.choose

def family (j : ℕ) : ℝ → ℝ := (entry j.unpair.1 j.unpair.2).val

theorem family_test (j : ℕ) : Test (family j) := by
  have h := (entry j.unpair.1 j.unpair.2).property
  exact ⟨h.1,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h.2,
    fun x hx => (lower_pos _).trans_le (h.2 hx).1⟩

set_option maxHeartbeats 1000000 in
/-- A single fixed sequence works for all tests. The support annulus is
chosen before the tolerance, and applies also to every approximating test. -/
theorem dense_tests {φ : ℝ → ℝ} (ht : Test φ) : ∃ k, tsupport φ ⊆ window k ∧
    ∀ ε : ℝ, 0<ε → ∃ j, tsupport (family j) ⊆ window k ∧ ∀ x ∈ window k,
      |φ x-family j x|≤ε ∧ |deriv (deriv φ) x-deriv (deriv (family j)) x|≤ε := by
  classical
  obtain ⟨k,hk⟩ := test_window ht
  let v : SmoothOnWindow k := ⟨φ,ht.1,hk⟩
  let w : range (jet k) := ⟨jet k v,mem_range_self _⟩
  refine ⟨k,hk,?_⟩
  intro ε he
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (range (jet k))) w ε he
  have e : jet k (entry k i) = (denseSeq (range (jet k)) i).val :=
    (denseSeq (range (jet k)) i).property.choose_spec
  have h0 : dist (jet k v) (jet k (entry k i)) < ε := by
    rw [e]; exact hi
  have h1 := le_of_lt h0
  rw [Prod.dist_eq,max_le_iff] at h1
  have fam : family (Nat.pair k i) = (entry k i).val := by
    unfold family
    rw [Nat.unpair_pair]
  refine ⟨Nat.pair k i,?_,?_⟩
  · simpa only [fam] using (entry k i).property.2
  · intro x hx
    have a := (ContinuousMap.dist_apply_le_dist (f:=(jet k v).1) (g:=(jet k (entry k i)).1) ⟨x,hx⟩).trans h1.1
    have b := (ContinuousMap.dist_apply_le_dist (f:=(jet k v).2) (g:=(jet k (entry k i)).2) ⟨x,hx⟩).trans h1.2
    simpa only [fam,Real.dist_eq,jet,v,ContinuousMap.coe_mk] using And.intro a b

#print axioms family_test
#print axioms dense_tests
end HBL.TypeIIDynamicSelection.QuadraticGalerkinTests
