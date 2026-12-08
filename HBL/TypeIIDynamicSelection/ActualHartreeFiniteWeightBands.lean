import HBL.TypeIIDynamicSelection.ActualHartreePhysicalOneLayerGain
import Mathlib.Tactic

/-!
Finite profile termination by clearing one interval of weights at a time.
The state can carry the profile and its residual. The one-layer construction
must remove the whole least-weight cluster and account for every weight in
the next residual. Old weights may be arbitrarily close to the removed one.
-/

noncomputable section
open Set
namespace HBL.TypeIIDynamicSelection.FiniteWeightBands

variable {S : Type*}

/-- Exhaust one band. A descendant of a removed weight lands above the band.
The number of pending distinct weights inside the band strictly decreases. -/
private theorem clear_band (pending : S → Finset ℝ) (step : S → S → Prop)
    (N k lo hi : ℝ) (hhi : hi ≤ N) (hwidth : hi ≤ lo + k)
    (produce : ∀ s m, m ∈ pending s → (∀ v ∈ pending s, m ≤ v) → m < N →
      ∃ t, step s t ∧ ∀ v ∈ pending t, (v ∈ pending s ∧ m < v) ∨ m + k ≤ v)
    (s : S) (hlow : ∀ v ∈ pending s, lo ≤ v) :
    ∃ t, Relation.ReflTransGen step s t ∧ ∀ v ∈ pending t, hi ≤ v := by
  classical
  let inside (u : S) := (pending u).filter (fun v => v < hi)
  suffices loop : ∀ n (u : S), (inside u).card = n → (∀ v ∈ pending u, lo ≤ v) →
      ∃ t, Relation.ReflTransGen step u t ∧ ∀ v ∈ pending t, hi ≤ v by
    exact loop _ s rfl hlow
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hn hu
    by_cases done : ∀ v ∈ pending u, hi ≤ v
    · exact ⟨u, .refl, done⟩
    push_neg at done
    obtain ⟨w, hw, hwhi⟩ := done
    have hne : (pending u).Nonempty := ⟨w, hw⟩
    let m := (pending u).min' hne
    have hm : m ∈ pending u := Finset.min'_mem _ _
    have hmin : ∀ v ∈ pending u, m ≤ v := fun v hv => Finset.min'_le _ v hv
    have hmhi := lt_of_le_of_lt (hmin w hw) hwhi
    have hcut : hi ≤ m + k := hwidth.trans (add_le_add_right (hu m hm) _)
    obtain ⟨u', hstep, hnew⟩ := produce u m hm hmin (hmhi.trans_le hhi)
    have hsub : inside u' ⊆ inside u := by
      intro v hv
      obtain ⟨hv', hvhi⟩ := Finset.mem_filter.mp hv
      rcases hnew v hv' with hold | hfresh
      · exact Finset.mem_filter.mpr ⟨hold.1, hvhi⟩
      · exact (not_le_of_gt hvhi (hcut.trans hfresh)).elim
    have hmiss : m ∉ inside u' := by
      intro h
      obtain ⟨hv, hvhi⟩ := Finset.mem_filter.mp h
      rcases hnew m hv with hold | hfresh
      · exact lt_irrefl _ hold.2
      · exact not_le_of_gt hvhi (hcut.trans hfresh)
    have hstrict : inside u' < inside u := by
      apply lt_of_le_of_ne hsub
      intro heq
      apply hmiss
      rw [heq]
      exact Finset.mem_filter.mpr ⟨hm, hmhi⟩
    have hlt : (inside u').card < n := hn ▸ Finset.card_lt_card hstrict
    have hlo' : ∀ v ∈ pending u', lo ≤ v := by
      intro v hv
      rcases hnew v hv with hold | hfresh
      · exact hu v hold.1
      · exact (hu m hm).trans (le_of_lt (hmhi.trans_le (hcut.trans hfresh)))
    obtain ⟨t, hreach, ht⟩ := ih _ hlt u' rfl hlo'
    exact ⟨t, (Relation.ReflTransGen.single hstep).trans hreach, ht⟩

/-- Finite branching and a positive gain on newly generated weights suffice.
No global pre-enumeration of atoms and no spacing between surviving weights
are needed. The conclusion exhibits a state reachable by finitely many steps. -/
theorem finite_reduction_of_new_weight_gain
    (pending : S → Finset ℝ) (step : S → S → Prop) (N k : ℝ) (hk : 0 < k)
    (produce : ∀ s m, m ∈ pending s → (∀ v ∈ pending s, m ≤ v) → m < N →
      ∃ t, step s t ∧ ∀ v ∈ pending t, (v ∈ pending s ∧ m < v) ∨ m + k ≤ v)
    (s : S) : ∃ t, Relation.ReflTransGen step s t ∧ ∀ v ∈ pending t, N ≤ v := by
  classical
  by_cases he : (pending s).Nonempty
  · let lo := (pending s).min' he
    have hlo : ∀ v ∈ pending s, lo ≤ v := fun v hv => Finset.min'_le _ v hv
    have bands : ∀ n : ℕ, ∃ t, Relation.ReflTransGen step s t ∧
        ∀ v ∈ pending t, min N (lo + (n : ℝ) * k) ≤ v := by
      intro n
      induction n with
      | zero =>
        refine ⟨s, .refl, ?_⟩
        intro v hv
        simpa using (min_le_right N lo).trans (hlo v hv)
      | succ n ih =>
        obtain ⟨u, hsu, hu⟩ := ih
        let a := lo + (n : ℝ) * k
        have width : min N (a + k) ≤ min N a + k := by
          by_cases h : N ≤ a
          · rw [min_eq_left h]
            exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right (le_of_not_ge h)]
            exact min_le_right _ _
        obtain ⟨t, hut, ht⟩ := clear_band pending step N k (min N a)
          (min N (a + k)) (min_le_left _ _) width produce u hu
        refine ⟨t, hsu.trans hut, ?_⟩
        intro v hv
        simpa [a, Nat.cast_succ, add_mul, add_assoc] using ht v hv
    obtain ⟨n, hn⟩ := exists_nat_ge ((N - lo) / k)
    have hNk := (div_le_iff₀ hk).mp hn
    have hN : N ≤ lo + (n : ℝ) * k := by linarith
    obtain ⟨t, hst, ht⟩ := bands n
    exact ⟨t, hst, by simpa [min_eq_left hN] using ht⟩
  · exact ⟨s, .refl, fun v hv => (he ⟨v, hv⟩).elim⟩

/-- The Hartree instance obtains the fresh-weight estimate from the five
physical gain mechanisms. Producing the correction and identifying every
surviving or generated term with the actual new residual are analytic inputs. -/
theorem actual_Hartree_finite_reduction_of_residual_classification
    (pending : S → Finset ℝ) (step : S → S → Prop)
    (beta rho N : ℝ) (hb : 1 / 2 < beta) (hr : 0 < rho)
    (hf : rho < (5 * beta - 2) / 4)
    (produce : ∀ s m, m ∈ pending s → (∀ v ∈ pending s, m ≤ v) → m < N →
      ∃ t, step s t ∧ ∀ v ∈ pending t, (v ∈ pending s ∧ m < v) ∨
        ∃ term : ActualHartreeGeneratedTerm beta rho m, v = term.order)
    (s : S) : ∃ t, Relation.ReflTransGen step s t ∧ ∀ v ∈ pending t, N ≤ v := by
  apply finite_reduction_of_new_weight_gain pending step N (actualHartreePhysicalKappa beta rho)
    (actual_Hartree_physical_kappa_positive beta rho hb hr hf) _ s
  intro u m hm hmin hN
  obtain ⟨t, hstep, hsort⟩ := produce u m hm hmin hN
  refine ⟨t, hstep, ?_⟩
  intro v hv
  rcases hsort v hv with hold | ⟨term, rfl⟩
  · exact Or.inl hold
  · exact Or.inr (actual_Hartree_generated_term_order_ge beta rho m term)

#print axioms finite_reduction_of_new_weight_gain
#print axioms actual_Hartree_finite_reduction_of_residual_classification
end HBL.TypeIIDynamicSelection.FiniteWeightBands
