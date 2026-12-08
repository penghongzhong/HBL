import HBL.FiniteWeightBands
import HBL.TypeIIDynamicSelection.ActualHartreePhysicalOneLayerGain

noncomputable section
namespace HBL.TypeIIDynamicSelection.FiniteWeightBands
variable {S : Type*}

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

#print axioms actual_Hartree_finite_reduction_of_residual_classification
end HBL.TypeIIDynamicSelection.FiniteWeightBands
