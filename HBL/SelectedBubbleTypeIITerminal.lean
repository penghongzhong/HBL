import HBL.SelectedBubbleNonextension
import Mathlib.Topology.Order.LeftRightNhds

noncomputable section
open Filter Set
open scoped Topology
namespace HBL.TypeIIDynamicSelection
open HBL.Modulation

private theorem phased_bubble_norm_le (a γ : ℝ) :
    ‖phasedBubbleRadialDotH1 a γ‖ ≤ ‖fullBubbleRadialEnergyL2‖ := by
  change max ‖Real.cos γ • bubbleAtLogScaleRadialDotH1 a‖
    ‖Real.sin γ • bubbleAtLogScaleRadialDotH1 a‖ ≤ _
  rw [max_le_iff,norm_smul,norm_smul,scaled_bubble_energy_norm]
  exact ⟨mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _),
    mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)⟩

/-- For the same trajectory, finite energy remains uniformly bounded on the
whole physical time interval and no strong energy extension exists at T. -/
theorem selected_bubble_bounded_energy_and_no_extension (t₀ T : ℝ) (ht : t₀ < T)
    (a γ : ℝ → ℝ) (u η : ℝ → ComplexRadialDotH1) (ηT : ComplexRadialDotH1)
    (hu : ContinuousOn u (Ico t₀ T))
    (ha : Tendsto a (𝓝[<] T) atTop) (hη : Tendsto η (𝓝[<] T) (𝓝 ηT))
    (hdec : ∀ᶠ t in 𝓝[<] T, u t = phasedBubbleRadialDotH1 (a t) (γ t) + η t) :
    (∃ M : ℝ, ∀ t ∈ Ico t₀ T, ‖u t‖ ≤ M) ∧
    (∀ z : ComplexRadialDotH1, ¬ Tendsto u (𝓝[<] T) (𝓝 z)) ∧
    ¬ ∃ v : ℝ → ComplexRadialDotH1, ContinuousWithinAt v (Iic T) T ∧ EqOn v u (Ico t₀ T) := by
  have hnon := selected_bubble_radiation_nonextension a γ u η ηT ha hη hdec
  have hbound : ∀ᶠ t in 𝓝[<] T, ‖u t‖ ≤ ‖fullBubbleRadialEnergyL2‖ + (‖ηT‖+1) := by
    filter_upwards [hdec,hη.norm.eventually (gt_mem_nhds (show ‖ηT‖ < ‖ηT‖+1 by linarith))] with t h he
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add (phased_bubble_norm_le _ _) he.le)
  obtain ⟨b,hb,hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht).mp hbound
  have hu' : ContinuousOn u (Icc t₀ b) :=
    hu.mono (fun t h => ⟨h.1,h.2.trans_lt hb.2⟩)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'
  refine ⟨⟨max B (‖fullBubbleRadialEnergyL2‖ + (‖ηT‖+1)),?_⟩,hnon,?_⟩
  · intro t h
    by_cases ht' : t ≤ b
    · exact (hB t ⟨h.1,ht'⟩).trans (le_max_left _ _)
    · exact (hsub ⟨lt_of_not_ge ht',h.2⟩).trans (le_max_right _ _)
  · rintro ⟨v,hv,heq⟩
    apply hnon (v T)
    have hv' : Tendsto v (𝓝[<] T) (𝓝 (v T)) :=
      hv.mono (fun x hx => le_of_lt hx)
    apply hv'.congr'
    filter_upwards [Ico_mem_nhdsLT ht] with t ht'
    exact heq ht'

#print axioms selected_bubble_bounded_energy_and_no_extension
end HBL.TypeIIDynamicSelection
