import HBL.V7.DotItem16.Item16ActualTailLimit

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item16Reuse
open HBL.Modulation HBL.Modulation.AffineTail

def original16P2Values (ψ : ℝ → ℝ) : Set ℝ :=
  (fun r => |ψ r| / (r * Real.sqrt (1+r^2))) '' Ioi (0:ℝ)

def original16P2Norm (ψ : ℝ → ℝ) : ℝ :=
  sSup (original16P2Values ψ)

private theorem p2Norm_envelope (ψ : ℝ → ℝ) (hfin : BddAbove (original16P2Values ψ)) :
    0 ≤ original16P2Norm ψ ∧
      ∀ r > 0, |ψ r| ≤ original16P2Norm ψ * r * Real.sqrt (1+r^2) := by
  have hle (r : ℝ) (hr : 0 < r) :
      |ψ r| / (r * Real.sqrt (1+r^2)) ≤ original16P2Norm ψ :=
    le_csSup hfin ⟨r, hr, rfl⟩
  refine ⟨(by positivity : 0 ≤ |ψ 1| / (1 * Real.sqrt (1+1^2))).trans
    (hle 1 zero_lt_one), ?_⟩
  intro r hr
  have hpositive : 0 < r * Real.sqrt (1+r^2) := by positivity
  simpa only [mul_assoc] using (div_le_iff₀ hpositive).1 (hle r hr)

/-- Frozen item 16 with the exact supremum on the positive half-line and actual integral operator.
Measurability records the domain of the Lebesgue operator used in the manuscript. -/
theorem original16_full_environment :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℝ → ℝ),
      AEMeasurable ψ (volume.restrict (Ioi (0:ℝ))) → BddAbove (original16P2Values ψ) →
      (∀ r > 0,
        (r ≤ 1 → |nonlocalApply ψ r| ≤ C * original16P2Norm ψ * r) ∧
        (1 ≤ r → |nonlocalApply ψ r| ≤ C * original16P2Norm ψ * (r⁻¹)^3)) ∧
      ∀ q : ℝ, Tendsto (fun r => ψ r / r^2) atTop (𝓝 q) →
        Tendsto (fun r => r^3 * nonlocalApply ψ r) atTop (𝓝 (4*hartreeKappa*q*Real.pi^3)) := by
  refine ⟨original16BoundConstant, ?_, ?_⟩
  · unfold original16BoundConstant hartreeKappa
    positivity
  intro ψ hψ hfin
  obtain ⟨hM,hgrowth⟩ := p2Norm_envelope ψ hfin
  exact ⟨fun r hr => original16_actual_operator_bounds ψ hψ _ r hM hr hgrowth,
    fun q => original16_actual_operator_limit ψ hψ _ q hM hgrowth⟩

#print axioms original16_full_environment
end HBL.V7.Item16Reuse
