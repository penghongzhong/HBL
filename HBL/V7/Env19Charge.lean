import HBL.V7.Env19GeneralCutoff
import Mathlib.Tactic

/-! Exact coefficient and unique compatibility for an arbitrary admissible
cutoff in both channels. This is the charge part of v7 environment 19.
Membership of the corrected source in the weighted range is separate. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace HBL.V7.Env19Charge
open HBL.Modulation.AffineTail HBL.V7.Env19General

def correctedSource (ch : HartreeChannel) (chi F : ℝ → ℝ) (ell : ℝ) : ℝ → ℝ :=
  fun r => F r - ell * channelApply ch (fun x => chi x * x) r

def cutoffCompatible (ch : HartreeChannel) (chi F : ℝ → ℝ) (ell : ℝ) : Prop :=
  IntegrableOn (fun r => channelResonance ch r * correctedSource ch chi F ell r) (Ioi 0) ∧
    channelPairing ch (correctedSource ch chi F ell) = 0

theorem general_corrected_pairing
    (ch : HartreeChannel) (chi F : ℝ → ℝ) (ell sigma : ℝ)
    (hc : ContDiff ℝ ∞ chi)
    (hlo : ∀ x ≤ (1 : ℝ), chi x = 0)
    (hhi : ∀ x ≥ (2 : ℝ), chi x = 1)
    (hsigma : 1 / 2 < sigma) (hF : InWeightedL2 sigma F) :
    IntegrableOn (fun r => channelResonance ch r * correctedSource ch chi F ell r) (Ioi 0) ∧
      channelPairing ch (correctedSource ch chi F ell) =
        channelPairing ch F + ell * channelLimit ch := by
  have hdata := channel_data_pairing_integrableOn ch sigma hsigma F hF
  obtain ⟨hq, hv⟩ := general_cutoff_charge ch chi hc hlo hhi
  have hsub := hdata.sub (hq.const_mul ell)
  have he : (fun r => channelResonance ch r * correctedSource ch chi F ell r) =
      (fun r => channelResonance ch r * F r - ell *
        (channelResonance ch r * channelApply ch (fun x => chi x * x) r)) := by
    funext r
    unfold correctedSource
    ring
  constructor
  · rw [he]
    exact hsub
  · unfold channelPairing at hv ⊢
    rw [he, integral_sub hdata (hq.const_mul ell), integral_const_mul, hv]
    ring

theorem general_charge_iff
    (ch : HartreeChannel) (chi F : ℝ → ℝ) (ell sigma : ℝ)
    (hc : ContDiff ℝ ∞ chi)
    (hlo : ∀ x ≤ (1 : ℝ), chi x = 0)
    (hhi : ∀ x ≥ (2 : ℝ), chi x = 1)
    (hsigma : 1 / 2 < sigma) (hF : InWeightedL2 sigma F) :
    cutoffCompatible ch chi F ell ↔
      ell = -(channelPairing ch F) / channelLimit ch := by
  obtain ⟨hI, hP⟩ := general_corrected_pairing ch chi F ell sigma hc hlo hhi hsigma hF
  constructor
  · intro h
    have hz := h.2
    rw [hP] at hz
    apply (eq_div_iff (channelLimit_ne_zero ch)).2
    linarith
  · intro he
    refine ⟨hI, ?_⟩
    rw [hP, he]
    field_simp [channelLimit_ne_zero ch]
    ring

theorem general_charge_existsUnique
    (ch : HartreeChannel) (chi F : ℝ → ℝ) (sigma : ℝ)
    (hc : ContDiff ℝ ∞ chi)
    (hlo : ∀ x ≤ (1 : ℝ), chi x = 0)
    (hhi : ∀ x ≥ (2 : ℝ), chi x = 1)
    (hsigma : 1 / 2 < sigma) (hF : InWeightedL2 sigma F) :
    ∃! ell : ℝ, cutoffCompatible ch chi F ell := by
  let ell := -(channelPairing ch F) / channelLimit ch
  refine ⟨ell, (general_charge_iff ch chi F ell sigma hc hlo hhi hsigma hF).2 rfl, ?_⟩
  intro x hx
  exact (general_charge_iff ch chi F x sigma hc hlo hhi hsigma hF).1 hx

#print axioms general_corrected_pairing
#print axioms general_charge_iff
#print axioms general_charge_existsUnique
end HBL.V7.Env19Charge
