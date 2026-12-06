import HBL.AffineTailLemmaClosed
import HBL.AffineTailMinusZeroMode
import Mathlib.Tactic

/-! Compact cutoff changes for manuscript v7, environment 19.
The real-channel product integrability is an explicit obligation here.
This file does not assert the full manuscript environment. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.Env19
open HBL.Modulation HBL.Modulation.AffineTail

private theorem deriv_zero_left (d : ℝ → ℝ)
    (hd : ∀ x ≤ (1 : ℝ), d x = 0) {r : ℝ} (hr : r < 1) :
    deriv d r = 0 := by
  have h : HasDerivAt d 0 r := by
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hr] with x hx
    exact hd x hx.le
  exact h.deriv

private theorem deriv_zero_right (d : ℝ → ℝ)
    (hd : ∀ x ≥ (2 : ℝ), d x = 0) {r : ℝ} (hr : 2 < r) :
    deriv d r = 0 := by
  have h : HasDerivAt d 0 r := by
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    exact hd x hx.le
  exact h.deriv

private theorem second_zero_right (d : ℝ → ℝ)
    (hd : ∀ x ≥ (2 : ℝ), d x = 0) {r : ℝ} (hr : 2 < r) :
    deriv (deriv d) r = 0 := by
  have h : HasDerivAt (deriv d) 0 r := by
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    exact deriv_zero_right d hd hx
  exact h.deriv

/-- The actual differential Green commutator of a compact cutoff change. -/
def compactComm (psi d : ℝ → ℝ) (r : ℝ) : ℝ :=
  psi r * (-deriv (deriv d) r) - (-deriv (deriv psi) r) * d r

theorem compact_commutator_zero
    (psi d : ℝ → ℝ) (hp : ContDiff ℝ ∞ psi) (hd : ContDiff ℝ ∞ d)
    (hlo : ∀ x ≤ (1 : ℝ), d x = 0)
    (hhi : ∀ x ≥ (2 : ℝ), d x = 0) :
    IntegrableOn (compactComm psi d) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), compactComm psi d r) = 0 := by
  have hp1 := (contDiff_infty_iff_deriv.mp hp).2
  have hp2 := (contDiff_infty_iff_deriv.mp hp1).2
  have hd1 := (contDiff_infty_iff_deriv.mp hd).2
  have hd2 := (contDiff_infty_iff_deriv.mp hd1).2
  have hc : Continuous (compactComm psi d) := by
    unfold compactComm
    exact (hp.continuous.mul hd2.continuous.neg).sub
      (hp2.continuous.neg.mul hd.continuous)
  have hcompact : IntegrableOn (compactComm psi d) (Ioc (0 : ℝ) 2) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn (compactComm psi d) (Ioi (2 : ℝ)) := by
    have hz : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi (2 : ℝ)) := by simp
    refine hz.congr_fun ?_ measurableSet_Ioi
    intro r hr
    change 2 < r at hr
    simp [compactComm, hhi r hr.le, second_zero_right d hhi hr]
  have hI : IntegrableOn (compactComm psi d) (Ioi (0 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 2 by norm_num)]
    exact hcompact.union htail
  refine ⟨hI, ?_⟩
  have hpD (r : ℝ) : HasDerivAt psi (deriv psi r) r :=
    ((contDiff_infty_iff_deriv.mp hp).1 r).hasDerivAt
  have hpDD (r : ℝ) : HasDerivAt (deriv psi) (deriv (deriv psi) r) r :=
    ((contDiff_infty_iff_deriv.mp hp1).1 r).hasDerivAt
  have hdD (r : ℝ) : HasDerivAt d (deriv d r) r :=
    ((contDiff_infty_iff_deriv.mp hd).1 r).hasDerivAt
  have hdDD (r : ℝ) : HasDerivAt (deriv d) (deriv (deriv d) r) r :=
    ((contDiff_infty_iff_deriv.mp hd1).1 r).hasDerivAt
  have hfinite (R : ℝ) (hR : 2 < R) :
      (∫ r in (0 : ℝ)..R, compactComm psi d r) = 0 := by
    have hh := green_secondDerivative (0 : ℝ) R psi (deriv psi)
      (deriv (deriv psi)) d (deriv d) (deriv (deriv d))
      hpD hpDD hdD hdDD (hc.intervalIntegrable 0 R)
    change (∫ r in (0 : ℝ)..R, compactComm psi d r) = _ at hh
    rw [hh]
    simp [greenBoundary, hlo 0 (by norm_num), deriv_zero_left d hlo (by norm_num : (0 : ℝ) < 1),
      hhi R hR.le, deriv_zero_right d hhi hR]
  have hlim := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hI tendsto_id
  have hz : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, compactComm psi d r)
      atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with R hR
    exact (hfinite R hR).symm
  exact tendsto_nhds_unique hlim hz

theorem minus_compact_charge_zero
    (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d)
    (hlo : ∀ x ≤ (1 : ℝ), d x = 0)
    (hhi : ∀ x ≥ (2 : ℝ), d x = 0) :
    IntegrableOn (fun r => resonanceMinus r * hMinusApply d r) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), resonanceMinus r * hMinusApply d r) = 0 := by
  have h := compact_commutator_zero resonanceMinus d radialResonanceMinus_contDiff_infty hd hlo hhi
  have he : (fun r => resonanceMinus r * hMinusApply d r) = compactComm resonanceMinus d := by
    funext r
    have hz := hMinus_resonanceMinus_zero r
    unfold hMinusApply at hz ⊢
    unfold compactComm
    linear_combination d r * hz
  rw [he]
  exact h

theorem plus_compact_charge_zero
    (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d)
    (hlo : ∀ x ≤ (1 : ℝ), d x = 0)
    (hhi : ∀ x ≥ (2 : ℝ), d x = 0)
    (hprod : Integrable (Function.uncurry (fun r rho =>
      resonancePlus r * hartreeKernel r rho * d rho))
      (halfLineMeasure.prod halfLineMeasure)) :
    IntegrableOn (fun r => resonancePlus r * hPlusApply d r) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), resonancePlus r * hPlusApply d r) = 0 := by
  have hg := compact_commutator_zero resonancePlus d resonancePlus_contDiff_infty hd hlo hhi
  have ha : IntegrableOn (fun r => resonancePlus r * nonlocalApply d r) (Ioi 0) := by
    have h := hprod.integral_prod_left
    refine h.congr ?_
    filter_upwards with r
    unfold nonlocalApply
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with rho
    change resonancePlus r * hartreeKernel r rho * d rho =
      resonancePlus r * (hartreeKernel r rho * d rho)
    ring
  have hb : IntegrableOn (fun r => d r * nonlocalApply resonancePlus r) (Ioi 0) := by
    have h := hprod.integral_prod_right
    refine h.congr ?_
    filter_upwards with rho
    unfold nonlocalApply
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    change resonancePlus r * hartreeKernel r rho * d rho =
      d rho * (hartreeKernel rho r * resonancePlus r)
    rw [hartreeKernel_symm r rho]
    ring
  have he : (fun r => resonancePlus r * hPlusApply d r) =ᵐ[halfLineMeasure]
      (fun r => compactComm resonancePlus d r +
        d r * nonlocalApply resonancePlus r - resonancePlus r * nonlocalApply d r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hz := hPlus_resonancePlus_zero r hr
    unfold hPlusApply at hz ⊢
    unfold compactComm
    linear_combination d r * hz
  have hpair := hartree_nonlocal_pairing_of_integrable resonancePlus d hprod
  have hI := (hg.1.add hb).sub ha
  refine ⟨hI.congr he.symm, ?_⟩
  change (∫ r, resonancePlus r * hPlusApply d r ∂halfLineMeasure) = 0
  rw [integral_congr_ae he]
  calc
    (∫ r, compactComm resonancePlus d r + d r * nonlocalApply resonancePlus r -
        resonancePlus r * nonlocalApply d r ∂halfLineMeasure) =
      (∫ r, compactComm resonancePlus d r + d r * nonlocalApply resonancePlus r ∂halfLineMeasure) -
        (∫ r, resonancePlus r * nonlocalApply d r ∂halfLineMeasure) := by
          simpa only [Pi.add_apply, Pi.sub_apply] using integral_sub (hg.1.add hb) ha
    _ = (∫ r, compactComm resonancePlus d r ∂halfLineMeasure) +
        (∫ r, d r * nonlocalApply resonancePlus r ∂halfLineMeasure) -
        (∫ r, resonancePlus r * nonlocalApply d r ∂halfLineMeasure) := by
          rw [integral_add hg.1 hb]
    _ = 0 := by rw [hg.2, zero_add, hpair, sub_self]

/-- Every admissible smooth cutoff has a compact affine difference from
the already validated fixed cutoff. -/
theorem cutoff_difference
    (chi : ℝ → ℝ) (hc : ContDiff ℝ ∞ chi)
    (hlo : ∀ x ≤ (1 : ℝ), chi x = 0)
    (hhi : ∀ x ≥ (2 : ℝ), chi x = 1) :
    let d : ℝ → ℝ := fun r => chi r * r - model r
    ContDiff ℝ ∞ d ∧ (∀ x ≤ (1 : ℝ), d x = 0) ∧
      (∀ x ≥ (2 : ℝ), d x = 0) := by
  dsimp
  refine ⟨(hc.mul contDiff_id).sub model_contDiff_infty, ?_, ?_⟩
  · intro r hr
    simp [hlo r hr, model_zero_of_le_one r hr]
  · intro r hr
    simp [hhi r hr, model_eq_id_of_two_le r hr]

#print axioms compact_commutator_zero
#print axioms minus_compact_charge_zero
#print axioms plus_compact_charge_zero
#print axioms cutoff_difference
end HBL.V7.Env19
