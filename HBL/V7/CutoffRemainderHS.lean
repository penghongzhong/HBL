import HBL.V7.CutoffWeights
import HBL.V7.CutoffOperator
import Mathlib.Tactic

/-!
The genuine separated Hartree remainder, not an arbitrary kernel
with externally supplied L2 majorant vectors.  Construct the two
majorants in the physical half-line measure and identify their norms
with the square integrals of the manuscript weights.
-/
noncomputable section
open Set MeasureTheory
namespace HBL.V7.CutoffRemainderHS
open HBL.V7.CutoffWeights HBL.V7.CutoffOperator
open HBL.V7.CutoffMultipole HBL.V7.KernelEuler HBL.V7.Multipole
open HBL.V7.BubbleEuler HBL.Modulation.AffineTail HBL.L2Kernel

theorem A_measurable (n : ℕ) : Measurable (A n) := by
  have he : A n = fun r => 16*Real.pi*hartreeKappa*coeff n*(r⁻¹)^(2*n+1)*w r := by
    funext r
    unfold A
    rw [w_eq_bracket]
  rw [he]
  exact (measurable_const.mul (measurable_id.inv.pow_const _)).mul w_measurable

theorem B_measurable (n : ℕ) : Measurable (B n) := by
  have he : B n = fun r => r^(2*n+1)*w r := by
    funext r
    unfold B
    rw [w_eq_bracket]
  rw [he]
  exact (measurable_id.pow_const _).mul w_measurable

theorem finite_kernel_measurable (s : Finset ℕ) :
    Measurable (fun p : ℝ × ℝ => ∑ n ∈ s, A n p.1 * B n p.2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    have he :
        (fun p : ℝ × ℝ => ∑ j ∈ insert n s, A j p.1 * B j p.2) =
        ((A n ∘ Prod.fst) * (B n ∘ Prod.snd) +
          (fun p : ℝ × ℝ => ∑ j ∈ s, A j p.1 * B j p.2)) := by
      funext p
      simp only [Finset.sum_insert hn, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    rw [he]
    exact (((A_measurable n).comp measurable_fst).mul
      ((B_measurable n).comp measurable_snd)).add ih

theorem remainder_measurable (outer inner : ℝ → ℝ) (ho : Measurable outer)
    (hi : Measurable inner) (N : ℕ) :
    Measurable (Function.uncurry (cutoffRemainder outer inner N)) := by
  change Measurable (fun p : ℝ × ℝ =>
    outer p.1 * (hartreeKernel p.1 p.2 -
      ∑ n ∈ Finset.range (N+1), A n p.1 * B n p.2) * inner p.2)
  exact ((ho.comp measurable_fst).mul
    (hartreeKernel_uncurry_measurable.sub
      (finite_kernel_measurable (Finset.range (N+1))))).mul
      (hi.comp measurable_snd)

theorem actual_weight_L2_norm_sq (f : ℝ → ℝ) (hf : MemLp f 2 halfLineMeasure) :
    ‖hf.toLp f‖^2 = ∫ r, f r ^ 2 ∂halfLineMeasure := by
  rw [← real_L2_square_integral (hf.toLp f)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with r hr
  rw [hr]

theorem positive_product_ae :
    ∀ᵐ p ∂(halfLineMeasure.prod halfLineMeasure), 0 < p.1 ∧ 0 < p.2 := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

theorem actual_cutoff_HS_sq {ι : Type*} (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (outer inner : ℝ → ℝ),
      0 < R → Measurable outer → Measurable inner →
      (∀ r, r < 2*R → outer r = 0) →
      (∀ ρ, R < ρ → inner ρ = 0) →
      (∀ r, |outer r| ≤ 1) → (∀ ρ, |inner ρ| ≤ 1) →
      ∃ hk : MemLp (Function.uncurry (cutoffRemainder outer inner N))
          2 (halfLineMeasure.prod halfLineMeasure),
        ∀ basis : HilbertBasis ι ℝ (RealL2 halfLineMeasure),
        let K := hk.toLp (Function.uncurry (cutoffRemainder outer inner N))
        Summable (fun i => ‖operator K (basis i)‖^2) ∧
        (∑' i, ‖operator K (basis i)‖^2) ≤
          C^2 * (∫ r, (outerWeight R (2*N+3) r)^2 ∂halfLineMeasure) *
            (∫ r, (innerWeight R (2*N+3) r)^2 ∂halfLineMeasure) := by
  obtain ⟨C,hC,h⟩ := actual_cutoff_majorant N
  refine ⟨C,hC,?_⟩
  intro R outer inner hR hmo hmi ho hi hob hib
  let a : RealL2 halfLineMeasure :=
    (outerWeight_memLp R (2*N+3) hR).toLp (outerWeight R (2*N+3))
  let b : RealL2 halfLineMeasure :=
    (innerWeight_memLp R (2*N+3) hR).toLp (innerWeight R (2*N+3))
  let k := Function.uncurry (cutoffRemainder outer inner N)
  have hm : AEStronglyMeasurable k (halfLineMeasure.prod halfLineMeasure) :=
    (remainder_measurable outer inner hmo hmi N).aestronglyMeasurable
  have ha := (Measure.quasiMeasurePreserving_fst
    (μ := halfLineMeasure) (ν := halfLineMeasure)).ae
      (outerWeight_memLp R (2*N+3) hR).coeFn_toLp
  have hb := (Measure.quasiMeasurePreserving_snd
    (μ := halfLineMeasure) (ν := halfLineMeasure)).ae
      (innerWeight_memLp R (2*N+3) hR).coeFn_toLp
  have hbound : ∀ᵐ p ∂(halfLineMeasure.prod halfLineMeasure),
      |k p| ≤ C * |a p.1| * |b p.2| := by
    filter_upwards [positive_product_ae,ha,hb] with p hp hpa hpb
    change a p.1 = outerWeight R (2*N+3) p.1 at hpa
    change b p.2 = innerWeight R (2*N+3) p.2 at hpb
    rw [hpa,hpb]
    exact h R outer inner hR ho hi hob hib p.1 p.2 hp.1.le hp.2.le
  let hk := dominated_kernel_memLp k hm a b C hC.le hbound
  refine ⟨hk,?_⟩
  intro basis
  have hs := dominated_kernel_HS k hm a b C hC.le hbound basis
  have hna : ‖a‖^2 = ∫ r, (outerWeight R (2*N+3) r)^2 ∂halfLineMeasure :=
    actual_weight_L2_norm_sq _ (outerWeight_memLp R (2*N+3) hR)
  have hnb : ‖b‖^2 = ∫ r, (innerWeight R (2*N+3) r)^2 ∂halfLineMeasure :=
    actual_weight_L2_norm_sq _ (innerWeight_memLp R (2*N+3) hR)
  rw [hna,hnb] at hs
  exact hs

#print axioms finite_kernel_measurable
#print axioms remainder_measurable
#print axioms actual_weight_L2_norm_sq
#print axioms positive_product_ae
#print axioms actual_cutoff_HS_sq
end HBL.V7.CutoffRemainderHS
