import HBL.V7.CutoffCombined
import Mathlib.Analysis.Real.Sqrt

/-!
Corrected original environment 6.  The cutoffs are measurable and bounded
in absolute value by one; the finite terms have rank at most one.
This file identifies the cutoff-kernel operator with the composition of
the actual Hartree operator and the two multiplication operators, and
converts the existing square-sum bound to the Hilbert--Schmidt norm bound.
It does not assert the false unrestricted rank-one wording of the old TeX.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators

namespace HBL.V7.Original06Corrected
open HBL.Modulation HBL.Modulation.AffineTail HBL.V7.ComplexKernel
open HBL.V7.CutoffComplexBridge HBL.V7.CutoffCombined
open HBL.V7.CutoffTerminal HBL.V7.CutoffAdjoint
open HBL.V7.CutoffFiniteRank HBL.V7.CutoffWeights
open HBL.V7.CutoffMultipole HBL.V7.Multipole

abbrev E := L2C halfLineMeasure

theorem cutoff_mul_memLp (chi : ℝ → ℝ) (hm : Measurable chi)
    (hb : ∀ r, |chi r| ≤ 1) (f : E) :
    MemLp (fun r => (chi r : ℂ) * f r) 2 halfLineMeasure := by
  apply (Lp.memLp f).of_le_mul (c := 1)
    ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f))
  filter_upwards with r
  change ‖(chi r : ℂ) * f r‖ ≤ 1 * ‖f r‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb r)

def cutoffMulValue (chi : ℝ → ℝ) (hm : Measurable chi)
    (hb : ∀ r, |chi r| ≤ 1) (f : E) : E :=
  (cutoff_mul_memLp chi hm hb f).toLp _

theorem cutoffMulValue_ae (chi : ℝ → ℝ) (hm : Measurable chi)
    (hb : ∀ r, |chi r| ≤ 1) (f : E) :
    (cutoffMulValue chi hm hb f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun r => (chi r : ℂ) * f r :=
  (cutoff_mul_memLp chi hm hb f).coeFn_toLp

def cutoffMulLinear (chi : ℝ → ℝ) (hm : Measurable chi)
    (hb : ∀ r, |chi r| ≤ 1) : E →ₗ[ℂ] E where
  toFun := cutoffMulValue chi hm hb
  map_add' f g := by
    apply Lp.ext (μ := halfLineMeasure)
    filter_upwards [cutoffMulValue_ae chi hm hb (f+g),
      cutoffMulValue_ae chi hm hb f, cutoffMulValue_ae chi hm hb g,
      Lp.coeFn_add f g,
      Lp.coeFn_add (cutoffMulValue chi hm hb f) (cutoffMulValue chi hm hb g)]
      with r h0 h1 h2 h3 h4
    rw [h0,h4,h3]
    simp only [Pi.add_apply,h1,h2,mul_add]
  map_smul' c f := by
    change cutoffMulValue chi hm hb (c • f) = c • cutoffMulValue chi hm hb f
    apply Lp.ext (μ := halfLineMeasure)
    filter_upwards [cutoffMulValue_ae chi hm hb (c • f),
      cutoffMulValue_ae chi hm hb f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (cutoffMulValue chi hm hb f)] with r h0 h1 h2 h3
    rw [h0,h3,h2]
    simp only [Pi.smul_apply,h1,smul_eq_mul]
    ring

theorem cutoffMulValue_norm_le (chi : ℝ → ℝ) (hm : Measurable chi)
    (hb : ∀ r, |chi r| ≤ 1) (f : E) :
    ‖cutoffMulValue chi hm hb f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutoffMulValue_ae chi hm hb f] with r hr
  rw [hr,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb r)

def cutoffMul (chi : ℝ → ℝ) (hm : Measurable chi)
    (hb : ∀ r, |chi r| ≤ 1) : E →L[ℂ] E :=
  (cutoffMulLinear chi hm hb).mkContinuous 1 (fun f => by
    change ‖cutoffMulValue chi hm hb f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using cutoffMulValue_norm_le chi hm hb f)

theorem cutoffMul_ae (chi : ℝ → ℝ) (hm : Measurable chi)
    (hb : ∀ r, |chi r| ≤ 1) (f : E) :
    (cutoffMul chi hm hb f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun r => (chi r : ℂ) * f r :=
  cutoffMulValue_ae chi hm hb f

theorem inner_cutoffMul (chi : ℝ → ℝ) (hm : Measurable chi)
    (hb : ∀ r, |chi r| ≤ 1) (f g : E) :
    inner ℂ g (cutoffMul chi hm hb f) =
      inner ℂ (cutoffMul chi hm hb g) f := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoffMul_ae chi hm hb f,cutoffMul_ae chi hm hb g] with r hf hg
  rw [hf,hg]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

/-- The cutoff-kernel operator is the actual product M_outer T M_inside. -/
theorem cutoff_kernel_eq_composition (outer inside : ℝ → ℝ)
    (hmo : Measurable outer) (hmi : Measurable inside)
    (hob : ∀ r, |outer r| ≤ 1) (hib : ∀ r, |inside r| ≤ 1)
    (hk : MemLp (Function.uncurry (cutoffKernel outer inside)) 2
      (halfLineMeasure.prod halfLineMeasure)) :
    operator (liftReal (hk.toLp _)) =
      (cutoffMul outer hmo hob).comp
        (hartreeComplexOperator.comp (cutoffMul inside hmi hib)) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [actual_complex_weak_apply]
  change _ = inner ℂ g
    (cutoffMul outer hmo hob (hartreeComplexOperator (cutoffMul inside hmi hib f)))
  rw [inner_cutoffMul,hartree_complex_weak_apply]
  apply integral_congr_ae
  have ho := (Measure.quasiMeasurePreserving_fst
    (μ := halfLineMeasure) (ν := halfLineMeasure)).ae (cutoffMul_ae outer hmo hob g)
  have hi := (Measure.quasiMeasurePreserving_snd
    (μ := halfLineMeasure) (ν := halfLineMeasure)).ae (cutoffMul_ae inside hmi hib f)
  filter_upwards [ho,hi] with p hpo hpi
  change cutoffMul outer hmo hob g p.1 = _ at hpo
  change cutoffMul inside hmi hib f p.2 = _ at hpi
  rw [hpo,hpi]
  simp only [cutoffKernel,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

/-- The square root of the square-sum in any Hilbert basis. -/
def hilbertSchmidtNorm {ι : Type*} (basis : HilbertBasis ι ℂ E)
    (T : E →L[ℂ] E) : ℝ :=
  Real.sqrt (∑' i, ‖T (basis i)‖^2)

theorem sqrt_bound {x A B C : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : x ≤ C^2*A*B) :
    Real.sqrt x ≤ C*Real.sqrt A*Real.sqrt B := by
  calc
    Real.sqrt x ≤ Real.sqrt (C^2*A*B) := Real.sqrt_le_sqrt h
    _ = C*Real.sqrt A*Real.sqrt B := by
      rw [Real.sqrt_mul (mul_nonneg (sq_nonneg C) hA),
        Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC]

theorem outer_weight_integral (N : ℕ) (R : ℝ) (hR : 0 < R) :
    (∫ r, (outerWeight R (2*N+3) r)^2 ∂halfLineMeasure) =
      ∫ r in Ici (2*R), (r⁻¹)^(4*N+6)*bubble r^6 := by
  have he : (fun r => (outerWeight R (2*N+3) r)^2) =
      (Ici (2*R)).indicator (fun r => (r⁻¹)^(4*N+6)*bubble r^6) := by
    funext r
    by_cases hr : r ∈ Ici (2*R)
    · rw [outerWeight,indicator_of_mem hr,indicator_of_mem hr,w_eq_bubble,
        mul_pow,← pow_mul,← pow_mul]
      congr 1
      congr 1
      omega
    · simp only [outerWeight,indicator_of_notMem hr,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  change (∫ r in Ioi (0 : ℝ), (outerWeight R (2*N+3) r)^2) = _
  rw [he,setIntegral_indicator measurableSet_Ici]
  have hsub : Ici (2*R) ⊆ Ioi (0 : ℝ) := by
    intro r hr
    change 0 < r
    have hr' : 2*R ≤ r := hr
    linarith
  rw [inter_eq_right.mpr hsub]

theorem inner_weight_integral (N : ℕ) (R : ℝ) :
    (∫ r, (innerWeight R (2*N+3) r)^2 ∂halfLineMeasure) =
      ∫ r in Ioc (0 : ℝ) R, r^(4*N+6)*bubble r^6 := by
  have he : (fun r => (innerWeight R (2*N+3) r)^2) =
      (Icc (0 : ℝ) R).indicator (fun r => r^(4*N+6)*bubble r^6) := by
    funext r
    by_cases hr : r ∈ Icc (0 : ℝ) R
    · rw [innerWeight,indicator_of_mem hr,indicator_of_mem hr,w_eq_bubble,
        mul_pow,← pow_mul,← pow_mul]
      congr 1
      congr 1
      omega
    · simp only [innerWeight,indicator_of_notMem hr,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  change (∫ r in Ioi (0 : ℝ), (innerWeight R (2*N+3) r)^2) = _
  rw [he,setIntegral_indicator measurableSet_Icc]
  have hint : Ioi (0 : ℝ) ∩ Icc 0 R = Ioc 0 R := by
    ext r
    simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.le,h.2⟩⟩
  rw [hint]

theorem inner_pairing_interval (R : ℝ) (inside : ℝ → ℝ)
    (hi : ∀ r, R < r → inside r = 0) (n : ℕ) (f : E) :
    (∫ rho, (B n rho*inside rho : ℝ)*f rho ∂halfLineMeasure) =
      ∫ rho in Ioc (0 : ℝ) R, (B n rho*inside rho : ℝ)*f rho := by
  let F : ℝ → ℂ := fun rho => (B n rho*inside rho : ℝ)*f rho
  have he : (Ioi (0 : ℝ)).indicator F = (Ioc (0 : ℝ) R).indicator F := by
    funext rho
    by_cases hzero : 0 < rho
    · by_cases hupper : rho ≤ R
      · simp only [indicator_of_mem (show rho ∈ Ioi (0 : ℝ) from hzero),
          indicator_of_mem (show rho ∈ Ioc (0 : ℝ) R from ⟨hzero,hupper⟩)]
      · have hz : F rho = 0 := by simp [F,hi rho (lt_of_not_ge hupper)]
        simp only [indicator_of_mem (show rho ∈ Ioi (0 : ℝ) from hzero),indicator_of_notMem
          (show rho ∉ Ioc (0 : ℝ) R from fun h => hupper h.2),hz]
    · simp only [indicator_of_notMem (show rho ∉ Ioi (0 : ℝ) from hzero),indicator_of_notMem
        (show rho ∉ Ioc (0 : ℝ) R from fun h => hzero h.1)]
  change (∫ rho in Ioi (0 : ℝ), F rho) = ∫ rho in Ioc (0 : ℝ) R, F rho
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioc,he]

/-- Corrected full environment 6: composition, explicit finite-rank terms,
reverse adjoint, and the unsquared Hilbert--Schmidt bound for every basis.
The outer and inner square integrals are exactly the original r^(-6-4N)W^6
and rho^(4N+6)W^6 integrals on their indicated ranges. -/
theorem original06_corrected {ι : Type*} (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (outer inside : ℝ → ℝ)
      (hR : 0 < R) (hmo : Measurable outer) (hmi : Measurable inside)
      (ho : ∀ r, r < 2*R → outer r = 0) (hi : ∀ r, R < r → inside r = 0)
      (hob : ∀ r, |outer r| ≤ 1) (hib : ∀ r, |inside r| ≤ 1),
      ∃ Erem : E →L[ℂ] E,
        let a : ℕ → HBL.L2Kernel.RealL2 halfLineMeasure := fun n =>
          (outer_factor_memLp R n outer hR hmo ho hob).toLp _
        let b : ℕ → HBL.L2Kernel.RealL2 halfLineMeasure := fun n =>
          (inner_factor_memLp R n inside hR hmi hi hib).toLp _
        let T := (cutoffMul outer hmo hob).comp
          (hartreeComplexOperator.comp (cutoffMul inside hmi hib))
        (T = (∑ n ∈ Finset.range (N+1),
          InnerProductSpace.rankOne ℂ (liftReal (a n)) (liftReal (b n))) + Erem) ∧
        (∀ n, (InnerProductSpace.rankOne ℂ (liftReal (a n)) (liftReal (b n))).rank ≤ 1) ∧
        (∀ n, liftReal (a n) ≠ 0 → liftReal (b n) ≠ 0 →
          (InnerProductSpace.rankOne ℂ (liftReal (a n)) (liftReal (b n))).rank = 1) ∧
        (∀ n (f : E),
          (InnerProductSpace.rankOne ℂ (liftReal (a n)) (liftReal (b n)) f : ℝ → ℂ)
            =ᵐ[halfLineMeasure] fun r => (outer r*A n r : ℝ) *
              (∫ rho in Ioc (0 : ℝ) R, (B n rho*inside rho : ℝ)*f rho)) ∧
        (ContinuousLinearMap.adjoint T =
          (cutoffMul inside hmi hib).comp
            (hartreeComplexOperator.comp (cutoffMul outer hmo hob))) ∧
        ((cutoffMul inside hmi hib).comp
            (hartreeComplexOperator.comp (cutoffMul outer hmo hob)) =
          (∑ n ∈ Finset.range (N+1),
            InnerProductSpace.rankOne ℂ (liftReal (b n)) (liftReal (a n))) +
            ContinuousLinearMap.adjoint Erem) ∧
        (∀ basis : HilbertBasis ι ℂ E,
          Summable (fun i => ‖Erem (basis i)‖^2) ∧
          hilbertSchmidtNorm basis Erem ≤
            C * Real.sqrt (∫ r in Ici (2*R), (r⁻¹)^(4*N+6)*bubble r^6) *
              Real.sqrt (∫ r in Ioc (0 : ℝ) R, r^(4*N+6)*bubble r^6)) := by
  obtain ⟨C,hC,h⟩ := normalized_cutoff_combined (ι := ι) N
  refine ⟨C,hC,?_⟩
  intro R outer inside hR hmo hmi ho hi hob hib
  obtain ⟨hk,he,hr,hdecomp,hrank,hadj,hHS⟩ :=
    h R outer inside hR hmo hmi ho hi hob hib
  let Er := operator (liftReal (he.toLp _))
  refine ⟨Er,?_,hrank,?_,?_,?_,?_,?_⟩
  · simpa only [cutoff_kernel_eq_composition outer inside hmo hmi hob hib hk]
      using hdecomp
  · intro n ha hb
    exact complex_rankOne_exact _ _ ha hb
  · intro n f
    have hh := actual_rank_one_apply outer inside n
      (outer_factor_memLp R n outer hR hmo ho hob)
      (inner_factor_memLp R n inside hR hmi hi hib) f
    rw [inner_pairing_interval R inside hi n f] at hh
    exact hh
  · rw [← cutoff_kernel_eq_composition outer inside hmo hmi hob hib hk]
    rw [hadj,cutoff_kernel_eq_composition inside outer hmi hmo hib hob hr]
  · have hd := congrArg (fun S : E →L[ℂ] E => ContinuousLinearMap.adjoint S) hdecomp
    rw [hadj,cutoff_kernel_eq_composition inside outer hmi hmo hib hob hr] at hd
    simpa only [map_add,map_sum,adjoint_rank_one] using hd
  · intro basis
    obtain ⟨hs,hbound⟩ := hHS basis
    refine ⟨hs,?_⟩
    have hsqrt := sqrt_bound
      (integral_nonneg (fun r => sq_nonneg (outerWeight R (2*N+3) r)))
      (integral_nonneg (fun r => sq_nonneg (innerWeight R (2*N+3) r))) hC.le hbound
    rw [outer_weight_integral N R hR,inner_weight_integral N R] at hsqrt
    exact hsqrt

#print axioms cutoff_kernel_eq_composition
#print axioms original06_corrected
end HBL.V7.Original06Corrected
