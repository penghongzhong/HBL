import HBL.V7.CutoffRemainderHS
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory
namespace HBL.V7.CutoffFiniteRank
open HBL.V7.CutoffWeights HBL.V7.CutoffOperator HBL.V7.CutoffRemainderHS
open HBL.V7.CutoffMultipole HBL.V7.KernelEuler HBL.V7.Multipole HBL.V7.BubbleEuler
open HBL.Modulation.AffineTail HBL.L2Kernel

theorem bounded_weight_memLp (f g : ℝ → ℝ) (hf : Measurable f)
    (hg : MemLp g 2 halfLineMeasure) (C : ℝ)
    (hb : ∀ᵐ r ∂halfLineMeasure, |f r| ≤ C * |g r|) :
    MemLp f 2 halfLineMeasure := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  refine (hg.integrable_sq.const_mul (C^2)).mono'
    (hf.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hb] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    f r ^ 2 = |f r| ^ 2 := (sq_abs _).symm
    _ ≤ (C * |g r|)^2 := pow_le_pow_left₀ (abs_nonneg _) hr 2
    _ = C^2*(g r)^2 := by rw [mul_pow,sq_abs]

theorem outer_factor_memLp (R : ℝ) (n : ℕ) (outer : ℝ → ℝ)
    (hR : 0 < R) (hm : Measurable outer)
    (hs : ∀ r, r < 2*R → outer r = 0) (hb : ∀ r, |outer r| ≤ 1) :
    MemLp (fun r => outer r * A n r) 2 halfLineMeasure := by
  let c : ℝ := 16*Real.pi*hartreeKappa*coeff n
  apply bounded_weight_memLp _ (outerWeight R (2*n+1))
    (hm.mul (A_measurable n)) (outerWeight_memLp R (2*n+1) hR) |c|
  filter_upwards with r
  change |outer r * A n r| ≤ |c| * |outerWeight R (2*n+1) r|
  by_cases hr : r ∈ Ici (2*R)
  · have he : A n r = c * outerWeight R (2*n+1) r := by
      rw [outerWeight,indicator_of_mem hr]
      unfold A c
      rw [w_eq_bracket]
      ring
    rw [he,abs_mul,abs_mul]
    calc
      |outer r| * (|c| * |outerWeight R (2*n+1) r|) ≤
          1 * (|c| * |outerWeight R (2*n+1) r|) :=
        mul_le_mul_of_nonneg_right (hb r) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := one_mul _
  · have hlt : r < 2*R := lt_of_not_ge hr
    rw [hs r hlt,zero_mul,abs_zero]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem inner_factor_memLp (R : ℝ) (n : ℕ) (inside : ℝ → ℝ)
    (hR : 0 < R) (hm : Measurable inside)
    (hs : ∀ r, R < r → inside r = 0) (hb : ∀ r, |inside r| ≤ 1) :
    MemLp (fun r => B n r * inside r) 2 halfLineMeasure := by
  apply bounded_weight_memLp _ (innerWeight R (2*n+1))
    ((B_measurable n).mul hm) (innerWeight_memLp R (2*n+1) hR) 1
  have hp : ∀ᵐ r ∂halfLineMeasure, r ∈ Ioi (0:ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  filter_upwards [hp] with r hr
  change |B n r * inside r| ≤ 1 * |innerWeight R (2*n+1) r|
  by_cases hri : r ∈ Icc (0:ℝ) R
  · have he : B n r = innerWeight R (2*n+1) r := by
      rw [innerWeight,indicator_of_mem hri]
      unfold B
      rw [w_eq_bracket]
    rw [he,abs_mul,one_mul]
    calc
      |innerWeight R (2*n+1) r| * |inside r| ≤
          |innerWeight R (2*n+1) r| * 1 :=
        mul_le_mul_of_nonneg_left (hb r) (abs_nonneg _)
      _ = _ := mul_one _
  · have hlt : R < r := lt_of_not_ge (fun h => hri ⟨(show 0 < r from hr).le,h⟩)
    rw [hs r hlt,mul_zero,abs_zero,one_mul]
    exact abs_nonneg _

theorem tensor_of_cutoff_ae (outer inside : ℝ → ℝ) (n : ℕ)
    (ha : MemLp (fun r => outer r * A n r) 2 halfLineMeasure)
    (hb : MemLp (fun r => B n r * inside r) 2 halfLineMeasure) :
    (tensor (ha.toLp _) (hb.toLp _) : ℝ × ℝ → ℝ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      Function.uncurry (cutoffTerm outer inside n) := by
  have h1 := (Measure.quasiMeasurePreserving_fst
    (μ := halfLineMeasure) (ν := halfLineMeasure)).ae ha.coeFn_toLp
  have h2 := (Measure.quasiMeasurePreserving_snd
    (μ := halfLineMeasure) (ν := halfLineMeasure)).ae hb.coeFn_toLp
  filter_upwards [tensor_ae (ha.toLp _) (hb.toLp _),h1,h2] with p ht hpa hpb
  change (ha.toLp (fun r => outer r * A n r)) p.1 = outer p.1 * A n p.1 at hpa
  change (hb.toLp (fun r => B n r * inside r)) p.2 = B n p.2 * inside p.2 at hpb
  rw [ht,hpa,hpb]
  rfl

theorem finite_tensor_ae (s : Finset ℕ)
    (a b : ℕ → RealL2 halfLineMeasure)
    (outer inside : ℝ → ℝ)
    (ha : ∀ n, (a n : ℝ → ℝ) =ᵐ[halfLineMeasure] fun r => outer r * A n r)
    (hb : ∀ n, (b n : ℝ → ℝ) =ᵐ[halfLineMeasure] fun r => B n r * inside r) :
    ((∑ n ∈ s, tensor (a n) (b n) : RealKernelL2 halfLineMeasure) :
      ℝ × ℝ → ℝ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
        fun p => ∑ n ∈ s, cutoffTerm outer inside n p.1 p.2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 (halfLineMeasure.prod halfLineMeasure)
  | @insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    have h1 := (Measure.quasiMeasurePreserving_fst
      (μ := halfLineMeasure) (ν := halfLineMeasure)).ae (ha n)
    have h2 := (Measure.quasiMeasurePreserving_snd
      (μ := halfLineMeasure) (ν := halfLineMeasure)).ae (hb n)
    filter_upwards [Lp.coeFn_add (tensor (a n) (b n))
      (∑ j ∈ s, tensor (a j) (b j)), tensor_ae (a n) (b n), h1,h2,ih]
      with p hp ht hpa hpb hi
    change a n p.1 = outer p.1 * A n p.1 at hpa
    change b n p.2 = B n p.2 * inside p.2 at hpb
    rw [hp,Pi.add_apply,ht,hpa,hpb,hi]
    rfl

theorem actual_finite_rank_expansion (R : ℝ) (N : ℕ) (outer inside : ℝ → ℝ)
    (hR : 0 < R) (hmo : Measurable outer) (hmi : Measurable inside)
    (ho : ∀ r, r < 2*R → outer r = 0) (hi : ∀ r, R < r → inside r = 0)
    (hob : ∀ r, |outer r| ≤ 1) (hib : ∀ r, |inside r| ≤ 1) :
    ∃ (hk : MemLp (Function.uncurry (cutoffKernel outer inside))
      2 (halfLineMeasure.prod halfLineMeasure))
      (he : MemLp (Function.uncurry (cutoffRemainder outer inside N))
      2 (halfLineMeasure.prod halfLineMeasure)),
      let a : ℕ → RealL2 halfLineMeasure := fun n =>
        (outer_factor_memLp R n outer hR hmo ho hob).toLp _
      let b : ℕ → RealL2 halfLineMeasure := fun n =>
        (inner_factor_memLp R n inside hR hmi hi hib).toLp _
      operator (hk.toLp _) =
        (∑ n ∈ Finset.range (N+1), InnerProductSpace.rankOne ℝ (a n) (b n)) +
        operator (he.toLp _) := by
  let a : ℕ → RealL2 halfLineMeasure := fun n =>
    (outer_factor_memLp R n outer hR hmo ho hob).toLp _
  let b : ℕ → RealL2 halfLineMeasure := fun n =>
    (inner_factor_memLp R n inside hR hmi hi hib).toLp _
  obtain ⟨C,hC,hhs⟩ := actual_cutoff_HS_sq (ι := ℕ) N
  obtain ⟨he,_⟩ := hhs R outer inside hR hmo hmi ho hi hob hib
  let E := he.toLp (Function.uncurry (cutoffRemainder outer inside N))
  let S : RealKernelL2 halfLineMeasure := ∑ n ∈ Finset.range (N+1), tensor (a n) (b n)
  have hS : (S : ℝ × ℝ → ℝ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      fun p => ∑ n ∈ Finset.range (N+1), cutoffTerm outer inside n p.1 p.2 :=
    finite_tensor_ae (Finset.range (N+1)) a b outer inside
      (fun n => (outer_factor_memLp R n outer hR hmo ho hob).coeFn_toLp)
      (fun n => (inner_factor_memLp R n inside hR hmi hi hib).coeFn_toLp)
  have hK : ((S + E : RealKernelL2 halfLineMeasure) : ℝ × ℝ → ℝ)
      =ᵐ[halfLineMeasure.prod halfLineMeasure] Function.uncurry (cutoffKernel outer inside) := by
    filter_upwards [Lp.coeFn_add S E,hS,he.coeFn_toLp] with p hp hs hE
    change E p = cutoffRemainder outer inside N p.1 p.2 at hE
    rw [hp,Pi.add_apply,hs,hE]
    exact (cutoff_split outer inside N p.1 p.2).symm
  have hSE : MemLp (S+E : RealKernelL2 halfLineMeasure) 2
      (halfLineMeasure.prod halfLineMeasure) := Lp.memLp (S+E)
  have hk : MemLp (Function.uncurry (cutoffKernel outer inside)) 2
      (halfLineMeasure.prod halfLineMeasure) := (memLp_congr_ae hK).mp hSE
  refine ⟨hk,he,?_⟩
  change operator (hk.toLp _) = _ + operator E
  have hEq : hk.toLp (Function.uncurry (cutoffKernel outer inside)) = S+E := by
    apply Lp.ext (μ := halfLineMeasure.prod halfLineMeasure)
    exact hk.coeFn_toLp.trans hK.symm
  rw [hEq]
  exact finite_tensor_operator (Finset.range (N+1)) a b E

#print axioms bounded_weight_memLp
#print axioms outer_factor_memLp
#print axioms inner_factor_memLp
#print axioms tensor_of_cutoff_ae
#print axioms finite_tensor_ae
#print axioms actual_finite_rank_expansion
end HBL.V7.CutoffFiniteRank
