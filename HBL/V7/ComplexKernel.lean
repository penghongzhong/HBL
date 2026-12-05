import HBL.HartreeKernelShortRange
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
Complex-valued integral-kernel realization for v7 environment 7.
The sesquilinear tensor is g(x) * conj(f(y)). Riesz duality constructs
the genuine complex-linear operator and Bessel/Parseval prove the
Hilbert--Schmidt series bound, with no spectral assumptions.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators
namespace HBL.V7.ComplexKernel
open HBL.Modulation.AffineTail

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

abbrev L2C (μ : Measure α) := Lp ℂ 2 μ
abbrev K2C (μ : Measure α) := Lp ℂ 2 (μ.prod μ)

private theorem tensor_memLp (g f : L2C μ) :
    MemLp (fun p : α × α => g p.1 * conj (f p.2)) 2 (μ.prod μ) := by
  have hg := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1
    (Lp.memLp g)
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1
    (Lp.memLp f)
  have hp := hg.mul_prod hf
  have hgm := (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
  have hfm := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
  have hm : AEStronglyMeasurable (fun p : α × α => g p.1 * conj (f p.2))
      (μ.prod μ) :=
    hgm.mul (Complex.continuous_conj.comp_aestronglyMeasurable hfm)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  convert hp using 1
  ext p
  simp only [norm_mul, Complex.norm_conj, mul_pow]

def tensor (g f : L2C μ) : K2C μ :=
  (tensor_memLp g f).toLp (fun p : α × α => g p.1 * conj (f p.2))

theorem tensor_ae (g f : L2C μ) :
    (tensor g f : α × α → ℂ) =ᵐ[μ.prod μ]
      fun p => g p.1 * conj (f p.2) :=
  (tensor_memLp g f).coeFn_toLp

theorem tensor_inner (g f h k : L2C μ) :
    inner ℂ (tensor g f) (tensor h k) = inner ℂ g h * inner ℂ k f := by
  rw [L2.inner_def]
  have he : (fun p : α × α =>
        inner ℂ ((tensor g f : K2C μ) p) (tensor h k p)) =ᵐ[μ.prod μ]
      fun p => inner ℂ (g p.1) (h p.1) * inner ℂ (k p.2) (f p.2) := by
    filter_upwards [tensor_ae g f, tensor_ae h k] with p h1 h2
    rw [h1,h2]
    simp [RCLike.inner_apply, map_mul, mul_comm, mul_left_comm]
  rw [integral_congr_ae he]
  rw [MeasureTheory.integral_prod_mul
    (fun x : α => inner ℂ (g x) (h x)) (fun y : α => inner ℂ (k y) (f y))]
  rfl

theorem tensor_norm (g f : L2C μ) : ‖tensor g f‖ = ‖g‖ * ‖f‖ := by
  have h := tensor_inner g f g f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  have hr : ‖tensor g f‖ ^ 2 = ‖g‖ ^ 2 * ‖f‖ ^ 2 := by
    exact_mod_cast h
  nlinarith [norm_nonneg (tensor g f), mul_nonneg (norm_nonneg g) (norm_nonneg f)]

theorem tensor_add_left (g h f : L2C μ) :
    tensor (g+h) f = tensor g f+tensor h f := by
  apply Lp.ext (μ := μ.prod μ)
  have hadd := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
    (Lp.coeFn_add g h)
  filter_upwards [tensor_ae (g+h) f,tensor_ae g f,tensor_ae h f,hadd,
    Lp.coeFn_add (tensor g f) (tensor h f)] with p h0 h1 h2 hp hs
  rw [h0,hs]
  simp only [Pi.add_apply,h1,h2,hp]
  ring

theorem tensor_add_right (g f h : L2C μ) :
    tensor g (f+h) = tensor g f+tensor g h := by
  apply Lp.ext (μ := μ.prod μ)
  have hadd := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae
    (Lp.coeFn_add f h)
  filter_upwards [tensor_ae g (f+h),tensor_ae g f,tensor_ae g h,hadd,
    Lp.coeFn_add (tensor g f) (tensor g h)] with p h0 h1 h2 hp hs
  rw [h0,hs]
  simp only [Pi.add_apply,h1,h2,hp,map_add]
  ring

theorem tensor_smul_left (c : ℂ) (g f : L2C μ) :
    tensor (c • g) f = c • tensor g f := by
  apply Lp.ext (μ := μ.prod μ)
  have hs := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
    (Lp.coeFn_smul c g)
  filter_upwards [tensor_ae (c • g) f,tensor_ae g f,hs,
    Lp.coeFn_smul c (tensor g f)] with p h0 h1 hp hout
  rw [h0,hout]
  simp only [Pi.smul_apply,smul_eq_mul,h1,hp]
  ring

theorem tensor_smul_right (c : ℂ) (g f : L2C μ) :
    tensor g (c • f) = conj c • tensor g f := by
  apply Lp.ext (μ := μ.prod μ)
  have hs := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae
    (Lp.coeFn_smul c f)
  filter_upwards [tensor_ae g (c • f),tensor_ae g f,hs,
    Lp.coeFn_smul (conj c) (tensor g f)] with p h0 h1 hp hout
  rw [h0,hout]
  simp only [Pi.smul_apply,smul_eq_mul,h1,hp,map_mul]
  ring

def tensorRight (f : L2C μ) : L2C μ →L[ℂ] K2C μ :=
  LinearMap.mkContinuous
    { toFun := fun g => tensor g f
      map_add' := fun g h => tensor_add_left g h f
      map_smul' := fun c g => tensor_smul_left c g f }
    ‖f‖ (fun g => by
      change ‖tensor g f‖ ≤ ‖f‖ * ‖g‖
      rw [tensor_norm,mul_comm ‖g‖ ‖f‖])

def functional (K : K2C μ) (f : L2C μ) : L2C μ →L[ℂ] ℂ :=
  (innerSL ℂ K) ∘L tensorRight f

theorem functional_apply (K : K2C μ) (f g : L2C μ) :
    functional K f g = inner ℂ K (tensor g f) := rfl

def applied (K : K2C μ) (f : L2C μ) : L2C μ :=
  (InnerProductSpace.toDual ℂ (L2C μ)).symm (functional K f)

theorem inner_applied (K : K2C μ) (f g : L2C μ) :
    inner ℂ (applied K f) g = inner ℂ K (tensor g f) := by
  unfold applied
  rw [InnerProductSpace.toDual_symm_apply,functional_apply]

theorem applied_add (K : K2C μ) (f h : L2C μ) :
    applied K (f+h) = applied K f+applied K h := by
  apply ext_inner_right ℂ
  intro g
  rw [inner_applied,tensor_add_right,inner_add_right,inner_add_left,
    inner_applied,inner_applied]

theorem applied_smul (K : K2C μ) (c : ℂ) (f : L2C μ) :
    applied K (c • f) = c • applied K f := by
  apply ext_inner_right ℂ
  intro g
  rw [inner_applied,tensor_smul_right,inner_smul_right,inner_smul_left,inner_applied]

theorem applied_norm_le (K : K2C μ) (f : L2C μ) :
    ‖applied K f‖ ≤ ‖K‖ * ‖f‖ := by
  change ‖(InnerProductSpace.toDual ℂ (L2C μ)).symm (functional K f)‖ ≤ _
  rw [(InnerProductSpace.toDual ℂ (L2C μ)).symm.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg K) (norm_nonneg f)) ?_
  intro g
  rw [functional_apply]
  calc
    ‖inner ℂ K (tensor g f)‖ ≤ ‖K‖ * ‖tensor g f‖ :=
      norm_inner_le_norm _ _
    _ = ‖K‖ * ‖f‖ * ‖g‖ := by rw [tensor_norm]; ring

def operator (K : K2C μ) : L2C μ →L[ℂ] L2C μ :=
  LinearMap.mkContinuous
    { toFun := applied K
      map_add' := applied_add K
      map_smul' := applied_smul K }
    ‖K‖ (applied_norm_le K)

theorem inner_operator (K : K2C μ) (f g : L2C μ) :
    inner ℂ (operator K f) g = inner ℂ K (tensor g f) :=
  inner_applied K f g

theorem inner_operator_rev (K : K2C μ) (f g : L2C μ) :
    inner ℂ g (operator K f) = inner ℂ (tensor g f) K := by
  calc
    _ = conj (inner ℂ (operator K f) g) := (inner_conj_symm _ _).symm
    _ = _ := by rw [inner_operator,inner_conj_symm]

theorem tensor_basis_orthonormal (b : HilbertBasis ι ℂ (L2C μ)) :
    Orthonormal ℂ (fun p : ι × ι => tensor (b p.2) (b p.1)) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro p q
  rw [tensor_inner]
  have hb := orthonormal_iff_ite.mp b.orthonormal
  rw [hb,hb]
  by_cases h1 : p.1=q.1 <;> by_cases h2 : p.2=q.2 <;>
    simp [h1,h2,Prod.ext_iff,eq_comm]

/-- Parseval in the output index and Bessel in the product space. -/
theorem complex_kernel_HS (K : K2C μ) (b : HilbertBasis ι ℂ (L2C μ)) :
    Summable (fun i => ‖operator K (b i)‖ ^ 2) ∧
      (∑' i, ‖operator K (b i)‖ ^ 2) ≤ ‖K‖ ^ 2 := by
  let v : ι × ι → K2C μ := fun p => tensor (b p.2) (b p.1)
  have hv : Orthonormal ℂ v := tensor_basis_orthonormal b
  let F : ι × ι → ℝ := fun p => ‖inner ℂ (v p) K‖ ^ 2
  have hs : Summable F := hv.inner_products_summable K
  have hb : (∑' p,F p) ≤ ‖K‖ ^ 2 := hv.tsum_inner_products_le K
  have hrow (i : ι) :
      (∑' j,F (i,j)) = ‖operator K (b i)‖ ^ 2 := by
    let x := operator K (b i)
    have hp := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
    have he (j : ι) :
        (inner ℂ x (b j)*inner ℂ (b j) x).re = F (i,j) := by
      have hc : inner ℂ x (b j) = conj (inner ℂ (b j) x) :=
        (inner_conj_symm _ _).symm
      rw [hc,Complex.conj_mul']
      change ((‖inner ℂ (b j) x‖ : ℂ)^2).re = F (i,j)
      rw [← Complex.ofReal_pow,Complex.ofReal_re]
      dsimp [F,v,x]
      rw [inner_operator_rev]
    change HasSum (fun j => (inner ℂ x (b j)*inner ℂ (b j) x).re)
      (inner ℂ x x).re at hp
    simp_rw [he] at hp
    have hh := hp.tsum_eq
    rw [inner_self_eq_norm_sq_to_K] at hh
    rw [← Complex.ofReal_pow,Complex.ofReal_re] at hh
    exact hh
  have hsum := hs.prod
  have htotal := hs.tsum_prod
  simp_rw [hrow] at hsum htotal
  exact ⟨hsum,htotal ▸ hb⟩

def hartreeComplexK : K2C halfLineMeasure :=
  Complex.ofRealCLM.compLp hartreeKernelL2

theorem hartreeComplexK_ae :
    (hartreeComplexK : ℝ × ℝ → ℂ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      fun p => (hartreeKernel p.1 p.2 : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp' hartreeKernelL2,
    hartreeKernelL2_ae] with p h1 h2
  change (Complex.ofRealCLM.compLp hartreeKernelL2) p = _
  rw [h1,h2,Complex.ofRealCLM_apply]
  rfl

def hartreeComplexOperator : L2C halfLineMeasure →L[ℂ] L2C halfLineMeasure :=
  operator hartreeComplexK

theorem hartree_complex_HS (b : HilbertBasis ι ℂ (L2C halfLineMeasure)) :
    Summable (fun i => ‖hartreeComplexOperator (b i)‖ ^ 2) ∧
      (∑' i, ‖hartreeComplexOperator (b i)‖ ^ 2) ≤ ‖hartreeComplexK‖ ^ 2 :=
  complex_kernel_HS hartreeComplexK b

/-- Identification of the kernel against arbitrary complex L2 test vectors. -/
theorem hartree_complex_weak_apply (f g : L2C halfLineMeasure) :
    inner ℂ g (hartreeComplexOperator f) =
      ∫ p : ℝ × ℝ, (hartreeKernel p.1 p.2 : ℂ) *
        (conj (g p.1)*f p.2) ∂(halfLineMeasure.prod halfLineMeasure) := by
  change inner ℂ g (operator hartreeComplexK f) = _
  rw [inner_operator_rev,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hartreeComplexK_ae,tensor_ae g f] with p hk ht
  rw [hk,ht]
  simp [RCLike.inner_apply, map_mul, mul_comm, mul_left_comm]

#print axioms tensor_inner
#print axioms tensor_norm
#print axioms inner_operator
#print axioms tensor_basis_orthonormal
#print axioms complex_kernel_HS
#print axioms hartreeComplexK_ae
#print axioms hartree_complex_HS
#print axioms hartree_complex_weak_apply
end HBL.V7.ComplexKernel
