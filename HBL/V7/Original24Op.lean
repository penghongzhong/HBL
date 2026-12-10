module
public import HBL.V7.Original24Combined
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A narrow-import version of the tensor tests in HBL.V7.ComplexKernel.
The Bessel step is phrased directly for a weak realization. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace HBL.V7.Item24
open Item23
section Hilbert
variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

abbrev L2C (μ : Measure α) := Lp ℂ 2 μ
abbrev K2C (μ : Measure α) := Lp ℂ 2 (μ.prod μ)

theorem tensor_memLp (g f : L2C μ) :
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
theorem basis_test (K : K2C μ) (A : L2C μ →L[ℂ] L2C μ)
    (test : ∀ g f, inner ℂ g (A f) = inner ℂ (tensor g f) K)
    (b : HilbertBasis ι ℂ (L2C μ)) :
    Summable (fun i => ‖A (b i)‖ ^ 2) ∧
      (∑' i, ‖A (b i)‖ ^ 2) ≤ ‖K‖ ^ 2 := by
  let v : ι × ι → K2C μ := fun p => tensor (b p.2) (b p.1)
  have hv : Orthonormal ℂ v := tensor_basis_orthonormal b
  let F : ι × ι → ℝ := fun p => ‖inner ℂ (v p) K‖ ^ 2
  have hs : Summable F := hv.inner_products_summable K
  have hb : (∑' p,F p) ≤ ‖K‖ ^ 2 := hv.tsum_inner_products_le K
  have hrow (i : ι) :
      (∑' j,F (i,j)) = ‖A (b i)‖ ^ 2 := by
    let x := A (b i)
    have hp := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
    have he (j : ι) :
        (inner ℂ x (b j)*inner ℂ (b j) x).re = F (i,j) := by
      have hc : inner ℂ x (b j) = conj (inner ℂ (b j) x) :=
        (inner_conj_symm _ _).symm
      rw [hc,Complex.conj_mul']
      change ((‖inner ℂ (b j) x‖ : ℂ)^2).re = F (i,j)
      rw [← Complex.ofReal_pow,Complex.ofReal_re]
      dsimp [F,v,x]
      rw [test]
    change HasSum (fun j => (inner ℂ x (b j)*inner ℂ (b j) x).re)
      (inner ℂ x x).re at hp
    simp_rw [he] at hp
    have hh := hp.tsum_eq
    rw [show (inner ℂ x x).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x] at hh
    exact hh
  have hsum := hs.prod
  have htotal := hs.tsum_prod
  simp_rw [hrow] at hsum htotal
  exact ⟨hsum,htotal ▸ hb⟩


end Hilbert

abbrev X := L2C μ
abbrev Op := X →L[ℂ] X

variable {η : ℝ → ℝ} {R L : ℝ} {T M : Op}

def realizes (M : Op) (η : ℝ → ℝ) : Prop :=
  ∀ f : X, ∀ᵐ x ∂μ, M f x = (η x:ℂ) * f x

def comm (T M : Op) : Op := T.comp M - M.comp T

def row (f g : X) (p : ℝ × ℝ) : ℂ :=
  (hartreeKernel p.1 p.2 : ℂ) * (conj (g p.1) * f p.2)

structure Test (T : Op) : Prop where
  finite : ∀ f g, Integrable (row f g) ν
  pairing : ∀ f g, inner ℂ g (T f) = ∫ p, row f g p ∂ν

theorem self (hm : realizes M η) (f g : X) : inner ℂ g (M f) = inner ℂ (M g) f := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm f,hm g] with x hx hy
  rw [hx,hy]
  simp [RCLike.inner_apply, mul_assoc, mul_left_comm]



def lift {η : ℝ → ℝ} (hk : MemLp (Function.uncurry (kernel η)) 2 ν) : K2C μ :=
  Complex.ofRealCLM.compLp (hk.toLp _)

theorem lift_ae (hk : MemLp (Function.uncurry (kernel η)) 2 ν) :
    ∀ᵐ p ∂ν, lift hk p = (kernel η p.1 p.2 : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp' (hk.toLp _),hk.coeFn_toLp] with p hp hq
  rw [lift,hp,hq,Complex.ofRealCLM_apply]
  rfl

theorem lift_norm (hk : MemLp (Function.uncurry (kernel η)) 2 ν) :
    ‖lift hk‖^2 = ∫ p : ℝ × ℝ, kernel η p.1 p.2 ^ 2 ∂ν := by
  have hn : ∀ᵐ x ∂ν, ‖lift hk x‖ = ‖(hk.toLp _) x‖ := by
    filter_upwards [lift_ae hk,hk.coeFn_toLp] with x hx hy
    rw [hx,hy,Complex.norm_real]
    rfl
  have he : ‖lift hk‖ = ‖hk.toLp _‖ := by
    rw [Lp.norm_def,Lp.norm_def]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_norm_ae (p := 2) (Lp.aestronglyMeasurable (lift hk))
        (Lp.aestronglyMeasurable (hk.toLp _)) hn)
  rw [he, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.coeFn_toLp] with p hp
  rw [hp,Real.inner_apply]
  simp [Function.uncurry,pow_two]

theorem identify (hT : Test T) (hm : realizes M η)
    (hk : MemLp (Function.uncurry (kernel η)) 2 ν) (g f : X) :
    inner ℂ g (comm T M f) = inner ℂ (tensor g f) (lift hk) := by
  rw [comm,sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,inner_sub_right,self hm,hT.pairing,
    hT.pairing,← integral_sub (hT.finite (M f) g) (hT.finite f (M g)),L2.inner_def]
  apply integral_congr_ae
  have hf := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (hm f)
  have hg := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (hm g)
  filter_upwards [hf,hg,lift_ae hk,tensor_ae g f] with p hf' hg' hp ht
  change M f p.2 = _ at hf'
  change M g p.1 = _ at hg'
  rw [row,row,hf',hg',hp,ht,kernel]
  simp [RCLike.inner_apply]
  ring

theorem full_operator {ι : Type*} (m : Mask η 1 L) (hR : 0 < R)
    (hT : Test T) (hm : realizes M (fun x => η (x/R))) :
    (∀ b : HilbertBasis ι ℂ X, Summable (fun i => ‖comm T M (b i)‖^2) ∧
      (∑' i, ‖comm T M (b i)‖^2) ≤ Item24.cost L * R⁻¹^7) ∧
    (∀ f, ‖comm T M f‖ ≤ Real.sqrt (Item24.cost L * R⁻¹^7) * ‖f‖) := by
  obtain ⟨hk,he⟩ := global_square (scale m hR)
  rw [← lift_norm hk] at he
  have hi := identify hT hm hk
  constructor
  · intro b
    obtain ⟨hs,ht⟩ := basis_test (lift hk) _ hi b
    exact ⟨hs,ht.trans he⟩
  · intro f
    let u := comm T M f
    have huv : ‖u‖ * ‖u‖ ≤ ‖u‖ * (Real.sqrt (Item24.cost L * R⁻¹^7) * ‖f‖) := by
      calc
        _ = ‖inner ℂ u u‖ := by simp [inner_self_eq_norm_sq_to_K,pow_two]
        _ = ‖inner ℂ (tensor u f) (lift hk)‖ := by rw [← hi u f]
        _ ≤ ‖tensor u f‖ * ‖lift hk‖ := norm_inner_le_norm _ _
        _ ≤ _ := by
          rw [tensor_norm,mul_assoc,mul_comm ‖f‖]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le he) (norm_nonneg _)) (norm_nonneg _)
    by_cases h : u = 0
    · change ‖u‖ ≤ _
      rw [h,norm_zero]
      positivity
    exact le_of_mul_le_mul_left huv (norm_pos_iff.mpr h)

theorem symmetric (hT : Test T) (f g : X) : inner ℂ g (T f) = inner ℂ (T g) f := by
  calc
    _ = ∫ p, row f g p ∂ν := hT.pairing f g
    _ = ∫ p : ℝ × ℝ, row f g p.swap ∂ν :=
      (integral_prod_swap (μ := μ) (ν := μ) (row f g)).symm
    _ = ∫ p : ℝ × ℝ, conj (row g f p) ∂ν := by
      apply integral_congr_ae
      filter_upwards with p
      simp [row,hartreeKernel_symm p.2 p.1,mul_comm]
    _ = _ := by rw [integral_conj,← hT.pairing,inner_conj_symm]

theorem anti (hT : Test T) (hm : realizes M η) :
    ContinuousLinearMap.adjoint (comm T M) = -comm T M := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  simp only [comm,neg_apply,sub_apply,
    ContinuousLinearMap.comp_apply,inner_neg_left,inner_sub_left,inner_sub_right]
  rw [symmetric hT (M g) f,self hm (T g) f,self hm g (T f),symmetric hT g (M f),neg_sub]

#print axioms anti

#print axioms basis_test
#print axioms identify
#print axioms full_operator
end HBL.V7.Item24


