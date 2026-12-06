import HBL.V7.CutoffRemainderHS
import HBL.V7.ComplexKernel
import Mathlib.Tactic

noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators
namespace HBL.V7.CutoffComplexBridge
open HBL.V7.ComplexKernel
open HBL.V7.CutoffMultipole HBL.V7.CutoffWeights HBL.V7.CutoffRemainderHS
open HBL.V7.CutoffOperator HBL.Modulation.AffineTail

section Lift
variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

def liftReal (u : Lp ℝ 2 ν) : Lp ℂ 2 ν :=
  Complex.ofRealCLM.compLp u

theorem liftReal_ae (u : Lp ℝ 2 ν) :
    (liftReal u : β → ℂ) =ᵐ[ν] fun x => (u x : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp' u] with x hx
  change (Complex.ofRealCLM.compLp u) x = _
  rw [hx,Complex.ofRealCLM_apply]
  rfl

theorem liftReal_norm (u : Lp ℝ 2 ν) : ‖liftReal u‖ = ‖u‖ := by
  have hn : ∀ᵐ x ∂ν, ‖liftReal u x‖ = ‖u x‖ := by
    filter_upwards [liftReal_ae u] with x hx
    rw [hx]
    simp
  rw [Lp.norm_def,Lp.norm_def]
  exact congrArg ENNReal.toReal
    (eLpNorm_congr_norm_ae (p := 2) (Lp.aestronglyMeasurable (liftReal u))
      (Lp.aestronglyMeasurable u) hn)

theorem liftReal_add (u v : Lp ℝ 2 ν) :
    liftReal (u+v) = liftReal u+liftReal v := by
  apply Lp.ext (μ := ν)
  filter_upwards [liftReal_ae (u+v),liftReal_ae u,liftReal_ae v,
    Lp.coeFn_add u v,Lp.coeFn_add (liftReal u) (liftReal v)]
    with x h0 h1 h2 h3 h4
  rw [h0,h4]
  simp only [Pi.add_apply,h3,h1,h2,Complex.ofReal_add]

theorem liftReal_zero : liftReal (0 : Lp ℝ 2 ν) = 0 := by
  apply Lp.ext (μ := ν)
  filter_upwards [liftReal_ae (0 : Lp ℝ 2 ν),Lp.coeFn_zero ℝ 2 ν,
    Lp.coeFn_zero ℂ 2 ν] with x h0 h1 h2
  rw [h0,h1,h2]
  rfl
end Lift

section Operators
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

theorem liftReal_tensor (a b : HBL.L2Kernel.RealL2 μ) :
    liftReal (HBL.L2Kernel.tensor a b) = tensor (liftReal a) (liftReal b) := by
  apply Lp.ext (μ := μ.prod μ)
  have ha := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (liftReal_ae a)
  have hb := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (liftReal_ae b)
  filter_upwards [liftReal_ae (HBL.L2Kernel.tensor a b),
    HBL.L2Kernel.tensor_ae a b,tensor_ae (liftReal a) (liftReal b),ha,hb]
    with p h0 h1 h2 h3 h4
  change liftReal a p.1 = (a p.1 : ℂ) at h3
  change liftReal b p.2 = (b p.2 : ℂ) at h4
  rw [h0,h1,h2,h3,h4]
  simp

theorem complex_operator_add (K L : K2C μ) :
    operator (K+L) = operator K+operator L := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  simp only [ContinuousLinearMap.add_apply,inner_operator,inner_add_left]

theorem complex_operator_zero : operator (0 : K2C μ) = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [inner_operator]
  simp

theorem complex_operator_tensor (a b : L2C μ) :
    operator (tensor a b) = InnerProductSpace.rankOne ℂ a b := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [inner_operator,tensor_inner]
  simp only [InnerProductSpace.rankOne_apply,inner_smul_left,inner_conj_symm]
  ring

theorem complexify_finite_rank (s : Finset ℕ) (a b : ℕ → HBL.L2Kernel.RealL2 μ)
    (E : HBL.L2Kernel.RealKernelL2 μ) :
    operator (liftReal ((∑ n ∈ s,HBL.L2Kernel.tensor (a n) (b n))+E)) =
      (∑ n ∈ s,InnerProductSpace.rankOne ℂ (liftReal (a n)) (liftReal (b n))) +
        operator (liftReal E) := by
  rw [liftReal_add,complex_operator_add]
  congr 1
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,liftReal_zero,complex_operator_zero]
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn,Finset.sum_insert hn,liftReal_add,complex_operator_add,
      liftReal_tensor,complex_operator_tensor,ih]
end Operators

theorem actual_complex_cutoff_HS_sq {ι : Type*} (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (outer inside : ℝ → ℝ),
      0 < R → Measurable outer → Measurable inside →
      (∀ r, r < 2*R → outer r = 0) →
      (∀ ρ, R < ρ → inside ρ = 0) →
      (∀ r, |outer r| ≤ 1) → (∀ ρ, |inside ρ| ≤ 1) →
      ∃ hk : MemLp (Function.uncurry (cutoffRemainder outer inside N))
          2 (halfLineMeasure.prod halfLineMeasure),
        ∀ basis : HilbertBasis ι ℂ (L2C halfLineMeasure),
        let K := liftReal (hk.toLp (Function.uncurry (cutoffRemainder outer inside N)))
        Summable (fun i => ‖operator K (basis i)‖^2) ∧
        (∑' i, ‖operator K (basis i)‖^2) ≤
          C^2 * (∫ r, (outerWeight R (2*N+3) r)^2 ∂halfLineMeasure) *
            (∫ r, (innerWeight R (2*N+3) r)^2 ∂halfLineMeasure) := by
  obtain ⟨C,hC,h⟩ := actual_cutoff_majorant N
  refine ⟨C,hC,?_⟩
  intro R outer inside hR hmo hmi ho hi hob hib
  let a : HBL.L2Kernel.RealL2 halfLineMeasure :=
    (outerWeight_memLp R (2*N+3) hR).toLp (outerWeight R (2*N+3))
  let b : HBL.L2Kernel.RealL2 halfLineMeasure :=
    (innerWeight_memLp R (2*N+3) hR).toLp (innerWeight R (2*N+3))
  let k := Function.uncurry (cutoffRemainder outer inside N)
  have hm : AEStronglyMeasurable k (halfLineMeasure.prod halfLineMeasure) :=
    (remainder_measurable outer inside hmo hmi N).aestronglyMeasurable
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
    exact h R outer inside hR ho hi hob hib p.1 p.2 hp.1.le hp.2.le
  let hk := dominated_kernel_memLp k hm a b C hC.le hbound
  refine ⟨hk,?_⟩
  intro basis
  dsimp only
  have hs := complex_kernel_HS (liftReal (hk.toLp k)) basis
  have hn := dominated_kernel_norm_sq k hm a b C hC.le hbound
  have hna : ‖a‖^2 = ∫ r, (outerWeight R (2*N+3) r)^2 ∂halfLineMeasure :=
    actual_weight_L2_norm_sq _ (outerWeight_memLp R (2*N+3) hR)
  have hnb : ‖b‖^2 = ∫ r, (innerWeight R (2*N+3) r)^2 ∂halfLineMeasure :=
    actual_weight_L2_norm_sq _ (innerWeight_memLp R (2*N+3) hR)
  rw [hna,hnb] at hn
  rw [liftReal_norm] at hs
  exact ⟨hs.1,hs.2.trans hn⟩

#print axioms liftReal_ae
#print axioms liftReal_norm
#print axioms liftReal_add
#print axioms liftReal_zero
#print axioms liftReal_tensor
#print axioms complex_operator_add
#print axioms complex_operator_zero
#print axioms complex_operator_tensor
#print axioms complexify_finite_rank
#print axioms actual_complex_cutoff_HS_sq
end HBL.V7.CutoffComplexBridge
