import HBL.V7.MultipoleKernelProduct
import Mathlib.Tactic

/-!
Final identification of the weighted multipole expression with the
actual manuscript Hartree kernel minus its actual finite sum.
-/
noncomputable section
open Set Polynomial
namespace HBL.V7.KernelEuler
open HBL.V7.BubbleEuler HBL.V7.TwoRadius HBL.V7.EulerTail
open HBL.V7.Multipole HBL.Modulation.AffineTail HBL.V7.Spherical

theorem w_eq_bracket (r : ℝ) :
    w r = (kernelBracket r)⁻¹^3 := by
  unfold w HBL.V7.Phase.phiD kernelBracket HBL.V7.Phase.root
  rw [inv_pow]

def kernelRemainder (N : ℕ) (M m : ℝ) : ℝ :=
  hartreeKernel M m-∑ n ∈ Finset.range (N+1),A n M*B n m

def prefactor (M m : ℝ) : ℝ :=
  (4*hartreeKappa)*(M*w M)*(m*w m)

theorem finite_term_identity (n : ℕ) (M m : ℝ) (hM : M ≠ 0) :
    A n M*B n m =
      (prefactor M m*(4*Real.pi)*(M⁻¹)^2)*
        (coeff n*(m/M)^(2*n)) := by
  unfold A B prefactor
  rw [← w_eq_bracket M,← w_eq_bracket m,
    pow_succ (M⁻¹) (2*n),pow_succ m (2*n),div_pow,div_eq_mul_inv,← inv_pow]
  field_simp [hM]
  ring

theorem actual_kernel_factor (M m : ℝ) (hm : 0 < m) (hlt : m < M) :
    hartreeKernel M m = prefactor M m*angularIntegral axis M m := by
  have hM := hm.trans hlt
  rw [explicit_angular_kernel M m hM hm hlt.ne']
  unfold hartreeKernel prefactor
  rw [bubble_pow_three_eq_bracket M,bubble_pow_three_eq_bracket m,
    ← w_eq_bracket M,← w_eq_bracket m]
  field_simp [hM.ne',hm.ne']
  ring

theorem kernelRemainder_repr (N : ℕ) :
    agree (kernelRemainder N)
      (evalExpr N (.atom (C (4*hartreeKappa)) 1 0 0)) := by
  intro M m hm hlt
  have hM := hm.trans hlt
  have hsum : (∑ n ∈ Finset.range (N+1),A n M*B n m) =
      (prefactor M m*(4*Real.pi)*(M⁻¹)^2)*partialSum N (m/M) := by
    unfold partialSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    exact finite_term_identity n M m hM.ne'
  unfold kernelRemainder
  rw [actual_kernel_factor M m hm hlt,hsum]
  calc
    _ = prefactor M m*angularRemainder N M m := by
      unfold angularRemainder
      ring
    _ = _ := by
      rw [angularRemainder_eq_lift N M m hm hlt]
      simp only [evalExpr,u,eval_C,eval_one,one_mul,prefactor]
      ring

theorem kernel_Euler_remainder_bound (N j l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M m : ℝ, 0 < m → 2*m ≤ M →
      |iterL j (iterR l (kernelRemainder N)) M m| ≤
        C*M⁻¹*w M*m*w m*(m/M)^(2*N+2) := by
  obtain ⟨C,hC,h⟩ := actual_weighted_tail_bound N j l
    (.atom (Polynomial.C (4*hartreeKappa)) 1 0 0)
    (kernelRemainder N) (kernelRemainder_repr N)
  refine ⟨C,hC,?_⟩
  intro M m hm hsep
  have hlt : m < M := by linarith
  have hM := hm.trans hlt
  have hz : m/M ≤ 1/2 := (div_le_iff₀ hM).2 (by linarith)
  have hh := h M m hm hlt hz
  calc
    _ ≤ C*envelope N M m := hh
    _ = _ := by
      unfold envelope
      field_simp [hM.ne']
      ring

#print axioms finite_term_identity
#print axioms actual_kernel_factor
#print axioms kernelRemainder_repr
#print axioms kernel_Euler_remainder_bound
end HBL.V7.KernelEuler
