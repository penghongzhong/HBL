import HBL.V7.MultipoleUniformClosure
import Mathlib.Tactic

/-!
Separated-cutoff multipole remainder for the actual v7 kernel.
The operator-level Hilbert-Schmidt estimate requires the subsequent
integrable tensor majorant and identification of the integral operator.
-/
noncomputable section
namespace HBL.V7.CutoffMultipole
open HBL.V7.KernelEuler HBL.V7.Multipole HBL.V7.BubbleEuler
open HBL.Modulation.AffineTail

def cutoffKernel (outer inner : ℝ → ℝ) (r ρ : ℝ) : ℝ :=
  outer r * hartreeKernel r ρ * inner ρ

def cutoffTerm (outer inner : ℝ → ℝ) (n : ℕ) (r ρ : ℝ) : ℝ :=
  (outer r * A n r) * (B n ρ * inner ρ)

def cutoffRemainder (outer inner : ℝ → ℝ) (N : ℕ) (r ρ : ℝ) : ℝ :=
  outer r * kernelRemainder N r ρ * inner ρ

theorem cutoff_split (outer inner : ℝ → ℝ) (N : ℕ) (r ρ : ℝ) :
    cutoffKernel outer inner r ρ =
      (∑ n ∈ Finset.range (N+1), cutoffTerm outer inner n r ρ) +
        cutoffRemainder outer inner N r ρ := by
  have hsum : (∑ n ∈ Finset.range (N+1), cutoffTerm outer inner n r ρ) =
      outer r * (∑ n ∈ Finset.range (N+1), A n r * B n ρ) * inner ρ := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    unfold cutoffTerm
    ring
  rw [hsum]
  unfold cutoffKernel cutoffRemainder kernelRemainder
  ring

theorem separated_tensor_bound (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ρ : ℝ, 0 ≤ ρ → 0 < r → 2*ρ ≤ r →
      |kernelRemainder N r ρ| ≤
        C * ((r⁻¹)^(2*N+3)*w r) * (ρ^(2*N+3)*w ρ) := by
  obtain ⟨C,hC,h⟩ := kernel_uniform_orders N 0
  refine ⟨C,hC,?_⟩
  intro r ρ hρ hr hsep
  have hb := h 0 0 (by norm_num) r ρ hρ hr hsep
  change |kernelRemainder N r ρ| ≤ C*r⁻¹*w r*ρ*w ρ*(ρ/r)^(2*N+2) at hb
  calc
    _ ≤ C*r⁻¹*w r*ρ*w ρ*(ρ/r)^(2*N+2) := hb
    _ = _ := by
      rw [div_pow,div_eq_mul_inv,← inv_pow]
      have he : 2*N+3 = (2*N+2)+1 := by omega
      rw [he,pow_succ (r⁻¹) (2*N+2),pow_succ ρ (2*N+2)]
      ring

theorem cutoff_tensor_bound (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (outer inner : ℝ → ℝ),
      0 < R →
      (∀ r, r < 2*R → outer r = 0) →
      (∀ ρ, R < ρ → inner ρ = 0) →
      (∀ r, |outer r| ≤ 1) → (∀ ρ, |inner ρ| ≤ 1) →
      ∀ r ρ : ℝ, 0 ≤ r → 0 ≤ ρ →
      |cutoffRemainder outer inner N r ρ| ≤
        C * ((r⁻¹)^(2*N+3)*w r) * (ρ^(2*N+3)*w ρ) := by
  obtain ⟨C,hC,h⟩ := separated_tensor_bound N
  refine ⟨C,hC,?_⟩
  intro R outer inner hR ho hi hob hib r ρ hr hρ
  have hn : 0 ≤ C * ((r⁻¹)^(2*N+3)*w r) * (ρ^(2*N+3)*w ρ) :=
    mul_nonneg (mul_nonneg hC.le (mul_nonneg (pow_nonneg (inv_nonneg.mpr hr) _) (w_nonneg r)))
      (mul_nonneg (pow_nonneg hρ _) (w_nonneg ρ))
  by_cases hro : r < 2*R
  · simpa [cutoffRemainder,ho r hro] using hn
  by_cases hri : R < ρ
  · simpa [cutoffRemainder,hi ρ hri] using hn
  have hsep : 2*ρ ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have ha : |outer r| * |kernelRemainder N r ρ| ≤ |kernelRemainder N r ρ| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hob r)
      (abs_nonneg (kernelRemainder N r ρ))
  have hb : |outer r| * |kernelRemainder N r ρ| * |inner ρ| ≤
      |outer r| * |kernelRemainder N r ρ| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hib ρ)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  unfold cutoffRemainder
  rw [abs_mul,abs_mul]
  exact hb.trans (ha.trans (h r ρ hρ hrpos hsep))

theorem cutoff_zero_outer (inner : ℝ → ℝ) (n : ℕ) (r ρ : ℝ) :
    cutoffTerm (fun _ => 0) inner n r ρ = 0 := by
  simp [cutoffTerm]

theorem cutoff_reverse (outer inner : ℝ → ℝ) (N : ℕ) (r ρ : ℝ) :
    inner r * hartreeKernel r ρ * outer ρ =
      (∑ n ∈ Finset.range (N+1), cutoffTerm outer inner n ρ r) +
        cutoffRemainder outer inner N ρ r := by
  rw [← cutoff_split outer inner N ρ r,cutoffKernel,hartreeKernel_symm r ρ]
  ring

#print axioms cutoff_split
#print axioms separated_tensor_bound
#print axioms cutoff_tensor_bound
#print axioms cutoff_zero_outer
#print axioms cutoff_reverse
end HBL.V7.CutoffMultipole
