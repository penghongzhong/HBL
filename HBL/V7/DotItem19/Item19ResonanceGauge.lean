import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

noncomputable section
namespace HBL.V7.Item19

variable {X Y S : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Change from any existing Fredholm solution to the actual arbitrary gauge
functional. Its value on the actual resonance is the only divisor. -/
theorem normalized_solution_of_resonant_kernel
    (A : X →ₗ[ℝ] Y) (ζ : X →ₗ[ℝ] ℝ) (ψ u : X) (f : Y)
    (hψ : A ψ = 0) (hζ : ζ ψ ≠ 0) (hu : A u = f)
    (hker : ∀ x, A x = 0 → ∃ a : ℝ, x = a • ψ) :
    ∃! h : X, A h = f ∧ ζ h = 0 := by
  let h : X := u - (ζ u / ζ ψ) • ψ
  have hA : A h = f := by
    simp [h,hu,hψ]
  have hnorm : ζ h = 0 := by
    simp only [h,map_sub,map_smul,smul_eq_mul]
    field_simp [hζ]
    ring
  refine ⟨h,⟨hA,hnorm⟩,?_⟩
  intro y hy
  have hzero : A (y-h) = 0 := by simp [hy.1,hA]
  obtain ⟨a,ha⟩ := hker (y-h) hzero
  have hza : a * ζ ψ = 0 := by
    have H := congrArg ζ ha
    simpa only [map_sub,map_smul,smul_eq_mul,hy.2,hnorm,sub_zero,eq_comm] using H
  have haz : a = 0 := (mul_eq_zero.mp hza).resolve_right hζ
  exact sub_eq_zero.mp (by simpa only [haz,zero_smul] using ha)

#print axioms normalized_solution_of_resonant_kernel
end HBL.V7.Item19
