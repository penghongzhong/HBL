import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item19

private abbrev X := EuclideanSpace ℝ (Fin 3)

private theorem norm_hasFDerivAt_radial (x : X) (hx : x ≠ 0) :
    HasFDerivAt (fun y : X => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  ext v
  simp [two_smul, smul_eq_mul]
  field_simp [hn]
  ring

theorem cartesian_radial_hasFDerivAt (f : ℝ → ℝ) (x : X) (hx : x ≠ 0)
    (hd : DifferentiableAt ℝ f ‖x‖) :
    HasFDerivAt (fun y : X => f ‖y‖) ((deriv f ‖x‖/‖x‖) • innerSL ℝ x) x := by
  have h := hd.hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt_radial x hx)
  rw [div_eq_mul_inv, ← smul_smul]
  exact h

/-- The canonical Cartesian Laplacian of a radial lift on three-dimensional
Euclidean space at a nonzero point. The scalar second derivative is required
only at the radius of the point, so the result also applies to almost-everywhere
second derivatives. -/
theorem cartesian_laplacian_radial (f : ℝ → ℝ)
    (hf : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ f r)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0)
    (hdd : DifferentiableAt ℝ (deriv f) ‖x‖) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) => f ‖y‖) x =
      deriv (deriv f) ‖x‖ + 2 / ‖x‖ * deriv f ‖x‖ := by
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let p := fun t : ℝ => deriv f t / t
  let m := (deriv (deriv f) r * r - deriv f r) / r^2
  have hp : HasDerivAt p m r := by
    have h := hdd.hasDerivAt.div (hasDerivAt_id r) hr.ne'
    simp only [id_eq, mul_one] at h
    exact h
  have hpN : HasFDerivAt (fun y : X => p ‖y‖)
      ((m / r) • innerSL ℝ x) x := by
    have h := hp.comp_hasFDerivAt x (norm_hasFDerivAt_radial x hx)
    rw [div_eq_mul_inv, ← smul_smul]
    exact h
  let T := innerSL ℝ (E := X)
  have hT : HasFDerivAt (fun y : X => T y) T x := T.hasFDerivAt
  have he : fderiv ℝ (fun y : X => f ‖y‖) =ᶠ[𝓝 x]
      fun y : X => p ‖y‖ • T y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (cartesian_radial_hasFDerivAt f y hy (hf ‖y‖ (norm_pos_iff.mpr hy))).fderiv
  have hH := (hpN.smul hT).congr_of_eventuallyEq he
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdiag (i : Fin 3) :
      iteratedFDeriv ℝ 2 (fun y : X => f ‖y‖) x ![b i,b i] =
        p r + (m / r) * (inner ℝ x (b i))^2 := by
    rw [iteratedFDeriv_two_apply,hH.fderiv]
    have hbi : inner ℝ (b i) (b i) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i]
      norm_num
    have hTii : (innerSL ℝ (b i)) (b i) = 1 := hbi
    simp [T, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hTii, r]
    ring
  have hs : (∑ i, (inner ℝ x (b i))^2) = r^2 := by
    simpa only [Real.norm_eq_abs, sq_abs, r] using b.sum_sq_norm_inner_left x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  rw [Fin.sum_univ_three]
  dsimp only [p, m, r]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

#print axioms cartesian_radial_hasFDerivAt
#print axioms cartesian_laplacian_radial
end HBL.V7.Item19
