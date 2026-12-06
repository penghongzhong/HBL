import HBL.V7.GroundStateTransform
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic

/-!
Recover the actual operator pairing from the already constructed
three-dimensional quadratic form. Use Mathlib's Euclidean Laplacian,
and compact-test integration by parts, rather than defining the
operator pairing to be the desired right hand side.
-/
noncomputable section
open Set MeasureTheory
namespace HBL.V7.GroundState
open HBL.V7.Spherical
open InnerProductSpace

def Lminus (g : E3 → ℝ) (x : E3) : ℝ :=
  -Laplacian.laplacian g x - V x*g x

theorem first_direction_contDiff {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) (i : Fin 3) :
    ContDiff ℝ 1 (d g i) :=
  (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem second_direction (g : E3 → ℝ) (hg : ContDiff ℝ 2 g) (i : Fin 3) (x : E3) :
    d (d g i) i x = iteratedFDeriv ℝ 2 g x ![basis i,basis i] := by
  have h := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  let e : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basis i)
  have he := e.hasFDerivAt.comp x h.hasFDerivAt
  change HasFDerivAt (d g i) (e.comp (fderiv ℝ (fderiv ℝ g) x)) x at he
  unfold d
  change fderiv ℝ (d g i) x (basis i) = _
  rw [he.fderiv,iteratedFDeriv_two_apply]
  simp [e]

theorem laplacian_coordinates (g : E3 → ℝ) (hg : ContDiff ℝ 2 g) (x : E3) :
    Laplacian.laplacian g x = ∑ i : Fin 3,d (d g i) i x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply,second_direction g hg]
  rfl

theorem potential_continuous : Continuous V := by
  unfold V
  exact continuous_const.div (Q_continuous.pow 2) (fun x => pow_ne_zero 2 (Q_pos x).ne')

theorem direction_pair_integrable (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (i : Fin 3) :
    Integrable (fun x => g x*d (d g i) i x) :=
  compact_mul_integrable hg.continuous
    (d_continuous (first_direction_contDiff hg i) i) hc

theorem first_square_integrable (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (i : Fin 3) :
    Integrable (fun x => (d g i x)^2) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  simpa only [pow_two] using compact_mul_integrable
    (d_continuous hg1 i) (d_continuous hg1 i) (d_compact hc i)

theorem direction_pair (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (i : Fin 3) :
    (∫ x, g x*d (d g i) i x) = -(∫ x, (d g i x)^2) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have h1 : Integrable (fun x => d g i x*d g i x) := by
    simpa only [pow_two] using first_square_integrable g hg hc i
  have h2 := direction_pair_integrable g hg hc i
  have h3 := compact_mul_integrable hg.continuous (d_continuous hg1 i) hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := basis i) h1 h2 h3
    (fun x _ => hg1.differentiable (by norm_num) x)
    (fun x _ => (first_direction_contDiff hg i).differentiable (by norm_num) x)
  simpa only [d,pow_two] using h

theorem potential_pair_integrable (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    Integrable (fun x => V x*g x^2) := by
  have h := compact_mul_integrable (hg.continuous.mul hg.continuous)
    potential_continuous hc.mul_right
  apply h.congr
  exact Filter.Eventually.of_forall (fun x => by simp only [Pi.mul_apply,pow_two]; ring)

theorem laplacian_pair (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    (∫ x, Lminus g x*g x) = ∫ x, density g x := by
  have h1 (i : Fin 3) : Integrable (fun x => -(g x*d (d g i) i x)) :=
    (direction_pair_integrable g hg hc i).neg
  have h2 (i : Fin 3) := first_square_integrable g hg hc i
  have hV := potential_pair_integrable g hg hc
  have hS1 : Integrable (fun x => ∑ i : Fin 3,-(g x*d (d g i) i x)) :=
    integrable_finsetSum Finset.univ (fun i _ => h1 i)
  have hS2 : Integrable (fun x => ∑ i : Fin 3,(d g i x)^2) :=
    integrable_finsetSum Finset.univ (fun i _ => h2 i)
  have he : (fun x => Lminus g x*g x) =
      fun x => (∑ i : Fin 3,-(g x*d (d g i) i x))-V x*g x^2 := by
    funext x
    unfold Lminus
    rw [laplacian_coordinates g hg,sub_mul,← Finset.sum_neg_distrib,Finset.sum_mul]
    have hsum : (∑ i : Fin 3, (-d (d g i) i x)*g x) =
        ∑ i : Fin 3, -(g x*d (d g i) i x) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    ring
  rw [he,integral_sub hS1 hV]
  unfold density kinetic
  rw [integral_sub hS2 hV,integral_finsetSum Finset.univ (fun i _ => h1 i),
    integral_finsetSum Finset.univ (fun i _ => h2 i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_neg,direction_pair g hg hc,neg_neg]

theorem Lminus_ground_state (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    (∫ x, Lminus g x*g x) =
      ∫ x, W x^2*‖grad (fun y => g y/W y) x‖^2 := by
  rw [laplacian_pair g hg hc]
  exact ground_state_transform g (hg.of_le (by norm_num)) hc

theorem Lminus_nonnegative (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) : 0 ≤ ∫ x, Lminus g x*g x := by
  rw [laplacian_pair g hg hc]
  exact ground_state_nonnegative g (hg.of_le (by norm_num)) hc

#print axioms second_direction
#print axioms laplacian_coordinates
#print axioms direction_pair
#print axioms laplacian_pair
#print axioms Lminus_ground_state
#print axioms Lminus_nonnegative
end HBL.V7.GroundState
