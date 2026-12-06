import HBL.V7.GroundStateOperator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
Actual real L² membership and Hilbert inner product for the phase
operator on the compactly supported twice continuously differentiable
test functions of manuscript environment 9.
-/
noncomputable section
open MeasureTheory
namespace HBL.V7.GroundState
open HBL.V7.Spherical

theorem test_memL2 (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    MemLp g 2 (volume : Measure E3) :=
  hg.continuous.memLp_of_hasCompactSupport hc

theorem second_direction_memL2 (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (i : Fin 3) :
    MemLp (d (d g i) i) 2 (volume : Measure E3) :=
  (d_continuous (first_direction_contDiff hg i) i).memLp_of_hasCompactSupport
    (d_compact (d_compact hc i) i)

theorem Lminus_memL2 (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    MemLp (Lminus g) 2 (volume : Measure E3) := by
  have hsum : MemLp (fun x => ∑ i : Fin 3,d (d g i) i x) 2 (volume : Measure E3) :=
    memLp_finsetSum Finset.univ (fun i _ => second_direction_memL2 g hg hc i)
  have hpot : MemLp (V*g) 2 (volume : Measure E3) :=
    (potential_continuous.mul hg.continuous).memLp_of_hasCompactSupport hc.mul_left
  have h := hsum.neg.sub hpot
  have he : (-(fun x => ∑ i : Fin 3,d (d g i) i x) - V*g) = Lminus g := by
    funext x
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.mul_apply,Lminus,
      laplacian_coordinates g hg]
  rwa [he] at h

theorem Lminus_L2_inner (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    inner ℝ ((Lminus_memL2 g hg hc).toLp (Lminus g))
      ((test_memL2 g hg hc).toLp g) =
        ∫ x, W x^2*‖grad (fun y => g y/W y) x‖^2 := by
  rw [MeasureTheory.L2.inner_def,← Lminus_ground_state g hg hc]
  apply integral_congr_ae
  filter_upwards [(Lminus_memL2 g hg hc).coeFn_toLp,
    (test_memL2 g hg hc).coeFn_toLp] with x hx hy
  rw [hx,hy]
  simp [RCLike.inner_apply,mul_comm]

theorem Lminus_L2_nonnegative (g : E3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    0 ≤ inner ℝ ((Lminus_memL2 g hg hc).toLp (Lminus g))
      ((test_memL2 g hg hc).toLp g) := by
  rw [Lminus_L2_inner g hg hc]
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)

#print axioms test_memL2
#print axioms second_direction_memL2
#print axioms Lminus_memL2
#print axioms Lminus_L2_inner
#print axioms Lminus_L2_nonnegative
end HBL.V7.GroundState
