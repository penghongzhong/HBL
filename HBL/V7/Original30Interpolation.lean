module
public import HBL.V7.Original30Powers
public import HBL.V7.Original41Spatial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.V7.Item30

theorem interpolate {f : X → ℝ}
    (h₁ : MemLp f (ENNReal.ofReal (3/2)) volume)
    (h₂ : MemLp f (ENNReal.ofReal 6) volume) :
    MemLp f (ENNReal.ofReal 3) volume ∧
    size f 3 ≤ size f (3/2)^((1:ℝ)/3) * size f 6^((2:ℝ)/3) := by
  let g := fun y => ‖f y‖ * ‖f y‖
  have hm : AEStronglyMeasurable g volume :=
    h₁.aestronglyMeasurable.norm.mul h₁.aestronglyMeasurable.norm
  have h0 : ENNReal.ofReal 3 ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have e (y : X) : ‖g y‖^((3:ℝ)) = ‖f y‖^((6:ℝ)) := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,show (6:ℝ) = ↑(6:ℕ) by norm_num,
      Real.rpow_natCast,Real.norm_of_nonneg (show 0 ≤ g y by unfold g; positivity)]
    unfold g
    ring
  have hg : MemLp g (ENNReal.ofReal 3) volume := by
    rw [← integrable_norm_rpow_iff hm h0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (show (0:ℝ) ≤ 3 by norm_num)]
    simp_rw [e]
    have hi := h₂.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (show (0:ℝ) ≤ 6 by norm_num)] at hi
  have he (y : X) : ‖f y‖^((3:ℝ)) = ‖f y‖ * g y := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
    unfold g
    ring
  have h : Real.HolderConjugate (3/2) 3 := by rw [Real.holderConjugate_iff]; norm_num
  have := h.ennrealOfReal
  constructor
  · rw [← integrable_norm_rpow_iff h₁.aestronglyMeasurable h0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (show (0:ℝ) ≤ 3 by norm_num)]
    simp_rw [he]
    exact h₁.norm.integrable_mul hg
  have hhh := integral_mul_norm_le_Lp_mul_Lq h h₁ hg
  have hgg (y : X) : ‖g y‖ = g y := Real.norm_of_nonneg (by unfold g; positivity)
  simp_rw [e,hgg,← he] at hhh
  have hn (p : ℝ) : 0 ≤ ∫ y, ‖f y‖^p :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  refine (Real.rpow_le_rpow (hn 3) hhh (show (0:ℝ) ≤ 1/3 by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (hn (3/2)) _) (Real.rpow_nonneg (hn 6) _)]
  unfold size
  congr 1
  rw [← Real.rpow_mul (hn 6),← Real.rpow_mul (hn 6)]
  norm_num

/-- Actual row in the three-dimensional nonlinearity in items 14 and 41. -/
theorem hartree_row (v : Item41.Field)
    (h₁ : MemLp (fun y => ‖v y‖^4) (ENNReal.ofReal (3/2)) volume)
    (h₂ : MemLp (fun y => ‖v y‖^4) (ENNReal.ofReal 6) volume) (x : X) :
    Integrable (Item41.densityRow v x) ∧
      ‖∫ y, Item41.densityRow v x y‖ ≤
        size near (6/5)*size (fun y => ‖v y‖^4) 6 +
        size far 3*size (fun y => ‖v y‖^4) (3/2) :=
  potential_bound h₁ h₂ x

#print axioms interpolate
#print axioms hartree_row
end HBL.V7.Item30

