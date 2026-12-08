import HBL.TypeIIDynamicSelection.QuadraticKineticRadius
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory
open scoped Topology Interval InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticKineticRadius

/-- The radial derivative of the rescaled physical bubble. -/
def bubbleSlope (ℓ r : ℝ) : ℂ :=
  ((-(r / ℓ) / (Real.sqrt ℓ * ℓ * (Real.sqrt (1+(r/ℓ)^2))^3) : ℝ) : ℂ)

def weightedSlope (v : ℝ → ℂ) (r : ℝ) : ℂ := (2*Real.sqrt Real.pi*r : ℝ) • v r

private theorem square_weight (v : ℝ → ℂ) (r : ℝ) :
    ‖weightedSlope v r‖^2 = kineticDensity v r := by
  rw [weightedSlope, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold kineticDensity
  rw [show (2*Real.sqrt Real.pi*r)^2 = 4*(Real.sqrt Real.pi)^2*r^2 by ring,
    Real.sq_sqrt Real.pi_pos.le]

private theorem density_scale {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) :
    kineticDensity (bubbleSlope ℓ) r = ℓ⁻¹ * groundDensity (r/ℓ) := by
  unfold kineticDensity bubbleSlope groundDensity
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, neg_sq, mul_pow, mul_pow,
    Real.sq_sqrt hℓ.le]
  have hcube : (Real.sqrt (1+(r/ℓ)^2)^3)^2 = (1+(r/ℓ)^2)^3 := by
    rw [←pow_mul, Nat.mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity)]
  rw [hcube]
  field_simp

theorem bubbleEnergy_exact {ℓ : ℝ} (hℓ : 0 < ℓ) (q : ℝ) :
    kineticEnergy (bubbleSlope ℓ) (q*ℓ) = groundEnergy q := by
  unfold kineticEnergy groundEnergy
  simp_rw [density_scale hℓ]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hℓ.ne']
  simp [hℓ.ne']

private theorem norm_square_prefix {R : ℝ} (hR : 0 ≤ R) (v : ℝ → ℂ)
    (hv : MemLp (weightedSlope v) 2 (volume.restrict (Ioc (0:ℝ) R))) :
    ‖hv.toLp _‖^2 = kineticEnergy v R := by
  rw [←real_inner_self_eq_norm_sq, L2.inner_def]
  unfold kineticEnergy
  rw [intervalIntegral.integral_of_le hR]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, square_weight]

/-- An L² bound for the actual radial gradient error on one physical ball
controls all smaller kinetic-energy observations. -/
theorem prefix_error_of_gradient_tube (v : ℝ → ℂ) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 ≤ δ)
    (hv : MemLp (weightedSlope v) 2 (volume.restrict (Ioc (0:ℝ) (2*ℓ))))
    (hb : MemLp (weightedSlope (bubbleSlope ℓ)) 2 (volume.restrict (Ioc (0:ℝ) (2*ℓ))))
    (herr : eLpNorm (weightedSlope v - weightedSlope (bubbleSlope ℓ)) 2
          (volume.restrict (Ioc (0:ℝ) (2*ℓ))) ≤ ENNReal.ofReal δ)
    {q : ℝ} (hq : q ∈ Icc (1/2 : ℝ) 2) :
    |kineticEnergy v (q*ℓ) - groundEnergy q| ≤
      δ*(2*Real.sqrt (groundEnergy 2) + δ) := by
  let μ := volume.restrict (Ioc (0:ℝ) (q*ℓ))
  let ν := volume.restrict (Ioc (0:ℝ) (2*ℓ))
  have hqr : 0 ≤ q*ℓ := mul_nonneg (by linarith [hq.1]) hℓ.le
  have hμν : μ ≤ ν := Measure.restrict_mono (Ioc_subset_Ioc_right (mul_le_mul_of_nonneg_right hq.2 hℓ.le)) le_rfl
  have hf := hv.mono_measure hμν
  have hg := hb.mono_measure hμν
  let f := hf.toLp _
  let g := hg.toLp _
  have hdist : ‖f-g‖ ≤ δ := by
    have hh := (eLpNorm_mono_measure (weightedSlope v - weightedSlope (bubbleSlope ℓ)) hμν).trans herr
    have hz := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal hδ] at hz
    rw [show f-g = (hf.sub hg).toLp _ by rfl, Lp.norm_toLp]
    exact hz
  have hprefix : ‖g‖ ≤ ‖hb.toLp _‖ := by
    dsimp only [g]
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hb.eLpNorm_ne_top (eLpNorm_mono_measure _ hμν)
  have htotal : ‖hb.toLp _‖^2 = groundEnergy 2 :=
    (norm_square_prefix (by positivity) _ hb).trans (bubbleEnergy_exact hℓ 2)
  have hgb : ‖g‖ ≤ Real.sqrt (groundEnergy 2) := by
    rw [← htotal, Real.sqrt_sq (norm_nonneg _)]
    exact hprefix
  have hdiff := abs_norm_sub_norm_le f g
  have hab : |‖f‖ - ‖g‖| ≤ δ := hdiff.trans hdist
  have hsum : ‖f‖+‖g‖ ≤ 2*Real.sqrt (groundEnergy 2)+δ := by linarith [(abs_le.mp hab).2]
  have hfE : ‖f‖^2 = kineticEnergy v (q*ℓ) := norm_square_prefix hqr v hf
  have hgE : ‖g‖^2 = groundEnergy q :=
    (norm_square_prefix hqr _ hg).trans (bubbleEnergy_exact hℓ q)
  rw [← hfE, ← hgE, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [mul_comm (‖f‖+‖g‖)]
  exact mul_le_mul hab hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ

/-- The scale is read from the physical field assuming only a local weighted
gradient error near the bubble. Radiation outside twice the scale is unrestricted. -/
theorem radius_from_local_gradient (v : ℝ → ℂ) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (kineticDensity v) volume a b)
    (hv : MemLp (weightedSlope v) 2 (volume.restrict (Ioc (0:ℝ) (2*ℓ))))
    (hb : MemLp (weightedSlope (bubbleSlope ℓ)) 2 (volume.restrict (Ioc (0:ℝ) (2*ℓ))))
    (herr : eLpNorm (weightedSlope v - weightedSlope (bubbleSlope ℓ)) 2
          (volume.restrict (Ioc (0:ℝ) (2*ℓ))) ≤ ENNReal.ofReal δ)
    (hsmall : 4*(δ*(2*Real.sqrt (groundEnergy 2)+δ)) ≤ slopeFloor) :
    |firstRadius (kineticEnergy v) / ℓ - 1| ≤
      2*(δ*(2*Real.sqrt (groundEnergy 2)+δ))/slopeFloor := by
  exact kineticRadius_relative_error v hi hℓ (mul_pos hδ (by positivity)) hsmall
    (fun _ hq => prefix_error_of_gradient_tube v hℓ hδ.le hv hb herr hq)

#print axioms radius_from_local_gradient
#print axioms bubbleEnergy_exact
#print axioms prefix_error_of_gradient_tube
end HBL.TypeIIDynamicSelection.QuadraticKineticRadius
