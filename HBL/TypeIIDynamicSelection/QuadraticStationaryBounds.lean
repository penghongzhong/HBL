import HBL.TypeIIDynamicSelection.QuadraticStationaryClosure
import HBL.TypeIIDynamicSelection.QuadraticRadialDerivative

/-! Origin and far-field derivative control on the very same second
correction that solves the two nonlinear coefficient equations. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticStationaryBounds
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticSecondSource
open HBL.TypeIIDynamicSelection.QuadraticSecondEquation
open HBL.TypeIIDynamicSelection.QuadraticStationaryClosure
open HBL.TypeIIDynamicSelection.QuadraticStaticCore (StationaryCore)
open HBL.TypeIIDynamicSelection.QuadraticRadialDerivative

private theorem size {T : ℝ → ℝ} {C : ℝ} (ct : ContinuousOn T (Ici 0))
    (hC : 0 ≤ C) (far : ∀ r, 1 ≤ r → |T r| ≤ sourceBound*Real.log (1+r^2)/2+C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r, 0 < r → bubble r*|T r| ≤ A := by
  obtain ⟨b,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one (α:=ℝ)))
    (ct.mono Icc_subset_Ici_self).abs
  refine ⟨|T b|+sourceBound+C,by linarith [abs_nonneg (T b),sourceBound_nonneg],?_⟩
  intro r hr
  have w0 : 0 ≤ bubble r := by unfold bubble; positivity
  have w1 : bubble r ≤ 1 := (le_abs_self _).trans (bubble_abs_le_one r)
  by_cases h : r ≤ 1
  · have m : |T r| ≤ |T b| := hm ⟨hr.le,h⟩
    have hh := mul_le_mul w1 m (abs_nonneg _) zero_le_one
    linarith [sourceBound_nonneg]
  · have hlog := Real.log_le_rpow_div (show 0 ≤ 1+r^2 by positivity) (show 0 < (1/2:ℝ) by norm_num)
    rw [← Real.sqrt_eq_rpow] at hlog
    have e : bubble r*Real.sqrt (1+r^2)=1 := by unfold bubble; field_simp
    have wlog : bubble r*Real.log (1+r^2) ≤ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hlog w0,e]
    have hval := mul_le_mul_of_nonneg_left (far r (le_of_not_ge h)) w0
    nlinarith only [hval,mul_le_mul_of_nonneg_left wlog sourceBound_nonneg,
      mul_le_mul_of_nonneg_right w1 hC,abs_nonneg (T b)]

/-- Every radius shares a single field and constants. In particular the
radial slope vanishes linearly at the origin, is O(1/r) at infinity,
and the second derivative is O(1/r²) at infinity. -/
theorem exists_stationary_core_with_derivatives :
    ∃ (T : ℝ → ℝ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧ ContinuousOn T (Ici 0) ∧
      StationaryCore bubble monopoleRadialProfile T ∧
      (∀ r, 1 ≤ r → |T r| ≤ sourceBound*Real.log (1+r^2)/2+C) ∧
      (∀ r, 0 < r → |deriv T r| ≤ 2*K*r/(1+r^2) ∧ |deriv (deriv T) r| ≤ 5*K/(1+r^2)) := by
  obtain ⟨T,C,hC,ct,mT,far,ht⟩ := exists_regular_second_correction
  obtain ⟨A,hA,ha⟩ := size ct hC far
  let K := sourceBound+9*A+4*radialHartreeRowBoundConstant*A
  have hD := radialHartreeRowBoundConstant_pos.le
  have hK : 0 ≤ K := by dsimp [K]; nlinarith only [sourceBound_nonneg,hA,mul_nonneg hD hA]
  refine ⟨T,C,K,hC,hK,ct,stationary_core_of_second mT ht,far,?_⟩
  let Tpos := fun r : ℝ => T (max r 0)
  have tp : Continuous Tpos :=
    ct.comp_continuous (continuous_id.max continuous_const) (fun y => le_max_right y 0)
  have pp {r : ℝ} (hr : 0 < r) : |radialHartreePotential (fun y => bubble y^3*T y) r| ≤ radialHartreeRowBoundConstant*A := by
    have h := (radialHartreePotential_bubble_sq_domination (fun y => bubble y^3*Tpos y)
      ((bubble_contDiff_infty.continuous.measurable.pow_const 3).mul tp.measurable) hA (by
        intro y hy
        rw [show bubble y^3*Tpos y = bubble y^2*(bubble y*T y) by dsimp [Tpos]; rw [max_eq_left hy.le]; ring,
          abs_mul,abs_of_nonneg (sq_nonneg (bubble y)),abs_mul,abs_of_nonneg (show 0 ≤ bubble y by unfold bubble; positivity),
          mul_comm A]
        exact mul_le_mul_of_nonneg_left (ha y hy) (sq_nonneg _)) hr).2
    have eq : radialHartreePotential (fun y => bubble y^3*Tpos y) r =
        radialHartreePotential (fun y => bubble y^3*T y) r := by
      unfold radialHartreePotential
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
      dsimp [Tpos]
      rw [max_eq_left hy.le]
    rwa [eq] at h
  apply fun r hr => regular_radial_derivatives hK ct (fun t ht' => ⟨(ht t ht').1,(ht t ht').2.1⟩) ?_ hr
  intro t ht'
  let W := bubble t
  let V := radialHartreePotential (fun y => bubble y^3*T y) t
  have w0 : 0 ≤ W := by dsimp [W,bubble]; positivity
  have w1 : W ≤ 1 := (le_abs_self _).trans (bubble_abs_le_one t)
  have w2 : W^2=(1+t^2)⁻¹ := bubble_sq t
  have hsrc : |QuadraticSecondSource.source t| ≤ sourceBound*W^2 := by
    rw [w2,← div_eq_mul_inv]
    exact source_bound ht'
  have E := (ht t ht').2.2
  have ee : deriv (deriv T) t+2/t*deriv T t =
      -(QuadraticSecondSource.source t+9*W^4*T t+4*W^3*V) := by
    change -(deriv (deriv T) t+2/t*deriv T t)-9*W^4*T t-4*W^3*V=_ at E
    linarith only [E]
  have vt : W^4*|T t| ≤ W^2*A := by
    have J := mul_le_mul w1 (ha t ht') (mul_nonneg w0 (abs_nonneg _)) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_left J (sq_nonneg W)]
  have vp : W^3*|V| ≤ W^2*(radialHartreeRowBoundConstant*A) := by
    have J := mul_le_mul w1 (pp ht') (abs_nonneg V) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_left J (sq_nonneg W)]
  have j1 := abs_add_le (QuadraticSecondSource.source t) (9*W^4*T t)
  have j2 := abs_add_le (QuadraticSecondSource.source t+9*W^4*T t) (4*W^3*V)
  simp only [abs_mul,abs_pow,abs_of_nonneg w0,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at j1 j2
  rw [ee,abs_neg,div_eq_mul_inv,← w2]
  dsimp only [K]
  nlinarith only [j1,j2,vt,vp,hsrc]

#print axioms exists_stationary_core_with_derivatives
end HBL.TypeIIDynamicSelection.QuadraticStationaryBounds
