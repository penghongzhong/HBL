import HBL.TypeIIDynamicSelection.MatchedMassFlux
import HBL.TypeIIDynamicSelection.QuadraticTypeIIGoal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Exact mass and current calibration for a compactly supported physical
radial datum in the positive-ray energy coordinate. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.DynamicMassRadius
open HBL.TypeIIDynamicSelection.TerminalMassRigidity

/-- Every smooth compactly supported primitive vanishing at the origin gives
a positive-ray energy datum, including the endpoint r=0. -/
theorem realize_profile (F : ℝ → ℂ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (hz : F 0 = 0) : ∃ q : RayL2, (∀ᵐ r : ℝ, r ≤ 0 → q r = 0) ∧
      ∀ r : ℝ, 0 ≤ r → energyPrimitive q r = F r := by
  let v := (Ioi (0:ℝ)).indicator (deriv F)
  have hmem : MemLp v 2 volume := MemLp.indicator measurableSet_Ioi.nullMeasurableSet
    ((hF.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport hc.deriv)
  let q := hmem.toLp v
  refine ⟨q,?_,?_⟩
  · filter_upwards [hmem.coeFn_toLp] with r he hr
    exact he.trans (by simp [v,show r ∉ Ioi (0:ℝ) from not_lt.mpr hr])
  · intro r hr
    have he : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) r)), q x = deriv F x := by
      filter_upwards [ae_restrict_of_ae hmem.coeFn_toLp,
        ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=r))] with x hx hm
      exact hx.trans (indicator_of_mem (s:=Ioi (0:ℝ)) hm.1 _)
    rw [energyPrimitive,integral_congr_ae he,←intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hF.differentiable (by norm_num) x).hasDerivAt)
        ((hF.continuous_deriv (by norm_num)).intervalIntegrable _ _),hz,sub_zero]

/-- Smooth compact data realize the exact mass level and inward current
at every prescribed positive radius. All measurements use the energy
primitive of the same actual datum. -/
theorem exists_smooth_calibrated_core {ℓ : ℝ} (hp : 0 < ℓ) :
    ∃ (q : RayL2) (F : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      (∀ r : ℝ, 0 ≤ r → energyPrimitive q r=F r) ∧ (∀ᵐ r : ℝ, r ≤ 0 → q r = 0) ∧ HasCompactSupport (energyPrimitive q) ∧
      massInside (fun _ => energyPrimitive q) 0 ℓ = massFraction * ℓ^2 ∧
      transverse massFraction (fun _ => energyPrimitive q) 0 ℓ = (3-Real.pi)*ℓ/2 ∧
      current (fun _ => energyPrimitive q) 0 ℓ /
        transverse massFraction (fun _ => energyPrimitive q) 0 ℓ = √ℓ ∧
      (∀ r ∈ Icc (0:ℝ) ℓ, ‖energyPrimitive q r‖^2 = (radialAmplitude ℓ r)^2) := by
  let χ : ContDiffBump (0:ℝ) := ⟨2*ℓ,3*ℓ,by positivity,by linarith⟩
  let θ (r : ℝ) := (3-Real.pi)*r^2/(2*√ℓ)
  let A (r : ℝ) := χ r * radialAmplitude ℓ r
  let F := polarField A θ
  have hh (r : ℝ) : 0 < ℓ^2+r^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (radialAmplitude ℓ) := by
    unfold radialAmplitude
    exact (contDiff_id.mul contDiff_const).div ((contDiff_const.add (contDiff_id.pow 2)).sqrt
      (fun x => (hh x).ne')) (fun x => (Real.sqrt_pos.mpr (hh x)).ne')
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := χ.contDiff.mul hs
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := ((contDiff_const.mul (contDiff_id.pow 2)).div_const _)
  have smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    (Complex.ofRealCLM.contDiff.comp (hA.mul hθ.cos)).add
      ((Complex.ofRealCLM.contDiff.comp (hA.mul hθ.sin)).mul contDiff_const)
  have hAc : HasCompactSupport A := χ.hasCompactSupport.mul_right
  have hsupp : HasCompactSupport F := by
    apply HasCompactSupport.intro hAc.isCompact
    intro r hr
    have h : A r=0 := by
      by_contra hn
      exact hr (subset_tsupport A (Function.mem_support.mpr hn))
    simp [F,polarField,h]
  have hz : F 0=0 := by simp [F,polarField,A,radialAmplitude]
  obtain ⟨q,hq,eq⟩ := realize_profile F (smooth.of_le (by simp)) hsupp hz
  have qcomp : HasCompactSupport (energyPrimitive q) := by
    apply HasCompactSupport.intro hsupp.isCompact
    intro r hr
    by_cases pr : 0 ≤ r
    · apply (eq r pr).trans
      by_contra hn
      exact hr (subset_tsupport F (Function.mem_support.mpr hn))
    · simp [energyPrimitive,Ioc_eq_empty_of_le (le_of_not_ge pr)]
  have core {r : ℝ} (hr : r ∈ Icc (0:ℝ) ℓ) : A r = radialAmplitude ℓ r := by
    have hin : r∈Metric.closedBall (0:ℝ) χ.rIn := by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
      change r ≤ 2*ℓ
      linarith [hr.2]
    simp [A,χ.one_of_mem_closedBall hin]
  have hmass : massInside (fun _ => energyPrimitive q) 0 ℓ =
      massInside (fun _ => matchedField ℓ) 0 ℓ := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hp.le] at hr
    change ‖energyPrimitive q r‖^2 = ‖matchedField ℓ r‖^2
    rw [eq r hr.1]
    change ‖polarField A θ r‖^2=‖polarField (radialAmplitude ℓ) (matchedAngle ℓ) r‖^2
    rw [polar_density,polar_density,core hr]
  have den : transverse massFraction (fun _ => energyPrimitive q) 0 ℓ = (3-Real.pi)*ℓ/2 := by
    rw [←(matched_radius_calibration hp).2.1]
    change 2*massFraction*ℓ-‖energyPrimitive q ℓ‖^2=2*massFraction*ℓ-‖matchedField ℓ ℓ‖^2
    rw [eq _ hp.le]
    change _-‖polarField A θ ℓ‖^2=_-‖polarField (radialAmplitude ℓ) (matchedAngle ℓ) ℓ‖^2
    rw [polar_density,polar_density,core ⟨hp.le,le_rfl⟩]
  have jet : HasDerivAt θ ((3-Real.pi)*√ℓ) ℓ := by
    apply ((((hasDerivAt_id ℓ).pow 2).const_mul (3-Real.pi)).div_const (2*√ℓ)).congr_deriv
    dsimp
    field_simp
    nlinarith only [Real.sq_sqrt hp.le,congrArg (fun y : ℝ => Real.pi*y) (Real.sq_sqrt hp.le)]
  have localEq : energyPrimitive q =ᶠ[𝓝 ℓ] F := by
    filter_upwards [Ioi_mem_nhds hp] with r hr using eq r (le_of_lt hr)
  have amp : radialAmplitude ℓ ℓ ^ 2 = ℓ/2 := by rw [amplitude_sq hp]; field_simp; ring
  refine ⟨q,F,smooth,hsupp,eq,hq,qcomp,hmass.trans (matched_radius_calibration hp).1,den,?_,?_⟩
  · rw [den]
    change (star (energyPrimitive q ℓ) * deriv (energyPrimitive q) ℓ).im / _ = _
    rw [eq _ hp.le,localEq.deriv_eq]
    change (star (polarField A θ ℓ) * deriv (polarField A θ) ℓ).im / _ = _
    rw [polar_current (hA.differentiable (by norm_num) ℓ) jet,core ⟨hp.le,le_rfl⟩,amp]
    apply (div_eq_iff (show (3-Real.pi)*ℓ/2 ≠ 0 by
      exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr Real.pi_gt_three) hp) (by norm_num)).ne)).2
    ring
  · intro r hr
    rw [eq r hr.1]
    change ‖polarField A θ r‖^2 = _
    rw [polar_density,core hr]

theorem exists_smooth_calibrated_snapshot {ℓ : ℝ} (hp : 0 < ℓ) :
    ∃ (q : RayL2) (F : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      (∀ r : ℝ, 0 ≤ r → energyPrimitive q r=F r) ∧ (∀ᵐ r : ℝ, r ≤ 0 → q r = 0) ∧ HasCompactSupport (energyPrimitive q) ∧
      massInside (fun _ => energyPrimitive q) 0 ℓ = massFraction * ℓ^2 ∧
      transverse massFraction (fun _ => energyPrimitive q) 0 ℓ = (3-Real.pi)*ℓ/2 ∧
      current (fun _ => energyPrimitive q) 0 ℓ /
        transverse massFraction (fun _ => energyPrimitive q) 0 ℓ = √ℓ := by
  obtain ⟨q,F,hF,hc,eq,pos,supp,m,d,j,_⟩ := exists_smooth_calibrated_core hp
  exact ⟨q,F,hF,hc,eq,pos,supp,m,d,j⟩

theorem exists_calibrated_snapshot {ℓ : ℝ} (hp : 0 < ℓ) :
    ∃ q : RayL2, (∀ᵐ r : ℝ, r ≤ 0 → q r = 0) ∧ HasCompactSupport (energyPrimitive q) ∧
      massInside (fun _ => energyPrimitive q) 0 ℓ = massFraction * ℓ^2 ∧
      transverse massFraction (fun _ => energyPrimitive q) 0 ℓ = (3-Real.pi)*ℓ/2 ∧
      current (fun _ => energyPrimitive q) 0 ℓ /
        transverse massFraction (fun _ => energyPrimitive q) 0 ℓ = √ℓ := by
  obtain ⟨q,_,_,_,_,h⟩ := exists_smooth_calibrated_snapshot hp
  exact ⟨q,h⟩

#print axioms exists_calibrated_snapshot
end HBL.TypeIIDynamicSelection.DynamicMassRadius
