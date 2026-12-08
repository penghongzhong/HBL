import HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Physical estimates on the full, untruncated Hartree potential and the
quartic source from a radial energy bound and a pointwise field bound. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticPhysicalPotential
open HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticWeakLimit HBL.TypeIIDynamicSelection.RadialWeakNonlinearity

private theorem field_meas (q : RayL2) : Measurable (rayField q) :=
  (continuous_primitive q).measurable.div Complex.continuous_ofReal.measurable

private theorem field_sq_bound {q : RayL2} {M r : ℝ} (hq : ‖q‖ ≤ M) (hr : 0 < r) :
    r * ‖rayField q r‖^2 ≤ M^2 := by
  have hh := (primitive_estimate q r).trans (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))
  have hh2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [mul_pow,Real.sq_sqrt hr.le] at hh2
  rw [rayField,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_pow]
  calc
    r * (‖energyPrimitive q r‖^2/r^2) = ‖energyPrimitive q r‖^2/r := by field_simp
    _ ≤ _ := (div_le_iff₀ hr).2 (by simpa only [mul_comm r] using hh2)

private theorem inverse_square {a : ℝ} (B : ℝ) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => B/r^2) (Ioi a) ∧ (∫ r : ℝ in Ioi a, B/r^2) = B/a := by
  have he : (fun r : ℝ => B/r^2) =ᵐ[volume.restrict (Ioi a)] (fun r : ℝ => B*r^(-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    rw [Real.rpow_neg (ha.trans hr).le,Real.rpow_two,div_eq_mul_inv]
  have hg := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).const_mul B
  refine ⟨hg.congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha]
  norm_num [div_eq_mul_inv,Real.rpow_neg_one]

private theorem integral_dominated {f g : ℝ → ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    (hf : Measurable f) (hg : IntegrableOn g J)
    (h0 : ∀ r ∈ J, 0 ≤ f r) (h : ∀ r ∈ J, f r ≤ g r) :
    IntegrableOn f J ∧ (∫ r in J, f r) ≤ ∫ r in J, g r := by
  have hi : IntegrableOn f J := hg.mono' hf.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem (μ:=volume) hJ] with r hr
    simpa only [Real.norm_of_nonneg (h0 r hr)] using h r hr)
  exact ⟨hi,setIntegral_mono_on hi hg hJ h⟩

private theorem split_integral {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ} {A B : ℝ}
    (h1 : IntegrableOn f (Ioc 0 S) ∧ (∫ y in Ioc (0:ℝ) S, f y) ≤ A)
    (h2 : IntegrableOn f (Ioi S) ∧ (∫ y in Ioi S, f y) ≤ B) :
    IntegrableOn f (Ioi 0) ∧ (∫ y in Ioi (0:ℝ), f y) ≤ A+B := by
  have hd : Disjoint (Ioc 0 S) (Ioi S) := disjoint_left.mpr fun _ h g => (not_lt_of_ge h.2) g
  rw [← Ioc_union_Ioi_eq_Ioi hS.le,setIntegral_union hd measurableSet_Ioi h1.1 h2.1]
  exact ⟨h1.1.union h2.1,add_le_add h1.2 h2.2⟩

private theorem fourth_decay {q : RayL2} {M r : ℝ} (hq : ‖q‖ ≤ M) (hr : 0 < r) :
    ‖rayField q r‖^4 ≤ M^4/r^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  have h := pow_le_pow_left₀ (mul_nonneg hr.le (sq_nonneg _)) (field_sq_bound hq hr) 2
  nlinarith only [h]

theorem quartic_source_integrable {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    IntegrableOn (fun y => ‖rayField q y‖^4) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), ‖rayField q y‖^4) ≤ 2*M^2*U^2 := by
  let S := (M/U)^2
  have hS : 0 < S := sq_pos_of_pos (div_pos hM hU)
  have hmeas := (field_meas q).norm.pow_const 4
  have h1 := integral_dominated (g := fun _ : ℝ => U^4) (J := Ioc 0 S) measurableSet_Ioc hmeas
    (integrableOn_const (by simp)) (fun _ _ => by positivity)
    (fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hu y hy.1) 4)
  have hinv := inverse_square (M^4) hS
  have h2 := integral_dominated measurableSet_Ioi hmeas hinv.1 (fun _ _ => by positivity)
    (fun y hy => fourth_decay hq (hS.trans hy))
  obtain ⟨hi,h⟩ := split_integral hS h1 h2
  refine ⟨hi,h.trans_eq ?_⟩
  rw [hinv.2]
  simp only [setIntegral_const,Real.volume_real_Ioc,sub_zero, max_eq_left hS.le,smul_eq_mul]
  dsimp [S]
  field_simp
  ring

/-- Full physical L² norm of the quartic density in polar coordinates. -/
theorem quartic_density_L2_polar {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    IntegrableOn (fun y => y^2*‖rayField q y‖^8) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), y^2*‖rayField q y‖^8) ≤ (4/3)*M^6*U^2 := by
  let S := (M/U)^2
  have hS : 0 < S := sq_pos_of_pos (div_pos hM hU)
  have hmeas : Measurable (fun y : ℝ => y^2*‖rayField q y‖^8) :=
    (measurable_id.pow_const 2).mul ((field_meas q).norm.pow_const 8)
  have h1 := integral_dominated (g := fun y : ℝ => y^2 * U^8) (J := Ioc 0 S) measurableSet_Ioc hmeas
    ((continuous_id.pow 2).mul continuous_const |>.integrableOn_Icc |>.mono_set Ioc_subset_Icc_self)
    (fun _ _ => by positivity)
    (fun y hy => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu y hy.1) 8) (sq_nonneg _))
  have hinv := inverse_square (M^8) hS
  have h2 := integral_dominated measurableSet_Ioi hmeas hinv.1 (fun _ _ => by positivity)
    (fun y hy => by
      have hp := hS.trans hy
      apply (le_div_iff₀ (sq_pos_of_pos hp)).2
      have h := pow_le_pow_left₀ (mul_nonneg hp.le (sq_nonneg _)) (field_sq_bound hq hp) 4
      nlinarith only [h])
  obtain ⟨hi,h⟩ := split_integral hS h1 h2
  refine ⟨hi,h.trans_eq ?_⟩
  rw [hinv.2,integral_mul_const,← intervalIntegral.integral_of_le hS.le,integral_pow]
  norm_num
  dsimp [S]
  field_simp
  ring

/-- Uniform-in-radius L∞ control of the actual logarithmic Hartree potential. -/
theorem full_potential_sup_bound {q : RayL2} {M U r : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ y : ℝ, 0 < y → ‖rayField q y‖ ≤ U) (hr : 0 < r) :
    |radialHartreePotential (fun y => ‖rayField q y‖^4) r| ≤
      |2*Real.pi*hartreeKappa| * (2*rowMass+8)*M^2*U^2 := by
  let d := fun y : ℝ => y*hartreeRadialLog r y*‖rayField q y‖^4
  have hmeas : Measurable d := by
    have h := field_meas q
    unfold d hartreeRadialLog
    fun_prop
  have h0 (y : ℝ) (hy : 0 < y) : 0 ≤ d y := by
    exact mul_nonneg (mul_nonneg hy.le (hartreeRadialLog_nonneg _ _ hr hy)) (by positivity)
  have h4 := quartic_source_integrable hM hU hq hu
  obtain ⟨hrow,hmass⟩ := row_integrable_mass hr
  let A := 2*r*M^2*U^2
  have hg := (hrow.const_mul A).add (h4.1.const_mul (4*r))
  have hh : IntegrableOn d (Ioi 0) ∧ (∫ y in Ioi (0:ℝ), d y) ≤
      ∫ y in Ioi (0:ℝ), A * row r y + (4*r)*‖rayField q y‖^4 := by
    apply integral_dominated measurableSet_Ioi hmeas hg h0
    intro y hy
    have hL := hartreeRadialLog_nonneg _ _ hr hy
    have hy0 : 0 < y := hy
    have hnn : 0 ≤ A*row r y := mul_nonneg (by dsimp [A]; positivity) (div_nonneg hL hy0.le)
    by_cases hnear : y ≤ 2*r
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have hfact : y^2 * ‖rayField q y‖^4 ≤ A := by
        calc
          _ = (y * ‖rayField q y‖^2) * (y * ‖rayField q y‖^2) := by ring
          _ ≤ M^2 * ((2*r)*U^2) := mul_le_mul (field_sq_bound hq hy0)
            (mul_le_mul hnear (pow_le_pow_left₀ (norm_nonneg _) (hu y hy0) _) (sq_nonneg _) (by positivity))
            (by positivity) (sq_nonneg _)
          _ = _ := by dsimp [A]; ring
      calc
        _ = (y^2*‖rayField q y‖^4)*row r y := by unfold d row; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hfact (div_nonneg hL hy0.le)
    · apply le_add_of_nonneg_of_le hnn
      have hfar := (radialLog_far_inv_bound r y hr (le_of_not_ge hnear)).2
      have hyl : y*hartreeRadialLog r y ≤ 4*r := by
        rw [mul_comm y]
        exact (le_div_iff₀ hy0).mp hfar
      exact mul_le_mul_of_nonneg_right hyl (by positivity)
  have hnon := integral_nonneg_of_ae (μ := volume.restrict (Ioi (0:ℝ)))
    ((ae_restrict_mem measurableSet_Ioi).mono (fun y hy => h0 y hy))
  have hfinal : (∫ y in Ioi (0:ℝ), d y) ≤ A*rowMass + (4*r)*(2*M^2*U^2) := by
    apply hh.2.trans
    rw [integral_add (hrow.const_mul A) (h4.1.const_mul (4*r)),integral_const_mul,integral_const_mul,hmass]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h4.2 (by positivity : 0 ≤ 4*r))
  unfold radialHartreePotential
  rw [abs_mul,abs_div,abs_of_pos hr,abs_of_nonneg hnon]
  calc
    _ ≤ (|2*Real.pi*hartreeKappa|/r) * (A*rowMass + (4*r)*(2*M^2*U^2)) :=
      mul_le_mul_of_nonneg_left hfinal (div_nonneg (abs_nonneg _) hr.le)
    _ = _ := by dsimp [A]; field_simp; ring

#print axioms quartic_source_integrable
#print axioms quartic_density_L2_polar
#print axioms full_potential_sup_bound
end HBL.TypeIIDynamicSelection.QuadraticPhysicalPotential
