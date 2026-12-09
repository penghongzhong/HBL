import HBL.TypeIIDynamicSelection.QuadraticGalerkinTerminalOrbit
import HBL.TypeIIDynamicSelection.MassRadiusLimit
import HBL.TypeIIDynamicSelection.MatchedMassFlux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The normalized ball-mass threshold accessible to a single bubble or a
small energy tube around it. This is independent of its scale and phase. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GroundMassThreshold
open HBL.Modulation TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticWeakTube
open QuadraticBubbleCoordinate QuadraticGalerkinTerminalOrbit MassRadiusLimit DynamicMassRadius

theorem bubble_amplitude_bound {l r : ℝ} (hl : 0<l) (hr : 0<r) :
    bubbleMassField l r/√r ≤ √(1/2:ℝ) := by
  let b := bubbleMassField l r/√r
  have h : b^2*(1+(l*r)^2) = l*r := by
    unfold b bubbleMassField bubble
    rw [div_pow,mul_pow,mul_pow,inv_pow,Real.sq_sqrt hl.le,Real.sq_sqrt hr.le,Real.sq_sqrt (by positivity)]
    field_simp
  have bs : b^2≤1/2 := by
    by_contra! bigger
    have factor : (0:ℝ)<1+(l*r)^2 := by positivity
    nlinarith only [h,mul_pos (sub_pos.mpr bigger) factor,sq_nonneg (l*r-1)]
  have root := Real.sqrt_le_sqrt bs
  exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b).symm.le.trans root)

theorem tube_probe_bound {q : RayL2} {l δ r : ℝ} (hl : 0<l) (hr : 0<r)
    (tube : bubbleTube q l δ) : probe (energyPrimitive q) r≤√(1/2:ℝ)+δ := by
  obtain ⟨p,e,hp,he,hrep⟩ := tube
  have a := (div_le_iff₀ (Real.sqrt_pos.mpr hr)).mp (bubble_amplitude_bound hl hr)
  have w : 0≤bubbleMassField l r := by unfold bubbleMassField bubble; positivity
  rw [probe,(div_le_iff₀ (Real.sqrt_pos.mpr hr)),hrep r hr]
  have eq : ‖p*(bubbleMassField l r:ℂ)‖=bubbleMassField l r := by
    rw [norm_mul,hp,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg w]
  calc
    _ ≤ ‖p*(bubbleMassField l r:ℂ)‖+‖energyPrimitive e r‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [eq,add_mul]
      exact add_le_add a ((primitive_estimate e r).trans (by
        rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg r)))

/-- Any uniform pointwise probe cap yields the exact coefficient 1/2 from
integration of the radial density against dr. -/
theorem ballMass_le_of_probe {q : RayL2} {R b : ℝ} (hr : 0<R)
    (probeCap : ∀ x>0, probe (energyPrimitive q) x≤b) :
    ballMass q R ≤ b^2*R^2/2 := by
  have comp : Continuous (fun x : ℝ => b^2*x) := continuous_const.mul continuous_id
  have bd (x : ℝ) (hx : x∈Icc (0:ℝ) R) : ‖energyPrimitive q x‖^2≤b^2*x := by
    rcases eq_or_lt_of_le hx.1 with h|h
    · subst x
      simp [energyPrimitive]
    · have e := (div_le_iff₀ (Real.sqrt_pos.mpr h)).mp (probeCap x h)
      have e₂ := pow_le_pow_left₀ (norm_nonneg _) e 2
      simpa only [mul_pow,Real.sq_sqrt h.le] using e₂
  have qint := intervalIntegral.integral_mono_on (μ:=volume) hr.le
    (((continuous_primitive q).norm.pow 2).intervalIntegrable _ _) (comp.intervalIntegrable _ _) bd
  change (∫ x in (0:ℝ)..R, ‖energyPrimitive q x‖^2) ≤ _
  calc
    _ ≤ ∫ x in (0:ℝ)..R, b^2*x := qint
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_id]; ring

theorem ground_probe_bound {l r : ℝ} (hl : 0<l) (hr : 0<r) :
    probe (energyPrimitive (ground hl)) r≤√(1/2:ℝ) := by
  have z := tube_of_near_ground (q:=ground hl) (η:=0) hl (by simp)
  simpa only [add_zero] using tube_probe_bound hl hr z

theorem ground_mass_bound {l R : ℝ} (hl : 0<l) (hr : 0<R) :
    ballMass (ground hl) R ≤ R^2/4 := by
  have h := ballMass_le_of_probe (q:=ground hl) hr (b:=√(1/2:ℝ))
    (fun _ hx => ground_probe_bound hl hx)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2)] at h
  linarith

/-- The previously calibrated positive level is attained by the pure
ground state at the actual physical width for every inverse scale. -/
theorem ground_mass_at_width {L : ℝ} (hp : 0<L) :
    ballMass (ground (inv_pos.mpr hp)) L=massFraction*L^2 := by
  calc
    _ = massInside (fun _ => matchedField L) 0 L := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hp.le] at hx
      change ‖energyPrimitive (ground (inv_pos.mpr hp)) x‖^2=‖matchedField L x‖^2
      rcases eq_or_lt_of_le hx.1 with eq|px
      · subst x
        simp [energyPrimitive,matchedField,polar_density,radialAmplitude]
      · rw [ground_primitive (inv_pos.mpr hp) px,Complex.norm_real,Real.norm_eq_abs,sq_abs]
        unfold matchedField
        rw [polar_density,amplitude_sq hp]
        unfold bubbleMassField HBL.Modulation.bubble
        rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt (inv_pos.mpr hp).le,Real.sq_sqrt (by positivity)]
        have den : (0:ℝ)<1+(L⁻¹*x)^2 := by positivity
        have den' : (0:ℝ)<L^2+x^2 := by positivity
        field_simp
    _ = _ := (matched_radius_calibration hp).1

/-- Measured mass alone forces a minimum energy distance from every
single bubble, independently of the crossing radius or inverse scale. -/
theorem ground_distance_of_mass {q : RayL2} {l R K : ℝ} (hl : 0<l) (hr : 0<R)
    (level : K*R^2≤ballMass q R) :
    √(2*K)-√(1/2:ℝ)≤‖q-ground hl‖ := by
  let b := √(1/2:ℝ)+‖q-ground hl‖
  have ht := tube_of_near_ground (q:=q) hl (show ‖q-ground hl‖≤‖q-ground hl‖ from le_rfl)
  have upper := ballMass_le_of_probe hr (b:=b) (fun _ hx => tube_probe_bound hl hx ht)
  have sqle : 2*K≤b^2 := by
    by_contra! neg
    nlinarith only [level,upper,mul_pos (sub_pos.mpr neg) (sq_pos_of_pos hr)]
  have hpos : 0≤b := add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have est := Real.sqrt_le_sqrt sqle
  rw [Real.sqrt_sq hpos] at est
  change √(2*K)≤√(1/2:ℝ)+‖q-ground hl‖ at est
  linarith

theorem excludes_unit_mass_in_tube {q : RayL2} {l R : ℝ} (hl : 0<l) (hr : 0<R)
    (tube : bubbleTube q l (1/8)) : ballMass q R<R^2 := by
  have cap := ballMass_le_of_probe hr (b:=√(1/2:ℝ)+1/8)
    (fun _ hx => tube_probe_bound hl hx tube)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2)
  have hcap : (√(1/2:ℝ)+1/8)^2<2 := by nlinarith only [hs,sq_nonneg (√(1/2:ℝ)-1)]
  nlinarith only [cap,mul_pos (sub_pos.mpr hcap) (sq_pos_of_pos hr)]

#print axioms bubble_amplitude_bound
#print axioms tube_probe_bound
#print axioms ballMass_le_of_probe
#print axioms ground_probe_bound
#print axioms ground_mass_bound
#print axioms ground_mass_at_width
#print axioms ground_distance_of_mass
#print axioms excludes_unit_mass_in_tube
end HBL.TypeIIDynamicSelection.GroundMassThreshold
