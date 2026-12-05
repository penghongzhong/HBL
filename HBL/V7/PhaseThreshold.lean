import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
The phase-channel threshold basis and the variation-of-parameters
formula for the concrete scalar ODE in v7 environment 13.
The second derivative of theta has a minus sign (a typo in the TeX proof).
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Phase

def root (r : ℝ) : ℝ := Real.sqrt (1 + r^2)
def phi (r : ℝ) : ℝ := r / root r
def theta (r : ℝ) : ℝ := (r^2 - 1) / root r
def phiD (r : ℝ) : ℝ := ((root r)^3)⁻¹
def thetaD (r : ℝ) : ℝ := r * (r^2 + 3) / (root r)^3
def pot (r : ℝ) : ℝ := 3 / (1 + r^2)^2
def Hminus (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv f) r - pot r * f r

theorem root_pos (r : ℝ) : 0 < root r := by
  unfold root
  positivity

theorem root_sq (r : ℝ) : (root r)^2 = 1 + r^2 :=
  Real.sq_sqrt (by positivity)

theorem root_four (r : ℝ) : (root r)^4 = (1 + r^2)^2 := by
  calc
    _ = ((root r)^2)^2 := by ring
    _ = _ := by rw [root_sq]

theorem root_deriv (r : ℝ) :
    HasDerivAt root (r / root r) r := by
  have hq : HasDerivAt (fun x : ℝ => 1 + x^2) (2*r) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id r).pow 2)
    convert h using 1
    all_goals first | rfl | (funext x; simp) | (norm_num; ring)
  have h := hq.sqrt (by positivity : (1+r^2 : ℝ) ≠ 0)
  change HasDerivAt root (2*r / (2 * root r)) r at h
  convert h using 1
  field_simp [(root_pos r).ne']

theorem phi_deriv (r : ℝ) : HasDerivAt phi (phiD r) r := by
  have h := (hasDerivAt_id r).div (root_deriv r) (root_pos r).ne'
  change HasDerivAt phi ((1*root r-r*(r/root r))/(root r)^2) r at h
  convert h using 1
  unfold phiD
  field_simp [(root_pos r).ne']
  all_goals nlinarith [root_sq r]

theorem theta_deriv (r : ℝ) : HasDerivAt theta (thetaD r) r := by
  have hnum : HasDerivAt (fun x : ℝ => x^2-1) (2*r) r := by
    have h := ((hasDerivAt_id r).pow 2).sub (hasDerivAt_const r (1 : ℝ))
    convert h using 1
    all_goals first | rfl | (funext x; simp) | (norm_num; ring)
  have h := hnum.div (root_deriv r) (root_pos r).ne'
  change HasDerivAt theta ((2*r*root r-(r^2-1)*(r/root r))/(root r)^2) r at h
  convert h using 1
  unfold thetaD
  field_simp [(root_pos r).ne']
  nlinarith [root_sq r, congrArg (fun x : ℝ => r*x) (root_sq r)]

theorem phiD_deriv (r : ℝ) : HasDerivAt phiD (-pot r * phi r) r := by
  have h := ((root_deriv r).pow 3).inv (pow_ne_zero 3 (root_pos r).ne')
  change HasDerivAt phiD (-(3 * (root r)^2 * (r/root r))/((root r)^3)^2) r at h
  convert h using 1
  unfold pot phi
  rw [← root_four r]
  field_simp [(root_pos r).ne']
  all_goals ring

theorem thetaD_deriv (r : ℝ) : HasDerivAt thetaD (-pot r * theta r) r := by
  have hp : HasDerivAt (fun x : ℝ => x^2+3) (2*r) r := by
    have h := ((hasDerivAt_id r).pow 2).add (hasDerivAt_const r (3 : ℝ))
    convert h using 1
    all_goals first | rfl | (funext x; simp) | (norm_num; ring)
  have h := ((hasDerivAt_id r).mul hp).div ((root_deriv r).pow 3)
    (pow_ne_zero 3 (root_pos r).ne')
  change HasDerivAt thetaD
    (( (1*(r^2+3)+r*(2*r))*(root r)^3 -
       (r*(r^2+3))*(3*(root r)^2*(r/root r)) ) / ((root r)^3)^2) r at h
  convert h using 1
  unfold pot theta
  rw [← root_four r]
  field_simp [(root_pos r).ne']
  nlinarith [root_sq r,
    congrArg (fun x : ℝ => r^2*x) (root_sq r),
    congrArg (fun x : ℝ => (root r)^2*x) (root_sq r),
    congrArg (fun x : ℝ => (root r)^2*r^2*x) (root_sq r)]

theorem phase_basis_zero (r : ℝ) : Hminus phi r = 0 ∧ Hminus theta r = 0 := by
  have hp : deriv phi = phiD := funext fun x => (phi_deriv x).deriv
  have ht : deriv theta = thetaD := funext fun x => (theta_deriv x).deriv
  constructor
  · unfold Hminus
    rw [hp, (phiD_deriv r).deriv]
    ring
  · unfold Hminus
    rw [ht, (thetaD_deriv r).deriv]
    ring

theorem wronskian (r : ℝ) : phi r * thetaD r - phiD r * theta r = 1 := by
  unfold phi theta phiD thetaD
  field_simp [(root_pos r).ne']
  rw [root_four]
  ring

theorem phase_basis_wronskian (r : ℝ) :
    phi r * deriv theta r - deriv phi r * theta r = 1 := by
  rw [(phi_deriv r).deriv, (theta_deriv r).deriv]
  exact wronskian r

theorem phi_zero : phi 0 = 0 := by simp [phi, root]
theorem theta_zero : theta 0 = -1 := by norm_num [theta, root]

theorem phi_continuous : Continuous phi :=
  continuous_iff_continuousAt.mpr fun r => (phi_deriv r).continuousAt

theorem theta_continuous : Continuous theta :=
  continuous_iff_continuousAt.mpr fun r => (theta_deriv r).continuousAt

theorem phiD_continuous : Continuous phiD :=
  continuous_iff_continuousAt.mpr fun r => (phiD_deriv r).continuousAt

theorem thetaD_continuous : Continuous thetaD :=
  continuous_iff_continuousAt.mpr fun r => (thetaD_deriv r).continuousAt

/-- A regular half-line solution is described by its continuous value and
first derivative on the closed half-line, with the ODE on the interior.
No global extension or compactness assumption on the solution is needed. -/
theorem variation_of_parameters (F psi dpsi : ℝ → ℝ)
    (hF : ContinuousOn F (Ici 0))
    (hc : ContinuousOn psi (Ici 0)) (hdc : ContinuousOn dpsi (Ici 0))
    (h0 : psi 0 = 0)
    (h1 : ∀ r > 0, HasDerivAt psi (dpsi r) r)
    (h2 : ∀ r > 0, HasDerivAt dpsi (-pot r * psi r-F r) r)
    (r : ℝ) (hr : 0 ≤ r) :
    psi r = dpsi 0 * phi r +
      phi r * (∫ x in 0..r, theta x * F x) -
      theta r * (∫ x in 0..r, phi x * F x) := by
  let a : ℝ → ℝ := fun x => thetaD x * psi x-theta x*dpsi x
  let b : ℝ → ℝ := fun x => phi x*dpsi x-phiD x*psi x
  have hsub : Icc (0 : ℝ) r ⊆ Ici 0 := fun _ hx => hx.1
  have haC : ContinuousOn a (Icc 0 r) :=
    ((thetaD_continuous.continuousOn.mul hc).sub
      (theta_continuous.continuousOn.mul hdc)).mono hsub
  have hbC : ContinuousOn b (Icc 0 r) :=
    ((phi_continuous.continuousOn.mul hdc).sub
      (phiD_continuous.continuousOn.mul hc)).mono hsub
  have haD (x : ℝ) (hx : x ∈ Ioo 0 r) :
      HasDerivAt a (theta x * F x) x := by
    have h := ((thetaD_deriv x).mul (h1 x hx.1)).sub
      ((theta_deriv x).mul (h2 x hx.1))
    convert h using 1
    ring
  have hbD (x : ℝ) (hx : x ∈ Ioo 0 r) :
      HasDerivAt b (-(phi x * F x)) x := by
    have h := ((phi_deriv x).mul (h2 x hx.1)).sub
      ((phiD_deriv x).mul (h1 x hx.1))
    convert h using 1
    ring
  have hai : IntervalIntegrable (fun x => theta x*F x) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    exact (theta_continuous.continuousOn.mul hF).mono hsub
  have hbi : IntervalIntegrable (fun x => phi x*F x) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    exact (phi_continuous.continuousOn.mul hF).mono hsub
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr haC haD hai
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hbC hbD hbi.neg
  rw [intervalIntegral.integral_neg] at hb
  have ha0 : a 0 = dpsi 0 := by simp [a, h0, theta_zero]
  have hb0 : b 0 = 0 := by simp [b, h0, phi_zero]
  have har : a r = dpsi 0 + (∫ x in 0..r, theta x*F x) := by
    rw [ha0] at ha
    linarith
  have hbr : b r = -(∫ x in 0..r, phi x*F x) := by
    rw [hb0] at hb
    linarith
  have hab : phi r*a r+theta r*b r = psi r := by
    dsimp [a,b]
    linear_combination psi r * wronskian r
  calc
    psi r = phi r*a r+theta r*b r := hab.symm
    _ = _ := by rw [har,hbr]; ring

theorem moment_eq_finite (g : ℝ → ℝ) (R r : ℝ) (hR : 0 ≤ R) (hr : R ≤ r)
    (hg : ∀ x > R, g x = 0) :
    (∫ x in 0..r, g x) = ∫ x in Ioi (0 : ℝ), g x := by
  rw [intervalIntegral.integral_of_le (hR.trans hr)]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · exact fun _ hx => hx.1
  · intro x hx
    apply hg
    have hxr : r < x := by
      by_contra! hle
      exact hx.2 ⟨hx.1, hle⟩
    exact hr.trans_lt hxr

theorem phase_tail_formula (F psi dpsi : ℝ → ℝ)
    (hF : ContinuousOn F (Ici 0))
    (hc : ContinuousOn psi (Ici 0)) (hdc : ContinuousOn dpsi (Ici 0))
    (h0 : psi 0 = 0)
    (h1 : ∀ r > 0, HasDerivAt psi (dpsi r) r)
    (h2 : ∀ r > 0, HasDerivAt dpsi (-pot r * psi r-F r) r)
    (R : ℝ) (hR : 0 ≤ R) (hSupp : ∀ x > R, F x = 0) :
    ∃ C : ℝ, ∀ r ≥ R,
      psi r = C*phi r-(∫ x in Ioi (0 : ℝ), phi x*F x)*theta r := by
  refine ⟨dpsi 0+(∫ x in Ioi (0 : ℝ), theta x*F x), ?_⟩
  intro r hr
  rw [variation_of_parameters F psi dpsi hF hc hdc h0 h1 h2 r (hR.trans hr),
    moment_eq_finite (fun x => theta x*F x) R r hR hr
      (fun x hx => by rw [hSupp x hx, mul_zero]),
    moment_eq_finite (fun x => phi x*F x) R r hR hr
      (fun x hx => by rw [hSupp x hx, mul_zero])]
  ring

/-- Rescaled positive-radius denominator, with the exact normalization. -/
theorem root_factor (r : ℝ) (hr : 0 < r) :
    root r = r * Real.sqrt (1 + (r⁻¹)^2) := by
  have hfac : (1+r^2 : ℝ) = r^2*(1+(r⁻¹)^2) := by
    field_simp [hr.ne']
    ring
  unfold root
  rw [hfac, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

theorem sqrt_normal_limit :
    Tendsto (fun r : ℝ => Real.sqrt (1+(r⁻¹)^2)) atTop (𝓝 (1 : ℝ)) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hi2 : Tendsto (fun r : ℝ => (r⁻¹)^2) atTop (𝓝 (0 : ℝ)) := by
    simpa using hi.pow 2
  have hq : Tendsto (fun r : ℝ => 1+(r⁻¹)^2) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add hi2
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hq
  change Tendsto (fun r : ℝ => Real.sqrt (1+(r⁻¹)^2)) atTop
    (𝓝 (Real.sqrt (1 : ℝ))) at h
  simpa only [Real.sqrt_one] using h

theorem phi_over_r_limit : Tendsto (fun r => phi r/r) atTop (𝓝 (0 : ℝ)) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have h : Tendsto (fun r : ℝ => r⁻¹ / Real.sqrt (1+(r⁻¹)^2))
      atTop (𝓝 (0 : ℝ)) := by
    have hh := hi.div sqrt_normal_limit one_ne_zero
    change Tendsto (fun r : ℝ => r⁻¹ / Real.sqrt (1+(r⁻¹)^2))
      atTop (𝓝 ((0 : ℝ)/1)) at hh
    simpa only [zero_div] using hh
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold phi
  rw [root_factor r hr]
  have hne : Real.sqrt (1+(r⁻¹)^2) ≠ 0 := by positivity
  field_simp [hr.ne', hne]

theorem theta_over_r_limit : Tendsto (fun r => theta r/r) atTop (𝓝 (1 : ℝ)) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hi2 : Tendsto (fun r : ℝ => (r⁻¹)^2) atTop (𝓝 (0 : ℝ)) := by
    simpa using hi.pow 2
  have hn : Tendsto (fun r : ℝ => 1-(r⁻¹)^2) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub hi2
  have h : Tendsto (fun r : ℝ => (1-(r⁻¹)^2)/Real.sqrt (1+(r⁻¹)^2))
      atTop (𝓝 (1 : ℝ)) := by
    have hh := hn.div sqrt_normal_limit one_ne_zero
    change Tendsto (fun r : ℝ => (1-(r⁻¹)^2)/Real.sqrt (1+(r⁻¹)^2))
      atTop (𝓝 ((1 : ℝ)/1)) at hh
    simpa only [div_one] using hh
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold theta
  rw [root_factor r hr]
  have hne : Real.sqrt (1+(r⁻¹)^2) ≠ 0 := by positivity
  field_simp [hr.ne', hne]
  all_goals ring

/-- The physical slope at infinity is exactly minus the threshold moment. -/
theorem tail_slope (F psi : ℝ → ℝ) (C R : ℝ)
    (h : ∀ r ≥ R, psi r = C*phi r -
      (∫ x in Ioi (0 : ℝ), phi x*F x)*theta r) :
    Tendsto (fun r => psi r/r) atTop
      (𝓝 (-(∫ x in Ioi (0 : ℝ), phi x*F x))) := by
  let m : ℝ := ∫ x in Ioi (0 : ℝ), phi x*F x
  have hA : Tendsto (fun r : ℝ => C*(phi r/r)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := C)).mul phi_over_r_limit
  have hB : Tendsto (fun r : ℝ => m*(theta r/r)) atTop (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).mul theta_over_r_limit
  have hlim : Tendsto (fun r : ℝ => C*(phi r/r)-m*(theta r/r))
      atTop (𝓝 (-m)) := by simpa using hA.sub hB
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop R] with r hr
  rw [h r hr]
  dsimp [m]
  ring

theorem no_linear_tail_iff (F psi : ℝ → ℝ) (C R : ℝ)
    (h : ∀ r ≥ R, psi r = C*phi r -
      (∫ x in Ioi (0 : ℝ), phi x*F x)*theta r) :
    Tendsto (fun r => psi r/r) atTop (𝓝 (0 : ℝ)) ↔
      (∫ x in Ioi (0 : ℝ), phi x*F x) = 0 := by
  have hlim := tail_slope F psi C R h
  constructor
  · intro hz
    have he := tendsto_nhds_unique hlim hz
    linarith
  · intro hz
    simpa [hz] using hlim

#print axioms phi_over_r_limit
#print axioms theta_over_r_limit
#print axioms tail_slope
#print axioms no_linear_tail_iff

#print axioms phase_basis_zero
#print axioms phase_basis_wronskian
#print axioms variation_of_parameters
#print axioms phase_tail_formula

end HBL.V7.Phase
