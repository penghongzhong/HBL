import HBL.V7.PhaseFirstCorrection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
Continuous origin normalization and the leading linear far-field limit
for the actual first phase correction (v7 environment 15).
The higher-order endpoint expansions and the Sobolev-space conclusion
are not asserted in this file.
-/
noncomputable section
open Filter Topology
namespace HBL.V7.Phase

def atanRatio (r : ℝ) : ℝ :=
  Function.update (fun x : ℝ => Real.arctan x / x) 0 1 r

theorem atanRatio_zero : atanRatio 0 = 1 := by
  simp [atanRatio]

theorem atanRatio_ne_zero {r : ℝ} (hr : r ≠ 0) :
    atanRatio r = Real.arctan r / r := by
  simp [atanRatio, Function.update_of_ne hr]

theorem atanRatio_continuousAt_zero : ContinuousAt atanRatio 0 := by
  have h : HasDerivAt Real.arctan 1 (0 : ℝ) := by
    simpa using Real.hasDerivAt_arctan 0
  change ContinuousAt (Function.update (fun x : ℝ => Real.arctan x / x) 0 1) 0
  simpa only [Real.arctan_zero, sub_zero] using h.continuousAt_div

theorem atanRatio_continuous : Continuous atanRatio := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    exact atanRatio_continuousAt_zero
  · have h : ContinuousAt (fun x : ℝ => Real.arctan x / x) r :=
      Real.continuous_arctan.continuousAt.div continuous_id.continuousAt hr
    apply h.congr
    have hn : {x : ℝ | x ≠ 0} ∈ nhds r := isOpen_ne.mem_nhds hr
    filter_upwards [hn] with x hx
    exact (atanRatio_ne_zero hx).symm

def Qregular (r : ℝ) : ℝ :=
  r^2/4 - r*Real.arctan r + Real.log (1+r^2) + atanRatio r - 1

theorem Qregular_eq {r : ℝ} (hr : r ≠ 0) : Qregular r = Q r := by
  simp only [Qregular, Q, atanRatio_ne_zero hr]

theorem Qregular_zero : Qregular 0 = 0 := by
  norm_num [Qregular, atanRatio_zero]

theorem Qregular_continuous : Continuous Qregular := by
  have hlog : Continuous (fun x : ℝ => Real.log (1+x^2)) := by
    apply (continuous_const.add (continuous_id.pow 2)).log
    intro x
    change (1 + x^2 : ℝ) ≠ 0
    positivity
  exact ((((continuous_id.pow 2).div_const 4).sub
    (continuous_id.mul Real.continuous_arctan)).add hlog).add
      atanRatio_continuous |>.sub continuous_const

def Bregular (β r : ℝ) : ℝ := β * (root r)⁻¹ * Qregular r

theorem Bregular_zero (β : ℝ) : Bregular β 0 = 0 := by
  simp [Bregular, Qregular_zero]

theorem Bregular_continuous (β : ℝ) : Continuous (Bregular β) := by
  have hroot : Continuous root := continuous_iff_continuousAt.mpr
    fun r => (root_deriv r).continuousAt
  have hinv : Continuous (fun r : ℝ => (root r)⁻¹) :=
    hroot.inv₀ fun r => (root_pos r).ne'
  exact (continuous_const.mul hinv).mul Qregular_continuous

theorem radial_conjugation_Bregular (β : ℝ) :
    (fun r => r * Bregular β r) = correction β := by
  funext r
  by_cases hr : r = 0
  · subst r
    simp [correction, phi_zero]
  · rw [Bregular, Qregular_eq hr, correction, phi, div_eq_mul_inv]
    ring

theorem Bregular_conjugated_equation (β r : ℝ) (hr : 0 < r) :
    Hminus (fun x => x * Bregular β x) r = β * scalingSource r := by
  rw [radial_conjugation_Bregular]
  exact first_phase_conjugated_equation β r hr

theorem phi_atTop_one : Tendsto phi atTop (𝓝 (1 : ℝ)) := by
  have h : Tendsto (fun r : ℝ => (Real.sqrt (1+(r⁻¹)^2))⁻¹)
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [inv_one] using sqrt_normal_limit.inv₀ one_ne_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold phi
  rw [root_factor r hr]
  have hs : Real.sqrt (1+(r⁻¹)^2) ≠ 0 := by positivity
  field_simp [hr.ne', hs]

theorem log_over_square_limit :
    Tendsto (fun r : ℝ => Real.log (1+r^2) / r^2) atTop (𝓝 0) := by
  have hf : Tendsto (fun r : ℝ => 1+r^2) atTop atTop :=
    tendsto_atTop_mono (fun r => by change r ≤ 1+r^2; nlinarith [sq_nonneg (r-1/2)]) tendsto_id
  have hlog : Tendsto (fun r : ℝ => Real.log (1+r^2)/(1+r^2)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hi2 : Tendsto (fun r : ℝ => (r⁻¹)^2) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  have hfactor : Tendsto (fun r : ℝ => 1+(r⁻¹)^2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hi2
  have hprod : Tendsto (fun r : ℝ =>
      (Real.log (1+r^2)/(1+r^2))*(1+(r⁻¹)^2)) atTop (𝓝 0) := by
    simpa using hlog.mul hfactor
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hn : (1+r^2 : ℝ) ≠ 0 := by positivity
  field_simp [hr.ne', hn]
  ring

theorem Qregular_quadratic_limit :
    Tendsto (fun r : ℝ => Qregular r / r^2) atTop (𝓝 (1/4 : ℝ)) := by
  have ha : Tendsto Real.arctan atTop (𝓝 (Real.pi/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hi2 : Tendsto (fun r : ℝ => (r⁻¹)^2) atTop (𝓝 0) := by
    simpa using hi.pow 2
  have hi3 : Tendsto (fun r : ℝ => (r⁻¹)^3) atTop (𝓝 0) := by
    simpa using hi.pow 3
  have h1 : Tendsto (fun r : ℝ => Real.arctan r * r⁻¹) atTop (𝓝 0) := by
    simpa using ha.mul hi
  have h3 : Tendsto (fun r : ℝ => Real.arctan r * (r⁻¹)^3) atTop (𝓝 0) := by
    simpa using ha.mul hi3
  have hlim : Tendsto (fun r : ℝ =>
      1/4-Real.arctan r*r⁻¹+Real.log (1+r^2)/r^2+
      Real.arctan r*(r⁻¹)^3-(r⁻¹)^2) atTop (𝓝 (1/4 : ℝ)) := by
    simpa using (((tendsto_const_nhds (x := (1/4 : ℝ))).sub h1).add
      log_over_square_limit |>.add h3).sub hi2
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [Qregular_eq hr.ne']
  unfold Q
  field_simp [hr.ne']

theorem Bregular_linear_limit (β : ℝ) :
    Tendsto (fun r : ℝ => Bregular β r/r) atTop (𝓝 (β/4)) := by
  have hlim : Tendsto (fun r : ℝ => β*phi r*(Qregular r/r^2))
      atTop (𝓝 (β/4)) := by
    have h := ((tendsto_const_nhds (x := β)).mul phi_atTop_one).mul
      Qregular_quadratic_limit
    convert h using 1
    ring
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold Bregular phi
  field_simp [hr.ne', (root_pos r).ne']

#print axioms atanRatio_continuous
#print axioms Qregular_continuous
#print axioms Bregular_zero
#print axioms Bregular_continuous
#print axioms Bregular_conjugated_equation
#print axioms Qregular_quadratic_limit
#print axioms Bregular_linear_limit
end HBL.V7.Phase
