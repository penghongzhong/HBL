import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace HBL.V7.Threshold14Audit

def beta (ν : ℝ) : ℝ := (1+2*ν)/(4*ν)
def omega (ν γ : ℝ) : ℝ := γ/(2*ν)
def phaseMode (r : ℝ) : ℝ := r / Real.sqrt (1+r^2)
def scaleMode (r : ℝ) : ℝ := r*(1-r^2)/(2*(Real.sqrt (1+r^2))^3)
def source (ν γ s r : ℝ) : ℝ × ℝ :=
  (omega ν γ / s * phaseMode r, beta ν / s * scaleMode r)

theorem source_zero_phase (ν s : ℝ) : ∀ r, (source ν 0 s r).1 = 0 := by
  intro r
  simp [source, omega]

theorem source_zero_phase_cannot_have_nonzero_limit (ν s c : ℝ) (hc : c ≠ 0) :
    ¬ Filter.Tendsto (fun r => (source ν 0 s r).1) Filter.atTop (nhds c) := by
  intro h
  have hzero : Filter.Tendsto (fun r => (source ν 0 s r).1) Filter.atTop (nhds 0) := by
    simpa only [source_zero_phase] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0:ℝ)) Filter.atTop (nhds 0))
  exact hc (tendsto_nhds_unique h hzero)

theorem scaling_limit_coef_nonzero (ν s : ℝ) (hν : 1 < ν) (hs : 0 < s) :
    -(beta ν)/(2*s) ≠ 0 := by
  unfold beta
  have hν' : 0 < ν := by linarith
  have hβ : 0 < (1+2*ν)/(4*ν) := by positivity
  exact div_ne_zero (neg_ne_zero.mpr hβ.ne') (by positivity)

open Filter

private theorem sqrt_scale_identity {r : ℝ} (hr : 0 < r) :
    Real.sqrt (1+r^2) = r * Real.sqrt (1+(r⁻¹)^2) := by
  have h : 1+r^2 = r^2 * (1+(r⁻¹)^2) := by
    field_simp
    ring
  rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

theorem phase_mode_limit : Tendsto phaseMode atTop (nhds 1) := by
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have h0 := (tendsto_const_nhds (x := (1:ℝ))).add (hinv.pow 2)
  have hS := (Real.continuous_sqrt.tendsto (1+(0:ℝ)^2)).comp h0
  have hS' : Tendsto (fun r : ℝ => Real.sqrt (1+(r⁻¹)^2)) atTop (nhds 1) := by
    simpa [Function.comp_def] using hS
  have h := (tendsto_const_nhds (x := (1:ℝ))).div hS' one_ne_zero
  change Tendsto (fun r : ℝ => 1/Real.sqrt (1+(r⁻¹)^2)) atTop _ at h
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  unfold phaseMode
  rw [sqrt_scale_identity hr]
  have hp : 0 < Real.sqrt (1+(r⁻¹)^2) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem scale_mode_limit : Tendsto scaleMode atTop (nhds (-1/2)) := by
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have h0 := (tendsto_const_nhds (x := (1:ℝ))).add (hinv.pow 2)
  have hS := (Real.continuous_sqrt.tendsto (1+(0:ℝ)^2)).comp h0
  have hS' : Tendsto (fun r : ℝ => Real.sqrt (1+(r⁻¹)^2)) atTop (nhds 1) := by
    simpa [Function.comp_def] using hS
  have hD := (tendsto_const_nhds (x := (2:ℝ))).mul (hS'.pow 3)
  have hN := (hinv.pow 2).sub (tendsto_const_nhds (x := (1:ℝ)))
  have h := hN.div hD (by norm_num)
  change Tendsto (fun r : ℝ => ((r⁻¹)^2-1)/(2*Real.sqrt (1+(r⁻¹)^2)^3)) atTop _ at h
  have h' : Tendsto (fun r : ℝ => ((r⁻¹)^2-1)/(2*Real.sqrt (1+(r⁻¹)^2)^3))
      atTop (nhds (-1/2)) := by simpa using h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  unfold scaleMode
  rw [sqrt_scale_identity hr]
  have hp : 0 < Real.sqrt (1+(r⁻¹)^2) := Real.sqrt_pos.2 (by positivity)
  field_simp


theorem source_phase_limit (ν γ s : ℝ) :
    Tendsto (fun r => (source ν γ s r).1) atTop (nhds (omega ν γ / s)) := by
  simpa [source] using (tendsto_const_nhds (x := omega ν γ / s)).mul phase_mode_limit

theorem source_scale_limit (ν γ s : ℝ) :
    Tendsto (fun r => (source ν γ s r).2) atTop (nhds (-(beta ν)/(2*s))) := by
  have H := (tendsto_const_nhds (x := beta ν / s)).mul scale_mode_limit
  have he : beta ν / s * (-1/2) = -(beta ν)/(2*s) := by ring
  rw [← he]
  exact H

#print axioms source_phase_limit
#print axioms source_scale_limit
#print axioms source_zero_phase_cannot_have_nonzero_limit
#print axioms scaling_limit_coef_nonzero
end HBL.V7.Threshold14Audit
