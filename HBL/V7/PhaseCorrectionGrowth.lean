import HBL.V7.PhaseCorrectionEndpoints
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic

/-! Derivative growth and failure of radial energy integrability for the
actual nonzero first phase correction. No asymptotic differentiations of
uncontrolled remainders are used. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace HBL.V7.Phase

theorem QD_linear_limit :
    Tendsto (fun r : ℝ => QD r / r) atTop (𝓝 (1/2 : ℝ)) := by
  have ha : Tendsto Real.arctan atTop (𝓝 (Real.pi/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hi2 : Tendsto (fun r : ℝ => (r⁻¹)^2) atTop (𝓝 0) := by
    simpa using hi.pow 2
  have hfactor : Tendsto (fun r : ℝ => 1+(r⁻¹)^2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hi2
  have hprod : Tendsto (fun r : ℝ => (1+(r⁻¹)^2)*Real.arctan r*r⁻¹)
      atTop (𝓝 0) := by
    simpa using (hfactor.mul ha).mul hi
  have h : Tendsto (fun r : ℝ =>
      1/2+(r⁻¹)^2-(1+(r⁻¹)^2)*Real.arctan r*r⁻¹)
      atTop (𝓝 (1/2 : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1/2 : ℝ))).add hi2).sub hprod
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold QD
  field_simp [hr.ne']

theorem Bregular_deriv_pos (β r : ℝ) (hr : 0 < r) :
    HasDerivAt (Bregular β)
      (β*((root r)⁻¹*QD r-r/(root r)^3*Qregular r)) r := by
  have hi := (root_deriv r).inv (root_pos r).ne'
  have h := (hi.mul (Q_deriv r hr.ne')).const_mul β
  have hh : HasDerivAt (fun x : ℝ => β*(root x)⁻¹*Q x)
      (β*((root r)⁻¹*QD r-r/(root r)^3*Qregular r)) r := by
    rw [Qregular_eq hr.ne']
    convert h using 1
    · funext x
      simp only [Pi.mul_apply,Pi.inv_apply]
      ring
    · simp only [Pi.inv_apply]
      field_simp [(root_pos r).ne']
      ring
  apply hh.congr_of_eventuallyEq
  have hn : ∀ᶠ x : ℝ in nhds r, x ≠ 0 := isOpen_ne.mem_nhds hr.ne'
  filter_upwards [hn] with x hx
  rw [Bregular,Qregular_eq hx]

theorem Bregular_deriv_limit (β : ℝ) :
    Tendsto (fun r : ℝ => deriv (Bregular β) r) atTop (𝓝 (β/4)) := by
  have h1 : Tendsto (fun r : ℝ => phi r*(QD r/r)) atTop (𝓝 (1/2 : ℝ)) := by
    simpa using phi_atTop_one.mul QD_linear_limit
  have h2 : Tendsto (fun r : ℝ => (phi r)^3*(Qregular r/r^2))
      atTop (𝓝 (1/4 : ℝ)) := by
    simpa using (phi_atTop_one.pow 3).mul Qregular_quadratic_limit
  have h : Tendsto (fun r : ℝ =>
      β*(phi r*(QD r/r)-(phi r)^3*(Qregular r/r^2))) atTop (𝓝 (β/4)) := by
    have hh := (tendsto_const_nhds (x := β)).mul (h1.sub h2)
    convert hh using 1
    ring
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [(Bregular_deriv_pos β r hr).deriv]
  unfold phi
  field_simp [hr.ne',(root_pos r).ne']

/-- On the half-line the gradient square with radial volume weight is
not integrable whenever the phase parameter is nonzero. -/
theorem Bregular_radial_energy_diverges (β : ℝ) (hβ : β ≠ 0) :
    ¬ IntegrableOn (fun r : ℝ => r^2*(deriv (Bregular β) r)^2) (Ioi 0) := by
  intro hi
  have hb : 0 < |β|/8 := by positivity
  have hlim := Bregular_deriv_limit β
  have he : ∀ᶠ r : ℝ in atTop, |deriv (Bregular β) r-β/4| < |β|/8 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 hlim) (|β|/8) hb
  obtain ⟨R,hR⟩ := eventually_atTop.1 he
  let R' := max R 1
  have hR1 : 1 ≤ R' := le_max_right _ _
  have htail : IntegrableOn (fun r : ℝ => r^2*(deriv (Bregular β) r)^2) (Ioi R') :=
    hi.mono_set (fun r hr => lt_of_lt_of_le zero_lt_one (hR1.trans (le_of_lt hr)))
  let c : ℝ := (|β|/8)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hconst : IntegrableOn (fun _ : ℝ => c) (Ioi R') := by
    refine htail.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrR : R ≤ r := (le_max_left R 1).trans (le_of_lt hr)
    have hclose := hR r hrR
    have ht : |β/4| ≤ |deriv (Bregular β) r| +
        |deriv (Bregular β) r-β/4| := by
      calc
        _ = |deriv (Bregular β) r + (β/4-deriv (Bregular β) r)| := by
          congr 1
          ring
        _ ≤ _ := by
          rw [abs_sub_comm (deriv (Bregular β) r) (β/4)]
          exact abs_add_le _ _
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<4)] at ht
    have hsmall : |β|/8 ≤ |deriv (Bregular β) r| := by linarith
    have hsq : c ≤ (deriv (Bregular β) r)^2 := by
      dsimp [c]
      have h := pow_le_pow_left₀ hb.le hsmall 2
      simpa only [sq_abs] using h
    have hr1 : 1 ≤ r := hR1.trans (le_of_lt hr)
    have hr2 : 1 ≤ r^2 := by nlinarith
    rw [Real.norm_eq_abs,abs_of_pos hc]
    exact hsq.trans (by
      calc
        _ = 1 * (deriv (Bregular β) r)^2 := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hr2 (sq_nonneg _))
  have hfalse := (integrableOn_const_iff (C := c)).mp hconst
  rcases hfalse with hz | hfinite
  · have : c = 0 := by simpa using hz
    exact hc.ne' this
  · rw [Real.volume_Ioi] at hfinite
    exact (lt_irrefl _ hfinite)

#print axioms QD_linear_limit
#print axioms Bregular_deriv_pos
#print axioms Bregular_deriv_limit
#print axioms Bregular_radial_energy_diverges
end HBL.V7.Phase
