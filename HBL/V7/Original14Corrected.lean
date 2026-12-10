import HBL.V7.Item14Perturbation
import HBL.V7.Item14GroundOrigin

/-! Complete corrected manuscript environment 14, exact threshold forcing.

The physical and renormalized equations use actual time derivatives,
the Cartesian Laplacian and the full three-dimensional Hartree integral.
The interpretation is the classical one on the corresponding time ranges.
The phase coefficient can vanish, but the scaling contribution cannot.
This equivalence does not construct a singular solution. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace HBL.V7.Item14
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

theorem time_slice_regular (q : Flow) (s : ℝ) (x : X) (hq : JointRegular q s x) :
    DifferentiableAt ℝ (fun t => q t x) s := by
  have ht := (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
  exact (hq.hasFDerivAt.comp_hasDerivAt s ht).differentiableAt

theorem perturb_admissible (q : Flow) (s : ℝ) (hq : AdmissibleAt q s) :
    AdmissibleAt (perturb q) s := by
  refine ⟨?_,ground_smooth.add hq.2.1,?_⟩
  · intro y
    have hg : DifferentiableAt ℝ (fun p : ℝ × X => ground p.2) (s,y) :=
      by
        have hp : DifferentiableAt ℝ (Prod.snd : ℝ × X → X) (s,y) := differentiableAt_snd
        have hw : DifferentiableAt ℝ ground (Prod.snd (s,y)) :=
          ground_smooth.differentiable (by norm_num) y
        have hcomp := hw.comp (s,y) hp
        exact hcomp
    exact hg.add (hq.1 y)
  · intro x
    exact (actual_linearization q s x hq.2.1 (hq.2.2 x) (ground_row_integrable_all x)).1

/-- Full nonlinear, Cartesian perturbation identity. No stationary
equation and no claimed linearization are assumed in this statement. -/
theorem actual_perturbation_equation (ν γ : ℝ) (q : Flow) (s : ℝ)
    (hq : AdmissibleAt q s) (x : X) :
    HasDerivAt (fun a : ℝ => hartree (fun y => ground y + (a : ℂ)*q s y) x)
      (linearized (q s) x) 0 ∧
    normalizedResidual ν γ (perturb q) s x = perturbationResidual ν γ q s x := by
  exact ⟨(actual_linearization q s x hq.2.1 (hq.2.2 x)
    (ground_row_integrable_all x)).2, perturbation_identity ν γ q s x hq.2.1
    (time_slice_regular q s x (hq.1 x)) (ground_stationary_all x)⟩

theorem physical_iff_perturbation (T ν γ : ℝ) (q : Flow) (hν : 1 < ν)
    (hq : ∀ t ∈ Ico 0 T, AdmissibleAt q (clock T ν t)) :
    (∀ t ∈ Ico 0 T, ∀ x : X, physicalResidual (lift T ν γ (perturb q)) t x = 0) ↔
      ∀ s ∈ clock T ν '' Ico 0 T, ∀ y : X, perturbationResidual ν γ q s y = 0 := by
  have hp := (time_interval_iff T ν γ (perturb q) hν
    (fun t ht => perturb_admissible _ _ (hq t ht))).2
  rw [hp]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  obtain ⟨t,ht,rfl⟩ := hs
  apply forall_congr'
  intro y
  rw [(actual_perturbation_equation ν γ q _ (hq t ht) y).2]

/-- The same forcing appearing in the perturbation residual, after
radial conjugation. This includes the zero-phase case at all positive times. -/
def ThresholdConclusion (ν γ s : ℝ) : Prop :=
  (∀ x : X, x ≠ 0 → (‖x‖ : ℂ) * ((s : ℂ)⁻¹ * threshold ν γ ground x) =
    (s : ℂ)⁻¹ * halfLineForcing ν γ ‖x‖) ∧
  (∀ r : ℝ, 0 < r → hMinusApply resonanceMinus r = 0 ∧ hPlusApply resonancePlus r = 0) ∧
  (∀ r : ℝ, (halfLineForcing ν γ r).re = omega ν γ * resonanceMinus r ∧
    (halfLineForcing ν γ r).im = beta ν * resonancePlus r) ∧
  Tendsto (fun r => ((s : ℂ)⁻¹ * halfLineForcing ν γ r).re) atTop
    (𝓝 (omega ν γ / s)) ∧
  Tendsto (fun r => ((s : ℂ)⁻¹ * halfLineForcing ν γ r).im) atTop
    (𝓝 ((-beta ν / 2) / s)) ∧
  (omega ν γ = 0 ↔ γ = 0) ∧ 0 < beta ν ∧
  (γ = 0 → ∀ r : ℝ, (halfLineForcing ν γ r).re = 0) ∧
  ¬ MemLp (halfLineForcing ν γ) 2 halfLineMeasure ∧
  ¬ MemLp (fun r => (s : ℂ)⁻¹ * halfLineForcing ν γ r) 2 halfLineMeasure

theorem threshold_conclusion (ν γ s : ℝ) (hν : 1 < ν) (hs : 0 < s) :
    ThresholdConclusion ν γ s := by
  obtain ⟨hc,hm,hri,_,_,hw,hb,hz,hn,ht⟩ := ground_threshold_forcing ν γ s hν hs
  obtain ⟨hr,hi⟩ := ground_timed_forcing_limits ν γ s
  refine ⟨?_,hm,hri,hr,hi,hw,hb,hz,hn,ht⟩
  intro x hx
  rw [← hc x ‖x‖ (norm_pos_iff.mpr hx) rfl]
  unfold threshold
  ring

/-- One complete terminal statement: the exact clock and scale,
equivalence of the two equations on corresponding time domains,
the actual derivative and equation for the perturbation, the stationary
identity including the origin, and both threshold limits and exclusions. -/
theorem original14_corrected (T ν γ : ℝ) (hν : 1 < ν) :
    (∀ t : ℝ, t < T →
      0 < scale T ν t ∧ 0 < clock T ν t ∧
      HasDerivAt (clock T ν) (scale T ν t ^ 2) t ∧
      HasDerivAt (scale T ν) ((beta ν / clock T ν t) * scale T ν t ^ 3) t ∧
      HasDerivAt (angle T γ) (-(omega ν γ / clock T ν t) * scale T ν t ^ 2) t) ∧
    (∀ v : Flow, (∀ t ∈ Ico 0 T, AdmissibleAt v (clock T ν t)) →
      (∀ t ∈ Ico 0 T, ∀ x : X, Integrable (densityRow (lift T ν γ v t) x)) ∧
      ((∀ t ∈ Ico 0 T, ∀ x : X, physicalResidual (lift T ν γ v) t x = 0) ↔
        (∀ s ∈ clock T ν '' Ico 0 T, ∀ y : X, normalizedResidual ν γ v s y = 0))) ∧
    (∀ x : X, Integrable (densityRow ground x) ∧ Laplacian.laplacian ground x +
      hartree ground x = 0) ∧
    (∀ (q : Flow) (s : ℝ), AdmissibleAt q s → ∀ x : X,
      HasDerivAt (fun a : ℝ => hartree (fun y => ground y + (a : ℂ)*q s y) x)
        (linearized (q s) x) 0 ∧
      normalizedResidual ν γ (perturb q) s x = perturbationResidual ν γ q s x) ∧
    (∀ q : Flow, (∀ t ∈ Ico 0 T, AdmissibleAt q (clock T ν t)) →
      ((∀ t ∈ Ico 0 T, ∀ x : X, physicalResidual (lift T ν γ (perturb q)) t x = 0) ↔
        (∀ s ∈ clock T ν '' Ico 0 T, ∀ y : X, perturbationResidual ν γ q s y = 0))) ∧
    (∀ s : ℝ, 0 < s → ThresholdConclusion ν γ s) := by
  exact ⟨fun t ht => clock_jets T ν γ t hν ht,
    fun v hv => time_interval_iff T ν γ v hν hv,
    fun x => ⟨ground_row_integrable_all x,ground_stationary_all x⟩,
    actual_perturbation_equation ν γ,
    fun q hq => physical_iff_perturbation T ν γ q hν hq,
    fun s hs => threshold_conclusion ν γ s hν hs⟩

#print axioms hartree_scale
#print axioms lap_scale
#print axioms clock_jets
#print axioms residual_identity
#print axioms time_interval_iff
#print axioms ground_row_integrable_all
#print axioms ground_stationary_all
#print axioms hartree_direction_differentiableAt
#print axioms actual_perturbation_equation
#print axioms physical_iff_perturbation
#print axioms threshold_conclusion
#print axioms original14_corrected
end HBL.V7.Item14
