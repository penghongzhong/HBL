import HBL.TypeIIDynamicSelection.QuadraticGalerkinMassObstruction
import HBL.TypeIIDynamicSelection.QuadraticWeakSeparation

/-! Conservation of physical mass limits the duration of a uniformly
bounded quadratic bubble. Resolutions and terminal times may vary together. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.GalerkinRadiationDuration
open TerminalMassRigidity QuadraticTypeII QuadraticGalerkinSequence QuadraticGalerkinHierarchy
open QuadraticGalerkinMassObstruction

/-- At each fixed time the radius of the detected bubble is bounded by
the limit of the actual terminal masses. Only eventual detection is used. -/
theorem radius_of_terminal_mass_limit {k : ℕ → ℕ} (τ : ℕ → ℝ)
    (z : (n : ℕ) → Fin (count (k n)) → ℂ) {μ M t r : ℝ}
    (hm : Tendsto (fun n => QuadraticGalerkinODE.mass (z n)) atTop (𝓝 μ))
    (hM : 0<M) (hr : 0<r)
    (h : ∀ᶠ n in atTop, ‖orbit (k n) (τ n) (z n) t‖≤M ∧
      1/2≤probe (energyPrimitive (orbit (k n) (τ n) (z n) t)) r) :
    r^2≤64*M^2*μ := by
  have lb : r^2/(64*M^2)≤μ := le_of_tendsto_of_tendsto tendsto_const_nhds hm
    (h.mono (fun n hn => terminal_mass_lower _ _ _ t hr hM hn.1 hn.2))
  have p := (div_le_iff₀ (by positivity : 0<64*M^2)).mp lb
  linarith

/-- The entire time span where the central probe at length (T-t)^2
remains active has fourth power at most 64 M² times the terminal mass
limit. The open initial endpoint is included by right continuity. -/
theorem quadratic_duration {k : ℕ → ℕ} (τ : ℕ → ℝ)
    (z : (n : ℕ) → Fin (count (k n)) → ℂ) {μ M a T : ℝ}
    (hm : Tendsto (fun n => QuadraticGalerkinODE.mass (z n)) atTop (𝓝 μ))
    (hM : 0<M) (ht : a<T)
    (h : ∀ t∈Ioo a T, ∀ᶠ n in atTop, ‖orbit (k n) (τ n) (z n) t‖≤M ∧
      1/2≤probe (energyPrimitive (orbit (k n) (τ n) (z n) t)) ((T-t)^2)) :
    (T-a)^4≤64*M^2*μ := by
  have cd : Continuous (fun t : ℝ => (T-t)^4) := (continuous_const.sub continuous_id).pow 4
  apply le_of_tendsto_of_tendsto (cd.continuousAt.continuousWithinAt (s:=Ioi a)) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht) :
    Iio T∈𝓝[>] a)] with t hL hR
  have b := radius_of_terminal_mass_limit τ z hm hM (sq_pos_of_pos (sub_pos.mpr hR)) (h t ⟨hL,hR⟩)
  simpa only [←pow_mul] using b

/-- Vanishing terminal mass excludes a uniformly bounded positive-radius
detection at even one interior time. This also excludes every positive
duration for a bubble with no radiation. -/
theorem no_positive_probe_of_zero_mass {k : ℕ → ℕ} (τ : ℕ → ℝ)
    (z : (n : ℕ) → Fin (count (k n)) → ℂ) {M t r : ℝ}
    (hm : Tendsto (fun n => QuadraticGalerkinODE.mass (z n)) atTop (𝓝 0))
    (hM : 0<M) (hr : 0<r) :
    ¬ (∀ᶠ n in atTop, ‖orbit (k n) (τ n) (z n) t‖≤M ∧
      1/2≤probe (energyPrimitive (orbit (k n) (τ n) (z n) t)) r) := by
  intro h
  have b := radius_of_terminal_mass_limit τ z hm hM hr h
  nlinarith [sq_pos_of_pos hr]

/-- At arbitrary moving times, if the conserved terminal masses vanish
then every weak energy limit of the true orbits is zero. The energy bound
itself follows from the weak convergence assumption. -/
theorem zero_weak_limit_of_zero_terminal_mass {k : ℕ → ℕ} (τ t : ℕ → ℝ)
    (z : (n : ℕ) → Fin (count (k n)) → ℂ) {q : RayL2}
    (hm : Tendsto (fun n => QuadraticGalerkinODE.mass (z n)) atTop (𝓝 0))
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w, orbit (k n) (τ n) (z n) (t n)⟫_ℂ) atTop (𝓝 ⟪w,q⟫_ℂ)) :
    q=0 := by
  let Q := fun n => orbit (k n) (τ n) (z n) (t n)
  obtain ⟨M,hM⟩ := QuadraticWeakLimit.energy_bounded_of_weak hw
  have bound (r : ℝ) : energyPrimitive q r=0 := by
    by_cases hr : 0≤r
    · have low := (QuadraticWeakLimit.primitive_at_of_weak hw r).norm.pow 2
      have top := ((hm.sqrt).const_mul 2).mul_const M
      have upper (n : ℕ) : ‖energyPrimitive (Q n) r‖^2 ≤
          2*Real.sqrt (QuadraticGalerkinODE.mass (z n))*M := by
        have h := massField_interpolation (frame (k n)) (coordinate (k n) (τ n) (z n) (t n)) hr
        rw [coordinate_mass] at h
        change ‖energyPrimitive (QuadraticGalerkinFlow.model _ _) r‖^2≤_
        rw [QuadraticGalerkinFlow.primitive_model]
        exact h.trans (mul_le_mul_of_nonneg_left (hM n) (by positivity))
      have eq := le_of_tendsto_of_tendsto low top (Eventually.of_forall upper)
      simp only [Real.sqrt_zero,mul_zero,zero_mul] at eq
      exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (energyPrimitive q r)]) (norm_nonneg _))
    · simp [energyPrimitive,Ioc_eq_empty_of_le (le_of_not_ge hr)]
  have zeroq : ∀ᵐ x : ℝ, x≤0 → (0:RayL2) x=0 :=
    (Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure ℝ))).mono (fun x hx _ => hx)
  apply QuadraticWeakLimit.testedField_separates_positive
    (QuadraticWeakLimit.positive_of_weak (fun n => orbit_positive _ _ _ _) hw) zeroq
  intro φ _ _ _
  have prim0 (r : ℝ) : energyPrimitive (0:RayL2) r=0 := by
    apply integral_eq_zero_of_ae
    exact ae_restrict_of_ae (Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure ℝ)))
  simp only [QuadraticWeakLimit.testedField,bound,prim0]

#print axioms zero_weak_limit_of_zero_terminal_mass
#print axioms quadratic_duration
#print axioms no_positive_probe_of_zero_mass
end HBL.TypeIIDynamicSelection.GalerkinRadiationDuration
