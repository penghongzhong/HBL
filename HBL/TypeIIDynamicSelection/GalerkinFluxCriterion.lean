import HBL.TypeIIDynamicSelection.GalerkinFluxBlowup
import HBL.TypeIIDynamicSelection.GalerkinMassBalance
import HBL.TypeIIDynamicSelection.ImplicitMassRadius

/-! An existence criterion on measured mass radii of the actual Galerkin
orbits. Their mass balance and the differentiability of their ball masses
follow from the projected Hartree equation. -/
noncomputable section
open Filter Set
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GalerkinFluxCriterion
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticGalerkinHierarchy GalerkinDataBlowup
open QuadraticBubbleCoordinate GalerkinRadialDifferences GalerkinFluxBlowup GalerkinMassBalance DynamicMassRadius

abbrev physicalField (m : ℕ → ℕ) (τ : ℕ → ℝ)
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) (n : ℕ) (t r : ℝ) : ℂ :=
  energyPrimitive (fields m τ z n t) r

/-- On true finite-dimensional orbits the physical mass balance and the
joint differentiability of the ball mass follow from the projected system. -/
theorem tracking_of_galerkin_flux {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {t₀ K c C : ℝ}
    (cont : ∀ n, ContinuousOn (ρ n) (Icc t₀ (τ n)))
    (pos : ∀ n t, t∈Ioo t₀ (τ n) → 0<ρ n t)
    (level : ∀ n t, t∈Ioo t₀ (τ n) → massInside (physicalField m τ z n) t (ρ n t) = K*(ρ n t)^2)
    (trans : ∀ n t, t∈Ioo t₀ (τ n) → transverse K (physicalField m τ z n) t (ρ n t) ≠ 0)
    (flux : ∀ n t, t∈Ioo t₀ (τ n) →
      c*Real.sqrt (ρ n t) ≤ effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t (ρ n t) /
        transverse K (physicalField m τ z n) t (ρ n t) ∧
      effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t (ρ n t) /
        transverse K (physicalField m τ z n) t (ρ n t) ≤ C*Real.sqrt (ρ n t))
    : FluxTracking (physicalField m τ z) (fun n => orbitResidual (m n) (τ n) (z n)) ρ τ K t₀ c C := by
  refine ⟨cont,pos,?_,?_,level,trans,flux⟩
  · intro n t h
    have reg := orbit_regularity_balance (m n) (τ n) (z n) t (ρ n t)
    have regularRadius := mass_radius_differentiableAt (F:=physicalField m τ z n)
      reg.1 reg.2.1 ((cont n).continuousAt (Icc_mem_nhds h.1 h.2))
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h) (level n)) (trans n t h)
    exact ⟨reg.1,reg.2.1,regularRadius⟩
  · intro n t _
    exact (orbit_regularity_balance (m n) (τ n) (z n) t (ρ n t)).2.2

/-- The scale may vary with the cutoff and is defined through the physical
ball mass. No exponent or center for the limiting concentration is prescribed. -/
theorem quadratic_of_galerkin_flux {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {t₀ T K c C : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ht : t₀<T)
    (hc : 0<c) (hcC : c≤C) (hzero : Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0))
    (cont : ∀ n, ContinuousOn (ρ n) (Icc t₀ (τ n)))
    (pos : ∀ n t, t∈Ioo t₀ (τ n) → 0<ρ n t)
    (level : ∀ n t, t∈Ioo t₀ (τ n) → massInside (physicalField m τ z n) t (ρ n t) = K*(ρ n t)^2)
    (trans : ∀ n t, t∈Ioo t₀ (τ n) → transverse K (physicalField m τ z n) t (ρ n t) ≠ 0)
    (flux : ∀ n t, t∈Ioo t₀ (τ n) →
      c*Real.sqrt (ρ n t) ≤ effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t (ρ n t) /
        transverse K (physicalField m τ z n) t (ρ n t) ∧
      effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t (ρ n t) /
        transverse K (physicalField m τ z n) t (ρ n t) ≤ C*Real.sqrt (ρ n t))
    (tube : ∀ n t, t∈Ioo t₀ (τ n) → ∀ h : 0<(ρ n t)⁻¹, ‖fields m τ z n t-ground h‖≤1/64)
    (measurements : sampledBound (fields m τ z) t₀ T) : existenceWithQuadraticRate := by
  exact quadratic_of_flux_tracking z hm hτ ht hc hcC hzero
    (tracking_of_galerkin_flux z cont pos level trans flux) tube measurements


theorem amplitude_probe_identity (q : RayL2) {r : ℝ} (hr : 0<r) :
    ‖rayField q r‖ * Real.sqrt r = probe (energyPrimitive q) r := by
  rw [rayField,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,probe]
  apply (eq_div_iff (Real.sqrt_pos.mpr hr).ne').2
  rw [mul_assoc,Real.mul_self_sqrt hr.le,div_mul_cancel₀ _ hr.ne']

/-- The amplitude grows like (T−t)⁻¹ at every threshold radius. At least
one such radius exists at every sufficiently late time. -/
theorem detected_amplitude_rate {Q : ℝ → RayL2} {T M : ℝ}
    (rate : quadraticRate Q T) (energy : ∀ᶠ t in 𝓝[<] T, ‖Q t‖≤M) :
    ∃ A B : ℝ, 0<A ∧ ∀ᶠ t in 𝓝[<] T,
      (∃ r : ℝ, 0<r ∧ 1/2≤probe (energyPrimitive (Q t)) r) ∧
      ∀ r : ℝ, 0<r → 1/2≤probe (energyPrimitive (Q t)) r →
        A ≤ (T-t)*‖rayField (Q t) r‖ ∧ (T-t)*‖rayField (Q t) r‖≤B := by
  obtain ⟨c,C,hc,hcC,h⟩ := rate
  have hC := hc.trans_le hcC
  have sC := Real.sqrt_pos.mpr hC
  have sc := Real.sqrt_pos.mpr hc
  refine ⟨(1/2)/Real.sqrt C,M/Real.sqrt c,by positivity,?_⟩
  filter_upwards [h,energy,self_mem_nhdsWithin] with t det hM ht
  have dt := sub_pos.mpr (show t<T from ht)
  refine ⟨det.1,?_⟩
  intro r hr hdet
  obtain ⟨lb,ub⟩ := det.2 r hr hdet
  have lo := Real.sqrt_le_sqrt lb
  have hi := Real.sqrt_le_sqrt ub
  rw [Real.sqrt_mul hc.le,Real.sqrt_sq dt.le] at lo
  rw [Real.sqrt_mul hC.le,Real.sqrt_sq dt.le] at hi
  have sr := Real.sqrt_pos.mpr hr
  have hpow := amplitude_probe_identity (Q t) hr
  have up : probe (energyPrimitive (Q t)) r≤M := by
    apply (div_le_iff₀ sr).2
    calc ‖energyPrimitive (Q t) r‖ ≤ Real.sqrt r * ‖Q t‖ := primitive_estimate _ _
         _ ≤ Real.sqrt r*M := mul_le_mul_of_nonneg_left hM sr.le
         _ = _ := mul_comm _ _
  constructor
  · apply (div_le_iff₀ sC).2
    calc (1/2:ℝ) ≤ ‖rayField (Q t) r‖ * Real.sqrt r := hpow ▸ hdet
         _ ≤ ‖rayField (Q t) r‖*(Real.sqrt C*(T-t)) := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
         _ = _ := by ring
  · apply (le_div_iff₀ sc).2
    calc (T-t)*‖rayField (Q t) r‖*Real.sqrt c = ‖rayField (Q t) r‖*(Real.sqrt c*(T-t)) := by ring
         _ ≤ ‖rayField (Q t) r‖ * Real.sqrt r := mul_le_mul_of_nonneg_left lo (norm_nonneg _)
         _ ≤ M := hpow ▸ up


/-- Every sufficiently late time admits an actual detected radius. Its
positive-ray physical amplitude, and that at every other detected radius,
obey the same inverse-time law. -/
def amplitudeRate (Q : ℝ → RayL2) (T : ℝ) : Prop :=
  ∃ A B : ℝ, 0<A ∧ ∀ᶠ t in 𝓝[<] T,
    (∃ r : ℝ, 0<r ∧ 1/2≤probe (energyPrimitive (Q t)) r) ∧
    ∀ r : ℝ, 0<r → 1/2≤probe (energyPrimitive (Q t)) r →
      A ≤ (T-t)*‖rayField (Q t) r‖ ∧ (T-t)*‖rayField (Q t) r‖≤B

/-- All properties and both measured rates hold for one and the same Q. -/
def existenceWithRadiusAndAmplitudeRate : Prop :=
  ∃ a T : ℝ, a<T ∧ ∃ Q : ℝ → RayL2,
    (∀ t ∈ Ico a T, GalerkinConsistency.PositiveRay (Q t)) ∧ ContinuousOn Q (Ico a T) ∧
    satisfiesHartree Q a T ∧ localStrichartz Q a T ∧
    (∃ M : ℝ, ∀ t ∈ Ico a T, ‖Q t‖ ≤ M) ∧
    (∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z)) ∧ quadraticRate Q T ∧ amplitudeRate Q T

theorem radius_and_amplitude_of_existence (h : existenceWithQuadraticRate) :
    existenceWithRadiusAndAmplitudeRate := by
  obtain ⟨a,T,ha,Q,pos,cont,law,space,⟨M,energy⟩,sing,rate⟩ := h
  refine ⟨a,T,ha,Q,pos,cont,law,space,⟨M,energy⟩,sing,rate,detected_amplitude_rate rate (M:=M) ?_⟩
  filter_upwards [self_mem_nhdsWithin,(mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha) :
      Ioi a ∈ 𝓝[<] T)] with t htT ht using energy t ⟨(show a<t from ht).le,htT⟩

theorem quadratic_and_amplitude_of_galerkin_flux {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {t₀ T K c C : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ht : t₀<T)
    (hc : 0<c) (hcC : c≤C) (hzero : Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0))
    (cont : ∀ n, ContinuousOn (ρ n) (Icc t₀ (τ n)))
    (pos : ∀ n t, t∈Ioo t₀ (τ n) → 0<ρ n t)
    (level : ∀ n t, t∈Ioo t₀ (τ n) → massInside (physicalField m τ z n) t (ρ n t) = K*(ρ n t)^2)
    (trans : ∀ n t, t∈Ioo t₀ (τ n) → transverse K (physicalField m τ z n) t (ρ n t) ≠ 0)
    (flux : ∀ n t, t∈Ioo t₀ (τ n) →
      c*Real.sqrt (ρ n t) ≤ effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t (ρ n t) /
        transverse K (physicalField m τ z n) t (ρ n t) ∧
      effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t (ρ n t) /
        transverse K (physicalField m τ z n) t (ρ n t) ≤ C*Real.sqrt (ρ n t))
    (tube : ∀ n t, t∈Ioo t₀ (τ n) → ∀ h : 0<(ρ n t)⁻¹, ‖fields m τ z n t-ground h‖≤1/64)
    (measurements : sampledBound (fields m τ z) t₀ T) : existenceWithRadiusAndAmplitudeRate := by
  exact radius_and_amplitude_of_existence (quadratic_of_galerkin_flux z hm hτ ht hc hcC hzero
    cont pos level trans flux tube measurements)

#print axioms quadratic_of_galerkin_flux
#print axioms detected_amplitude_rate
#print axioms quadratic_and_amplitude_of_galerkin_flux
end HBL.TypeIIDynamicSelection.GalerkinFluxCriterion
