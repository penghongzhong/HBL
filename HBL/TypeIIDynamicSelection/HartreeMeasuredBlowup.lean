import HBL.TypeIIDynamicSelection.GalerkinMassBlowup
import HBL.TypeIIDynamicSelection.QuadraticCriticalDilation

/-! Direct measurements of the physical field on a trajectory obtained from
finite-dimensional mass levels. A normalized mass above 1/8 yields a radius
and an amplitude with two-sided rates. Energy tail control additionally
localizes every detected radius. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.HartreeMeasuredBlowup
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticCriticalDilation
open DynamicMassRadius GalerkinFluxBlowup GalerkinFluxCriterion MassRadiusLimit GalerkinMassBlowup
open GalerkinRadialDifferences QuadraticGalerkinHierarchy GalerkinDataBlowup GalerkinMassBalance
open GalerkinConsistency
set_option maxHeartbeats 1600000

/-- A large normalized mass level forces a directly detected radius in a
fixed fraction of the same ball. No information on the exterior is used. -/
theorem measured_radius_at_threshold {K M α R θ : ℝ} (q : RayL2) (hM : ‖q‖≤M)
    (hθ : 0<θ) (hR : 0<R) (hα : 0<α) (gap : θ^2/2+M^2*α<K)
    (mass : K*R^2 ≤ ∫ x in (0:ℝ)..R, ‖energyPrimitive q x‖^2) :
    ∃ r ∈ Icc (α*R) R, θ≤probe (energyPrimitive q) r := by
  by_contra! hn
  have hM0 : 0≤M := (norm_nonneg _).trans hM
  let B := M^2*(α*R)
  have bd (x : ℝ) (hx : x∈Icc (0:ℝ) R) : ‖energyPrimitive q x‖^2≤θ^2*x+B := by
    by_cases high : α*R≤x
    · have hp := (mul_pos hα hR).trans_le high
      have h := (div_lt_iff₀ (Real.sqrt_pos.mpr hp)).1 (hn x ⟨high,hx.2⟩)
      have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤θ*Real.sqrt x)).2 h.le
      rw [mul_pow,Real.sq_sqrt hp.le] at hs
      exact hs.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg M) (mul_pos hα hR).le))
    · have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg x) hM0)).2
        ((primitive_estimate q x).trans (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _)))
      rw [mul_pow,Real.sq_sqrt hx.1] at hs
      dsimp [B]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge high) (sq_nonneg M),mul_nonneg (sq_nonneg θ) hx.1]
  have hd (x : ℝ) : HasDerivAt (fun s : ℝ => θ^2*s^2/2+B*s) (θ^2*x+B) x := by
    apply (((((hasDerivAt_id x).pow 2).const_mul (θ^2)).div_const 2).add ((hasDerivAt_id x).const_mul B)).congr_deriv
    simp
    ring
  have hi : IntervalIntegrable (fun x : ℝ => θ^2*x+B) volume 0 R :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on (μ:=volume) hR.le
    (((continuous_primitive q).norm.pow 2).intervalIntegrable _ _) hi bd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi] at hm
  dsimp [B] at hm
  nlinarith [mul_pos (sub_pos.mpr gap) (sq_pos_of_pos hR)]

/-- The detectable fraction is uniform on every fixed energy ball. -/
theorem exists_fraction_at_threshold {K M θ : ℝ} (hθ : 0<θ) (hK : θ^2/2<K) :
    ∃ α : ℝ, 0<α ∧ ∀ q : RayL2, ‖q‖≤M → ∀ R : ℝ, 0<R →
      K*R^2 ≤ (∫ x in (0:ℝ)..R, ‖energyPrimitive q x‖^2) →
      ∃ r ∈ Icc (α*R) R, θ≤probe (energyPrimitive q) r := by
  let α := (K-θ^2/2)/(2*(M^2+1))
  have pos : 0<α := div_pos (sub_pos.mpr hK) (by positivity)
  have eq : α*(2*(M^2+1))=K-θ^2/2 := div_mul_cancel₀ _ (by positivity)
  exact ⟨α,pos,fun q hq R hR hm => measured_radius_at_threshold q hq hθ hR pos
    (by nlinarith [mul_nonneg pos.le (sq_nonneg M)]) hm⟩


theorem exists_detectable_fraction {K M : ℝ} (hK : 1/8<K) :
    ∃ α : ℝ, 0<α ∧ ∀ q : RayL2, ‖q‖≤M → ∀ R : ℝ, 0<R →
      K*R^2 ≤ (∫ x in (0:ℝ)..R, ‖energyPrimitive q x‖^2) →
      ∃ r ∈ Icc (α*R) R, 1/2≤probe (energyPrimitive q) r :=
  exists_fraction_at_threshold (by norm_num : (0:ℝ)<1/2) (by norm_num; exact hK)

/-- The energy outside an annulus is measured by distance to coordinates
supported in that annulus. The core may have any shape and complex phase. -/
def annularEnergy (q : RayL2) (a b : ℝ) : Prop :=
  ∃ g : RayL2, ‖q-g‖≤1/8 ∧ ∀ᵐ x : ℝ, x ∉ Icc a b → g x=0

private theorem small_away {q : RayL2} {a b r M : ℝ}
    (hq : ‖q‖≤M) (hr : 0<r) (hb : 0<b) (h : annularEnergy q a b)
    (out : r<a ∨ 16*(M+1)^2*b < r) : probe (energyPrimitive q) r ≤ 3/8 := by
  obtain ⟨g,hg,supp⟩ := h
  have hM := (norm_nonneg q).trans hq
  have h1 : 1≤16*(M+1)^2 := by nlinarith [sq_nonneg M]
  have hgM : ‖g‖≤M+1 := by
    have hi : ‖g‖≤‖q‖+‖q-g‖ := by simpa using norm_sub_le q (q-g)
    linarith
  have upper : ‖energyPrimitive q r‖ ≤ Real.sqrt r*(1/8)+‖energyPrimitive g r‖ := by
    have he := norm_sub_le (energyPrimitive q r-energyPrimitive g r) (-energyPrimitive g r)
    simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at he
    rw [←primitive_sub] at he
    exact he.trans (add_le_add_right ((primitive_estimate (q-g) r).trans
      (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _))) _)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hr)).2
  rcases out with hs|hs
  · have hz : energyPrimitive g r=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_of_ae supp,
        ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=r))] with x hx hh
      exact hx (fun hm => not_le_of_gt (hh.2.trans_lt hs) hm.1)
    rw [hz,norm_zero,add_zero] at upper
    linarith [Real.sqrt_nonneg r]
  · have hbr : b≤r := ((one_mul b).symm.le.trans (mul_le_mul_of_nonneg_right h1 hb.le)).trans hs.le
    have epoch : energyPrimitive g r=energyPrimitive g b := by
      apply setIntegral_eq_of_subset_of_ae_diff_eq_zero measurableSet_Ioc.nullMeasurableSet
        (Ioc_subset_Ioc_right hbr)
      filter_upwards [supp] with x hx hmem
      exact hx (fun hm => hmem.2 ⟨hmem.1.1,hm.2⟩)
    have hsq : (4*(M+1)*Real.sqrt b)^2 ≤ (Real.sqrt r)^2 := by
      rw [mul_pow, Real.sq_sqrt hb.le,Real.sq_sqrt hr.le]
      nlinarith only [hs]
    have hlin := (sq_le_sq₀ (by positivity : 0≤4*(M+1)*Real.sqrt b) (Real.sqrt_nonneg r)).1 hsq
    rw [epoch] at upper
    have gate := (primitive_estimate g b).trans (mul_le_mul_of_nonneg_left hgM (Real.sqrt_nonneg _))
    linarith

/-- Weak limits inherit localization of every half-threshold radius from
inner and outer energy tails. Only finite-snapshot mass and tail data enter. -/
theorem detection_of_annular_energy {A : ℕ → RayL2} {q : RayL2}
    {w : ℕ → ℝ} {l u K M α β : ℝ}
    (hw : ∀ z : RayL2, Tendsto (fun n => ⟪z,A n⟫_ℂ) atTop (𝓝 ⟪z,q⟫_ℂ))
    (hl : 0<l) (bounds : ∀ᶠ n in atTop, w n ∈ Icc l u) (hK : 1/8<K)
    (hα : 0<α) (hβ : 0<β)
    (level : ∀ᶠ n in atTop, ballMass (A n) (w n) = K*(w n)^2)
    (tails : ∀ᶠ n in atTop, ‖A n‖≤M ∧ annularEnergy (A n) (α*w n) (β*w n)) :
    (∃ r : ℝ, 0<r ∧ 1/2≤probe (energyPrimitive q) r) ∧
    ∀ r : ℝ, 0<r → 1/2≤probe (energyPrimitive q) r →
      α*l≤r ∧ r≤(16*(M+1)^2*β)*u := by
  obtain ⟨R,hR,hm⟩ := mass_level_of_weak hw hl bounds level
  obtain ⟨f,hf,hdet⟩ := exists_detectable_fraction (M:=‖q‖) hK
  obtain ⟨s,hs,hsig⟩ := hdet q le_rfl R (hl.trans_le hR.1) hm.ge
  refine ⟨⟨s,(mul_pos hf (hl.trans_le hR.1)).trans_le hs.1,hsig⟩,fun r hr det => ?_⟩
  by_contra! outside
  have out : r<α*l ∨ (16*(M+1)^2*β)*u<r := by
    by_cases h : α*l≤r
    · exact Or.inr (outside h)
    · exact Or.inl (lt_of_not_ge h)
  have bd : probe (energyPrimitive q) r≤3/8 := by
    apply le_of_tendsto_of_tendsto ((primitive_at_of_weak hw r).norm.div_const _) tendsto_const_nhds
    filter_upwards [bounds,tails] with n hn he
    apply small_away he.1 hr (mul_pos hβ (hl.trans_le hn.1)) he.2
    rcases out with low|high
    · exact Or.inl (low.trans_le (mul_le_mul_of_nonneg_left hn.1 hα.le))
    · right
      rw [←mul_assoc]
      exact (mul_le_mul_of_nonneg_left hn.2 (by positivity)).trans_lt high
  linarith

/-- The scale and pointwise amplitude refer to a single radius on the same
solution at each time. The constants are uniform in time. -/
def measuredBlowupAt (θ a T : ℝ) : Prop :=
  ∃ Q : ℝ → RayL2, (∀ t ∈ Ioo a T, PositiveRay (Q t)) ∧
    ContinuousOn Q (Ioo a T) ∧ satisfiesHartree Q a T ∧ localStrichartz Q a T ∧
    (∃ M : ℝ, ∀ t ∈ Ioo a T, ‖Q t‖≤M) ∧
    (∀ z : RayL2, ¬Tendsto Q (𝓝[<] T) (𝓝 z)) ∧
    ∃ l u A B : ℝ, 0<l ∧ 0<u ∧ 0<A ∧
      ∀ t ∈ Ioo a T, ∃ r ∈ Icc (l*(T-t)^2) (u*(T-t)^2),
        θ≤probe (energyPrimitive (Q t)) r ∧
        A≤(T-t)*‖rayField (Q t) r‖ ∧ (T-t)*‖rayField (Q t) r‖≤B

theorem measured_of_mass_solution_at {a T K L U θ : ℝ} (hθ : 0<θ) (hK : θ^2/2<K) (hL : 0<L) (hU : 0<U)
    (h : massConcentrationSolution a T K L U) : measuredBlowupAt θ a T := by
  obtain ⟨Q,R,pos,cont,law,sp,⟨M,bound⟩,sing,tracking⟩ := h
  obtain ⟨α,hα,det⟩ := exists_fraction_at_threshold (M:=M) hθ hK
  have hAL := mul_pos hα hL
  refine ⟨Q,pos,cont,law,sp,⟨M,bound⟩,sing,α*L,U,θ/Real.sqrt U,M/Real.sqrt (α*L),
    hAL,hU,by positivity,fun t ht => ?_⟩
  have hd := sub_pos.mpr ht.2
  obtain ⟨win,lev⟩ := tracking t ht
  have hR := (mul_pos hL (sq_pos_of_pos hd)).trans_le win.1
  obtain ⟨r,hr,sig⟩ := det (Q t) (bound t ht) (R t) hR lev.ge
  have hrpos := (mul_pos hα hR).trans_le hr.1
  have lower : α*L*(T-t)^2 ≤ r := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left win.1 hα.le).trans hr.1
  have upper := hr.2.trans win.2
  have lo := Real.sqrt_le_sqrt lower
  have hi := Real.sqrt_le_sqrt upper
  rw [Real.sqrt_mul hAL.le,Real.sqrt_sq hd.le] at lo
  rw [Real.sqrt_mul hU.le,Real.sqrt_sq hd.le] at hi
  have iden := amplitude_probe_identity (Q t) hrpos
  have mb : probe (energyPrimitive (Q t)) r ≤ M := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hrpos)).2
    rw [mul_comm]
    exact (primitive_estimate _ _).trans (mul_le_mul_of_nonneg_left (bound t ht) (Real.sqrt_nonneg _))
  refine ⟨r,⟨lower,upper⟩,sig,?_,?_⟩
  · apply (div_le_iff₀ (Real.sqrt_pos.mpr hU)).2
    calc
      θ ≤ ‖rayField (Q t) r‖ * Real.sqrt r := iden ▸ sig
      _ ≤ ‖rayField (Q t) r‖*(Real.sqrt U*(T-t)) := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ = _ := by ring
  · apply (le_div_iff₀ (Real.sqrt_pos.mpr hAL)).2
    calc
      (T-t)*‖rayField (Q t) r‖*Real.sqrt (α*L) = ‖rayField (Q t) r‖*(Real.sqrt (α*L)*(T-t)) := by ring
      _ ≤ ‖rayField (Q t) r‖*Real.sqrt r := mul_le_mul_of_nonneg_left lo (norm_nonneg _)
      _ ≤ M := iden ▸ mb


abbrev measuredBlowup (a T : ℝ) := measuredBlowupAt (1/2) a T

theorem measured_of_mass_solution {a T K L U : ℝ} (hK : 1/8<K) (hL : 0<L) (hU : 0<U)
    (h : massConcentrationSolution a T K L U) : measuredBlowup a T :=
  measured_of_mass_solution_at (by norm_num) (by norm_num; exact hK) hL hU h

theorem measured_blowup_of_galerkin_flux {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {t₀ T K c C M : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ht : t₀<T) (hK : 1/8<K)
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
    (hM : 0≤M) (ball : ∀ n t, t∈Ioo t₀ (τ n) → ‖fields m τ z n t‖≤M)
    (measurements : sampledBound (fields m τ z) t₀ T) : measuredBlowup t₀ T := by
  apply measured_of_mass_solution hK (sq_pos_of_pos (half_pos hc)) (sq_pos_of_pos (by linarith : 0<2*C))
  exact mass_rate_of_galerkin_flux z hm hτ ht (by linarith) hc hcC hzero cont pos level trans flux
    hM ball measurements

theorem all_radii_of_annular_galerkin_flux {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {t₀ T K c C M α β : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ht : t₀<T) (hK : 1/8<K)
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
    (hM : 0≤M) (ball : ∀ n t, t∈Ioo t₀ (τ n) → ‖fields m τ z n t‖≤M)
    (hα : 0<α) (hαβ : α≤β)
    (tails : ∀ n t, t∈Ioo t₀ (τ n) → annularEnergy (fields m τ z n t) (α*ρ n t) (β*ρ n t))
    (measurements : sampledBound (fields m τ z) t₀ T) : existenceWithRadiusAndAmplitudeRate := by
  have hβ := hα.trans_le hαβ
  have h1 : 1≤16*(M+1)^2 := by nlinarith [sq_nonneg M]
  have hB : α≤16*(M+1)^2*β := hαβ.trans ((one_mul β).symm.le.trans
    (mul_le_mul_of_nonneg_right h1 hβ.le))
  apply radius_and_amplitude_of_existence
  apply quadratic_of_flux_detection z hm hτ ht hc hcC hzero
    (tracking_of_galerkin_flux z cont pos level trans flux) hM hα hB ball _ measurements
  intro t ht k hk q hw l u hl win
  have interior : ∀ᶠ n in atTop, t ∈ Ioo t₀ (τ (k n)) :=
    ((hτ.comp hk.tendsto_atTop).eventually (Ioi_mem_nhds ht.2)).mono fun n hn => ⟨ht.1,hn⟩
  exact detection_of_annular_energy hw hl win hK hα hβ
    (interior.mono fun n hn => level (k n) t hn)
    (interior.mono fun n hn => ⟨ball (k n) t hn,tails (k n) t hn⟩)

#print axioms measured_radius_at_threshold
#print axioms exists_fraction_at_threshold
#print axioms exists_detectable_fraction
#print axioms measured_of_mass_solution_at
#print axioms detection_of_annular_energy
#print axioms measured_of_mass_solution
#print axioms measured_blowup_of_galerkin_flux
#print axioms all_radii_of_annular_galerkin_flux
end HBL.TypeIIDynamicSelection.HartreeMeasuredBlowup
