import HBL.TypeIIDynamicSelection.NearGroundTerminalOrbits
import HBL.TypeIIDynamicSelection.FixedExteriorTest
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Shrinking incoming terminal data with a prescribed nonzero exterior
mode. The critical energy distance, shell mass and effective current refer
to the same canonical finite orbit. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.RadiativeGroundOrbits
open HBL.Modulation TerminalMassRigidity QuadraticWeakLimit QuadraticCriticalDilation
open QuadraticGalerkinHierarchy QuadraticGalerkinTests QuadraticGalerkinEnergyDensity
open QuadraticGalerkinSequence QuadraticBubbleCoordinate NearGroundPackets DynamicMassRadius
open GalerkinMassBalance GalerkinEnergyCalibration FixedExteriorTest GroundCoreApproximants
open NearGroundTerminalOrbits

def radiation := smoothRay exterior exterior_test

theorem core_bound {L r : ℝ} (hL : 0<L) (hr : 0<r) :
    ‖energyPrimitive (ground (inv_pos.mpr hL)) r‖≤√L := by
  have scale {l : ℝ} (hl : 0<l) : |bubbleMassField l r| ≤ (Real.sqrt l)⁻¹ := by
    have hs := Real.sqrt_pos.mpr hl
    have dim : l*r≤Real.sqrt (1+(l*r)^2) :=
      (Real.le_sqrt (mul_nonneg hl.le hr.le) (by positivity)).mpr (by nlinarith)
    have root : 0<Real.sqrt (1+(l*r)^2) := Real.sqrt_pos.mpr (by positivity)
    unfold bubbleMassField bubble
    rw [abs_of_pos (by positivity),←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ root hs]
    calc
      r*Real.sqrt l*Real.sqrt l=l*r := by nlinarith [Real.sq_sqrt hl.le]
      _ ≤ 1*_ := by simpa only [one_mul] using dim
  rw [ground_primitive _ hr,Complex.norm_real,Real.norm_eq_abs]
  simpa only [Real.sqrt_inv,inv_inv] using scale (inv_pos.mpr hL)

theorem exterior_mass_limit {A : ℕ→RayL2} {l : ℕ→ℝ} (hl : ∀ k, 0<l k)
    (shrink : Tendsto l atTop (𝓝 0))
    (near : Tendsto (fun k => ‖A k-(ground (inv_pos.mpr (hl k))+radiation)‖) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ r in (5:ℝ)..6, ‖energyPrimitive (A k) r‖^2) atTop (𝓝 1) := by
  let e := fun k => ‖A k-(ground (inv_pos.mpr (hl k))+radiation)‖
  let b := fun k => √6*e k+√(l k)
  have bzero : Tendsto b atTop (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero,zero_add] using (near.const_mul (√6)).add shrink.sqrt
  have approx (k : ℕ) {r : ℝ} (hr : r∈Icc (5:ℝ) 6) : ‖energyPrimitive (A k) r-1‖≤b k := by
    let q := ground (inv_pos.mpr (hl k))
    have rpos : 0<r := (by norm_num : (0:ℝ)<5).trans_le hr.1
    have rad : energyPrimitive radiation r=1 := by
      rw [radiation,primitive_real_test exterior_test rpos.le,exterior_plateau hr,Complex.ofReal_one]
    have eq : energyPrimitive (A k) r-1 =
        energyPrimitive (A k-(q+radiation)) r + energyPrimitive q r := by
      rw [primitive_sub,primitive_add,rad]
      abel
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add
      ((primitive_estimate _ _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr.2) (norm_nonneg _)))
      (core_bound (hl k) rpos))
  have B : BddAbove (range b) := bzero.bddAbove_range
  obtain ⟨C,hC⟩ := B
  have c (k : ℕ) {r : ℝ} (hr : r∈Icc (5:ℝ) 6) : ‖energyPrimitive (A k) r‖ ≤ C+1 := by
    calc
      _ ≤ ‖energyPrimitive (A k) r-1‖+‖(1:ℂ)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (energyPrimitive (A k) r-1) 1
      _ ≤ _ := by rw [norm_one]; exact add_le_add ((approx k hr).trans (hC (mem_range_self k))) le_rfl
  have P {r : ℝ} (hr : r∈Icc (5:ℝ) 6) : Tendsto (fun k => energyPrimitive (A k) r) atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun k => approx k hr) bzero)
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (5:ℝ)≤6)]
  have res : Tendsto (fun k => ∫ r in Ioc (5:ℝ) 6, ‖energyPrimitive (A k) r‖^2) atTop
      (𝓝 (∫ _r in Ioc (5:ℝ) 6, (1:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (C+1)^2)
    · intro k
      exact ((continuous_primitive (A k)).norm.pow 2).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(5:ℝ)) (b:=6))] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (c k ⟨hx.1.le,hx.2⟩) 2
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(5:ℝ)) (b:=6))] with x hx
      simpa using (P ⟨hx.1.le,hx.2⟩).norm.pow 2
  norm_num [setIntegral_const,MeasureTheory.measureReal_def,Real.volume_Ioc] at res
  exact res

private theorem interior {l : ℝ} (hl : 0<l) (small : l<2) (p q : ℝ→ℝ) :
    let F := fun _ : ℝ => modelPair p q
    let V := fun _ : ℝ => modelPair (p+exterior) q
    massInside V 0 l=massInside F 0 l ∧ transverse massFraction V 0 l=transverse massFraction F 0 l ∧
      current V 0 l=current F 0 l := by
  have point := pair_interior p q small.le
  have eq : modelPair (p+exterior) q =ᶠ[𝓝 l] modelPair p q := by
    filter_upwards [Iio_mem_nhds small] with r hr using pair_interior p q (le_of_lt hr)
  refine ⟨?_,?_,?_⟩
  · apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hl.le] at hr
    exact congrArg (fun z : ℂ => ‖z‖^2) (pair_interior p q (hr.2.trans small.le))
  · dsimp only [transverse]
    rw [point]
  · dsimp only [current]
    rw [point,eq.deriv_eq]

theorem exists_radiative_ground_orbits (l τ : ℕ→ℝ) (hl : ∀ k, 0<l k)
    (shrink : Tendsto l atTop (𝓝 0)) :
    ∃ (N : ℕ→ℕ) (z : ∀ k, Fin (count (N k))→ℂ),
      let F := fun k => orbitField (N k) (τ k) (z k)
      let D := fun k => transverse massFraction (F k) (τ k) (l k)
      let U := fun k => effectiveFlux (F k) (orbitResidual (N k) (τ k) (z k)) (τ k) (l k)
      (∀ k, k≤N k) ∧
      Tendsto (fun k => ‖orbit (N k) (τ k) (z k) (τ k)-(ground (inv_pos.mpr (hl k))+radiation)‖)
        atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, massInside (F k) (τ k) (l k)=massFraction*(l k)^2 ∧ D k<0) ∧
      Tendsto (fun k => U k/(D k*√(l k))) atTop (𝓝 1) ∧
      Tendsto (fun k => ∫ r in (5:ℝ)..6, ‖F k (τ k) r‖^2) atTop (𝓝 1) := by
  obtain ⟨p,q,hp,hq,near,pack,calib⟩ := exists_near_ground_packets l hl shrink
  let p' := fun k => p k+exterior
  let hp' := fun k => add_test (hp k) exterior_test
  let G := fun k => ground (inv_pos.mpr (hl k))+radiation
  have near' : Tendsto (fun k => ‖smoothRay (p' k) (hp' k)-G k‖+‖smoothRay (q k) (hq k)‖)
      atTop (𝓝 0) := by
    have add (k : ℕ) : smoothRay (p' k) (hp' k)=smoothRay (p k) (hp k)+radiation :=
      smoothRay_add (hp k) exterior_test
    simpa only [add,G,add_sub_add_right_eq_sub] using near
  have valid := (shrink.eventually_lt_const (by norm_num : (0:ℝ)<2)).mono (fun k hk => interior (hl k) hk (p k) (q k))
  have pack' : ∀ᶠ k in atTop, let F := fun (_ : ℝ) => modelPair (p' k) (q k)
      massInside F 0 (l k)=massFraction*(l k)^2 ∧ transverse massFraction F 0 (l k)<0 := by
    filter_upwards [valid,pack] with k hi h using ⟨hi.1.trans h.1,hi.2.1.trans_lt h.2⟩
  have calib' : Tendsto (fun k => let F := fun (_ : ℝ) => modelPair (p' k) (q k)
      current F 0 (l k)/(transverse massFraction F 0 (l k)*√(l k))) atTop (𝓝 1) := by
    apply calib.congr'
    filter_upwards [valid] with k h
    dsimp only [p']
    rw [h.2.2,h.2.1]
  obtain ⟨N,z,rank,eng,mass,flux⟩ := realize_terminal_packets l τ hl G p' q hp' hq near' pack' calib'
  exact ⟨N,z,rank,eng,mass,flux,exterior_mass_limit hl shrink eng⟩

#print axioms exterior_mass_limit
#print axioms exists_radiative_ground_orbits
end HBL.TypeIIDynamicSelection.RadiativeGroundOrbits
