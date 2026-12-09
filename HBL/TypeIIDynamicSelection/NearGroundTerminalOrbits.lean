import HBL.TypeIIDynamicSelection.NearGroundPackets
import HBL.TypeIIDynamicSelection.GalerkinEnergyCalibration

/-! A diagonal sequence of genuine finite Hartree trajectories has near-ground
terminal data, exact ground-level ball mass and asymptotically correct incoming
effective flux, at any prescribed positive sequence of shrinking widths. -/
noncomputable section
open Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.NearGroundTerminalOrbits
open TerminalMassRigidity QuadraticGalerkinHierarchy QuadraticGalerkinTests
open QuadraticGalerkinEnergyDensity QuadraticGalerkinSequence QuadraticBubbleCoordinate
open DynamicMassRadius GalerkinMassBalance GalerkinEnergyCalibration NearGroundPackets

theorem realize_terminal_packets (l τ : ℕ→ℝ) (hl : ∀ k, 0<l k)
    (G : ℕ→RayL2) (p q : ℕ→ℝ→ℝ) (hp : ∀ k, Test (p k)) (hq : ∀ k, Test (q k))
    (near : Tendsto (fun k => ‖smoothRay (p k) (hp k)-G k‖+‖smoothRay (q k) (hq k)‖) atTop (𝓝 0))
    (pack : ∀ᶠ k in atTop, let F := fun (_ : ℝ) => modelPair (p k) (q k)
      massInside F 0 (l k)=massFraction*(l k)^2 ∧ transverse massFraction F 0 (l k)<0)
    (calib : Tendsto (fun k => let F := fun (_ : ℝ) => modelPair (p k) (q k)
      current F 0 (l k)/(transverse massFraction F 0 (l k)*√(l k))) atTop (𝓝 1)) :
    ∃ (N : ℕ→ℕ) (z : ∀ k, Fin (count (N k))→ℂ),
      let F := fun k => orbitField (N k) (τ k) (z k)
      let D := fun k => transverse massFraction (F k) (τ k) (l k)
      let U := fun k => effectiveFlux (F k) (orbitResidual (N k) (τ k) (z k)) (τ k) (l k)
      (∀ k, k≤N k) ∧
      Tendsto (fun k => ‖orbit (N k) (τ k) (z k) (τ k)-G k‖)
        atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, massInside (F k) (τ k) (l k)=massFraction*(l k)^2 ∧ D k<0) ∧
      Tendsto (fun k => U k/(D k*√(l k))) atTop (𝓝 1) := by
  classical
  let P := fun k => modelPair (p k) (q k)
  let d := fun k => transverse massFraction (fun _ => P k) 0 (l k)
  let v := fun k => current (fun _ => P k) 0 (l k)/(d k*√(l k))
  let E := fun k => ‖smoothRay (p k) (hp k)-G k‖+‖smoothRay (q k) (hq k)‖
  let η := fun k : ℕ => 1/((k:ℝ)+1)
  have pos (k : ℕ) : 0<η k := by dsimp [η]; positivity
  have small : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have kp : 0<massFraction := by unfold massFraction; linarith [Real.pi_lt_four]
  let F := fun k m (z : Fin (count m)→ℂ) => orbitField m (τ k) z
  let D := fun k m (z : Fin (count m)→ℂ) => transverse massFraction (F k m z) (τ k) (l k)
  let U := fun k m (z : Fin (count m)→ℂ) =>
    effectiveFlux (F k m z) (orbitResidual m (τ k) z) (τ k) (l k)/(D k m z*√(l k))
  let valid := fun k => massInside (fun _ => P k) 0 (l k)=massFraction*(l k)^2 ∧ d k<0
  let bound := fun k m (z : Fin (count m)→ℂ) =>
    massInside (F k m z) (τ k) (l k)=massFraction*(l k)^2 ∧ D k m z<0 ∧
    |U k m z-v k|<η k ∧ ‖orbit m (τ k) z (τ k)-G k‖<E k+η k
  have exists_row (k : ℕ) : ∃ (m : ℕ) (z : Fin (count m)→ℂ), k≤m ∧ (valid k → bound k m z) := by
    by_cases ok : valid k
    · obtain ⟨hm,hd⟩ := ok
      have rootp := Real.sqrt_pos.mpr (hl k)
      let δ := min (-d k) (η k*√(l k))
      have δp : 0<δ := lt_min (neg_pos.mpr hd) (mul_pos (pos k) rootp)
      have eng : ‖smoothRay (p k) (hp k)+Complex.I • smoothRay (q k) (hq k)-G k‖<E k+η k := by
        rw [show smoothRay (p k) (hp k)+Complex.I • smoothRay (q k) (hq k)-G k=
          (smoothRay (p k) (hp k)-G k)+Complex.I • smoothRay (q k) (hq k) by abel]
        apply (norm_add_le _ _).trans_lt
        simpa only [E,norm_smul,Complex.norm_I,one_mul] using lt_add_of_pos_right (E k) (pos k)
      have large := transfer_annular_tests_around (hp k) (hq k) (G k) kp (hl k) δp (τ k) hm hd.ne eng
      obtain ⟨m,hmk,z,M,T,V,_,H⟩ := ((eventually_ge_atTop k).and large).exists
      refine ⟨m,z,hmk,fun _ => ⟨M,?_,?_,H⟩⟩
      · change |D k m z-d k|<δ at T
        linarith only [(abs_lt.mp T).2,min_le_left (-d k) (η k*√(l k))]
      · change |effectiveFlux (F k m z) (orbitResidual m (τ k) z) (τ k) (l k)/D k m z-
          current (fun _ => P k) 0 (l k)/d k|<δ at V
        change |_/(_*√(l k)) - _/(_*√(l k))|<η k
        rw [←div_div,←div_div,←sub_div,abs_div,abs_of_pos rootp]
        exact (div_lt_iff₀ rootp).mpr (V.trans_le (min_le_right _ _))
    · exact ⟨k,0,le_rfl,fun h => (ok h).elim⟩
  choose N z hN hbound using exists_row
  have good : ∀ᶠ k in atTop, bound k (N k) (z k) :=
    pack.mono fun k hk => hbound k hk
  have enc : Tendsto E atTop (𝓝 0) := near
  have ene := squeeze_zero' (Eventually.of_forall fun k => norm_nonneg (orbit (N k) (τ k) (z k) (τ k)-G k))
    (good.mono fun _ h => h.2.2.2.le) (by simpa only [add_zero] using enc.add small)
  have dif : Tendsto (fun k => U k (N k) (z k)-v k) atTop (𝓝 0) :=
    squeeze_zero_norm' (good.mono fun _ h => h.2.2.1.le) small
  have vel : Tendsto v atTop (𝓝 1) := calib
  refine ⟨N,z,hN,ene,good.mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  simpa only [zero_add,sub_add_cancel] using dif.add vel

theorem exists_near_ground_terminal_orbits (l τ : ℕ→ℝ) (hl : ∀ k, 0<l k)
    (shrink : Tendsto l atTop (𝓝 0)) :
    ∃ (N : ℕ→ℕ) (z : ∀ k, Fin (count (N k))→ℂ),
      let F := fun k => orbitField (N k) (τ k) (z k)
      let D := fun k => transverse massFraction (F k) (τ k) (l k)
      let U := fun k => effectiveFlux (F k) (orbitResidual (N k) (τ k) (z k)) (τ k) (l k)
      (∀ k, k≤N k) ∧
      Tendsto (fun k => ‖orbit (N k) (τ k) (z k) (τ k)-ground (inv_pos.mpr (hl k))‖)
        atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, massInside (F k) (τ k) (l k)=massFraction*(l k)^2 ∧ D k<0) ∧
      Tendsto (fun k => U k/(D k*√(l k))) atTop (𝓝 1) := by
  obtain ⟨p,q,hp,hq,near,pack,calib⟩ := exists_near_ground_packets l hl shrink
  exact realize_terminal_packets l τ hl _ p q hp hq near pack calib

#print axioms realize_terminal_packets
#print axioms exists_near_ground_terminal_orbits
end HBL.TypeIIDynamicSelection.NearGroundTerminalOrbits
