import HBL.TypeIIDynamicSelection.RadiativeGroundWindows
import HBL.TypeIIDynamicSelection.QuadraticGalerkinMatchedDensity
import HBL.TypeIIDynamicSelection.QuadraticMatchedRadiationData

/-! Terminal trajectories with the physical radiation selected by the central
Hartree matching equation. The cutoffs used to realize the radiation are
removed strongly in the same sequence on which the incoming mass clock is calibrated. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.MatchedRadiationWindows
open TerminalMassRigidity QuadraticGalerkinTests QuadraticGalerkinEnergyDensity
open QuadraticGalerkinHierarchy QuadraticGalerkinSequence QuadraticBubbleCoordinate
open DynamicMassRadius GalerkinMassBalance GalerkinEnergyCalibration FixedExteriorTest
open NearGroundPackets NearGroundTerminalOrbits NearGroundLocalWindows LocalMassClock
open QuadraticRadiationCoordinate QuadraticMatchedRadiationData QuadraticGalerkinMatchedDensity
open QuadraticWeakLimit QuadraticCriticalDilation

/-- Slow down a sequence of exterior approximations so that its inner cutoff
always lies beyond the prescribed, possibly nonmonotone, core scales eventually. -/
theorem select_exterior (l b : ℕ → ℝ) (shrink : Tendsto l atTop (𝓝 0)) (hb : ∀ n, 0<b n) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ k in atTop, l k < b (j k) := by
  classical
  let j := fun k => Nat.findGreatest (fun n => l k < b n) k
  refine ⟨j,tendsto_atTop.mpr (fun n => ?_),?_⟩
  · filter_upwards [eventually_ge_atTop n,shrink.eventually_lt_const (hb n)] with k hk hn
    exact Nat.le_findGreatest hk hn
  · filter_upwards [shrink.eventually_lt_const (hb 0)] with k hk
    exact Nat.findGreatest_spec (P:=fun n => l k<b n) (Nat.zero_le k) hk

private theorem interior {v : ℝ→ℝ} {b l : ℝ} (hl : 0<l) (hlt : l<b)
    (outside : ∀ r, r<b → v r=0) (p q : ℝ→ℝ) :
    let F := fun _ : ℝ => modelPair p q
    let V := fun _ : ℝ => modelPair (p+v) q
    massInside V 0 l=massInside F 0 l ∧ transverse massFraction V 0 l=transverse massFraction F 0 l ∧
      current V 0 l=current F 0 l := by
  have point {r : ℝ} (hr : r<b) : modelPair (p+v) q r=modelPair p q r := by
    simp only [modelPair,Pi.add_apply,outside r hr,add_zero]
  have eq : modelPair (p+v) q =ᶠ[𝓝 l] modelPair p q := by
    filter_upwards [Iio_mem_nhds hlt] with r hr using point hr
  refine ⟨?_,?_,?_⟩
  · apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hl.le] at hr
    exact congrArg (fun z : ℂ => ‖z‖^2) (point (hr.2.trans_lt hlt))
  · dsimp only [transverse]
    rw [point hlt]
  · dsimp only [current]
    rw [point hlt,eq.deriv_eq]

/-- Any real critical-energy limit of smooth annular data can be prescribed as the
regular part. Core mass and effective flux use the exact finite dynamical field. -/
theorem prescribed_windows (Z : RayL2) (v : ℕ→ℝ→ℝ) (hv : ∀ n, Test (v n))
    (approximation : Tendsto (fun n => smoothRay (v n) (hv n)) atTop (𝓝 Z))
    (l τ : ℕ→ℝ) (hl : ∀ k, 0<l k) (shrink : Tendsto l atTop (𝓝 0)) :
    ∃ (N : ℕ→ℕ) (z : ∀ k, Fin (count (N k))→ℂ) (ε : ℕ→ℝ),
      (∀ k, k≤N k ∧ 0<ε k) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∃ a d B : ℝ, clockOn (orbitField (N k) (τ k) (z k)) (orbitResidual (N k) (τ k) (z k))
        massFraction (τ k) (l k) (1-ε k) (1+ε k) a d B ∧
        ∀ t∈Icc a (τ k), ‖orbit (N k) (τ k) (z k) t-(ground (inv_pos.mpr (hl k))+Z)‖<ε k := by
  choose m hm using fun n => test_window (hv n)
  obtain ⟨j,hj,sep⟩ := select_exterior l (fun n => lower (m n)) shrink (fun n => lower_pos _)
  have vanish (n : ℕ) (r : ℝ) (hr : r<lower (m n)) : v n r=0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hr.not_ge ((hm n h).1))
  obtain ⟨p,q,hp,hq,near,pack,calib⟩ := exists_near_ground_packets l hl shrink
  let p' := fun k => p k+v (j k)
  let hp' := fun k => add_test (hp k) (hv (j k))
  let G := fun k => ground (inv_pos.mpr (hl k))+Z
  have nr := tendsto_iff_norm_sub_tendsto_zero.mp (approximation.comp hj)
  have near' : Tendsto (fun k => ‖smoothRay (p' k) (hp' k)-G k‖+‖smoothRay (q k) (hq k)‖)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) _ (by simpa only [add_zero] using near.add nr)
    intro k
    change ‖smoothRay (p k+v (j k)) _-(ground _+Z)‖+_≤_
    rw [smoothRay_add (hp k) (hv (j k)),add_sub_add_comm]
    change ‖(smoothRay (p k) (hp k)-ground (inv_pos.mpr (hl k)))+(smoothRay (v (j k)) (hv (j k))-Z)‖+
      ‖smoothRay (q k) (hq k)‖ ≤
      (‖smoothRay (p k) (hp k)-ground (inv_pos.mpr (hl k))‖+‖smoothRay (q k) (hq k)‖)+‖smoothRay (v (j k)) (hv (j k))-Z‖
    linarith only [norm_add_le (smoothRay (p k) (hp k)-ground (inv_pos.mpr (hl k))) (smoothRay (v (j k)) (hv (j k))-Z)]
  have valid := sep.mono (fun k hk => interior (hl k) hk (vanish (j k)) (p k) (q k))
  have pack' : ∀ᶠ k in atTop, let F := fun (_ : ℝ) => modelPair (p' k) (q k)
      massInside F 0 (l k)=massFraction*(l k)^2 ∧ transverse massFraction F 0 (l k)<0 := by
    filter_upwards [valid,pack] with k hi h using ⟨hi.1.trans h.1,hi.2.1.trans_lt h.2⟩
  have calib' : Tendsto (fun k => let F := fun (_ : ℝ) => modelPair (p' k) (q k)
      current F 0 (l k)/(transverse massFraction F 0 (l k)*√(l k))) atTop (𝓝 1) := by
    apply calib.congr'
    filter_upwards [valid] with k h
    dsimp only [p']
    rw [h.2.2,h.2.1]
  obtain ⟨N,z,rank,energy,mass,flux⟩ := realize_terminal_packets l τ hl G p' q hp' hq near' pack' calib'
  obtain ⟨ε,hε,h0,hw⟩ := windows_of_convergent_calibrations massFraction l τ hl N z G energy mass flux
  exact ⟨N,z,ε,fun k => ⟨rank k,hε k⟩,h0,hw⟩

/-- The origin matching identity, positive physical radiation mass, incoming
clock, and physical regular trace all refer to the same selected profile. -/
theorem exists_matched_windows (l τ : ℕ→ℝ) (hl : ∀ k, 0<l k) (shrink : Tendsto l atTop (𝓝 0)) :
    ∃ δ : ℝ, ∃ hδ : 0<δ, ∃ d : ℝ, Data hδ d ∧
    ∃ (N : ℕ→ℕ) (z : ∀ k, Fin (count (N k))→ℂ) (ε : ℕ→ℝ),
      (∀ k, k≤N k ∧ 0<ε k) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∃ a c B : ℝ, clockOn (orbitField (N k) (τ k) (z k)) (orbitResidual (N k) (τ k) (z k))
        massFraction (τ k) (l k) (1-ε k) (1+ε k) a c B ∧
        ∀ t∈Icc a (τ k),
          ‖orbit (N k) (τ k) (z k) t-(ground (inv_pos.mpr (hl k))+radiationCoordinate hδ d)‖<ε k ∧
          ∀ r : ℝ, 0<r → ‖orbitField (N k) (τ k) (z k) t r-
            ((r*QuadraticTerminalRadiation.radiation δ d r:ℝ):ℂ)‖≤√r*ε k+√(l k) := by
  obtain ⟨δ,hδ,d,data⟩ := exists_small_matched
  obtain ⟨v,hv,hlim⟩ := smooth_matched_limit hδ d
  obtain ⟨N,z,ε,rank,h0,win⟩ := prescribed_windows _ v hv hlim l τ hl shrink
  refine ⟨δ,hδ,d,data,N,z,ε,rank,h0,?_⟩
  filter_upwards [win] with k hw
  obtain ⟨a,c,B,clock,near⟩ := hw
  refine ⟨a,c,B,clock,fun t ht => ⟨near t ht,?_⟩⟩
  intro r hr
  let A := orbit (N k) (τ k) (z k) t
  let Q := ground (inv_pos.mpr (hl k))
  let Z := radiationCoordinate hδ d
  have eq : orbitField (N k) (τ k) (z k) t r-((r*QuadraticTerminalRadiation.radiation δ d r:ℝ):ℂ)=
      energyPrimitive (A-(Q+Z)) r+energyPrimitive Q r := by
    rw [primitive_sub,primitive_add,radiation_primitive hδ d hr]
    change energyPrimitive A r-_=_
    abel
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add
    ((primitive_estimate _ _).trans (mul_le_mul_of_nonneg_left (near t ht).le (Real.sqrt_nonneg _)))
    (RadiativeGroundOrbits.core_bound (hl k) hr))

#print axioms select_exterior
#print axioms prescribed_windows
#print axioms exists_matched_windows
end HBL.TypeIIDynamicSelection.MatchedRadiationWindows
