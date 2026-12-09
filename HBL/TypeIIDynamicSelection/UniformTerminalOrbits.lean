import HBL.TypeIIDynamicSelection.GalerkinEnergyCalibration
import HBL.TypeIIDynamicSelection.RadiativeBoundedPacket

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.UniformTerminalOrbits
open QuadraticGalerkinHierarchy QuadraticGalerkinSequence DynamicMassRadius GalerkinMassBalance
open RadiativeBoundedPacket GalerkinEnergyCalibration
/-- Every prescribed small radius occurs on real terminal orbits at uniformly
bounded kinetic norm and with a uniformly nonvanishing exterior mass. -/
theorem exists_uniform_terminal_orbits :
    ∃ M : ℝ, ∀ {l ε : ℝ}, 0<l → l<1 → 0<ε → ∀ τ : ℝ,
    ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      let F := orbitField n τ z
      let D := transverse 1 F τ l
      let V := effectiveFlux F (orbitResidual n τ z) τ l/D
      massInside F τ l=1*l^2 ∧ D<0 ∧ (1/2:ℝ)*√l<V ∧ V<3*√l ∧
      |(∫r in (5:ℝ)..6, ‖F τ r‖^2)-1|<ε ∧ ‖orbit n τ z τ‖<M := by
  obtain ⟨M,pack⟩ := exists_uniform_radiative_packets
  refine ⟨M,?_⟩
  intro l ε hl h1 he τ
  obtain ⟨f,g,hf,hg,energy,mass,neg,lo,hi,shell⟩ := pack hl h1
  let F := modelPair f g
  let D := transverse 1 (fun _ => F) 0 l
  let V := current (fun _ => F) 0 l/D
  let δ := min ε (min (-D) (min (V-(1/2)*√l) (3*√l-V)))
  have hδ : 0<δ := lt_min he (lt_min (neg_pos.mpr neg) (lt_min (sub_pos.mpr lo) (sub_pos.mpr hi)))
  have ed : δ≤ -D := (min_le_right _ _).trans (min_le_left _ _)
  have el : δ≤ V-(1/2)*√l :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have eu : δ≤ 3*√l-V :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [transfer_annular_tests hf hg zero_lt_one hl hδ τ mass neg.ne energy] with n row
  obtain ⟨z,hm,hd,hv,hs,hM⟩ := row
  let B := transverse 1 (orbitField n τ z) τ l
  let U := effectiveFlux (orbitField n τ z) (orbitResidual n τ z) τ l/B
  change |B-D|<δ at hd
  change |U-V|<δ at hv
  rw [shell] at hs
  refine ⟨z,hm,?_,?_,?_,hs.trans_le (min_le_left _ _),hM⟩
  · change B<0
    linarith only [(abs_lt.mp hd).2,ed]
  · change (1/2:ℝ)*√l<U
    linarith only [(abs_lt.mp hv).1,el]
  · change U<3*√l
    linarith only [(abs_lt.mp hv).2,eu]

#print axioms exists_uniform_terminal_orbits
end HBL.TypeIIDynamicSelection.UniformTerminalOrbits
