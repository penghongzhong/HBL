import HBL.TypeIIDynamicSelection.FixedExteriorTest
import HBL.TypeIIDynamicSelection.BoundedTerminalPacket

/-! Uniform-cost core packets and a fixed exterior mass, on the same
terminal test functions at every prescribed small radius. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.RadiativeBoundedPacket
open TerminalMassRigidity QuadraticGalerkinTests QuadraticGalerkinEnergyDensity
open DynamicMassRadius FixedExteriorTest BoundedTerminalPacket

/-- The exterior mass is exactly 1 at every scale. All measured data
and the uniform energy estimate use the very same pair of smooth tests. -/
theorem exists_uniform_radiative_packets :
    ∃ M : ℝ, ∀ {l : ℝ}, 0<l → l<1 →
    ∃ (f g : ℝ → ℝ) (hf : Test f) (hg : Test g),
      ‖smoothRay f hf‖+‖smoothRay g hg‖<M ∧
      massInside (fun _ => modelPair f g) 0 l=1*l^2 ∧
      transverse 1 (fun _ => modelPair f g) 0 l<0 ∧
      (1/2:ℝ)*√l<current (fun _ => modelPair f g) 0 l/transverse 1 (fun _ => modelPair f g) 0 l ∧
      current (fun _ => modelPair f g) 0 l/transverse 1 (fun _ => modelPair f g) 0 l<3*√l ∧
      (∫ r in (5:ℝ)..6, ‖modelPair f g r‖^2)=1 := by
  obtain ⟨M,bounded⟩ := exists_uniform_packets
  refine ⟨M+‖smoothRay exterior exterior_test‖,?_⟩
  intro l hl h₁
  obtain ⟨f,g,hf,hg,supp,energy,level,trans,lo,hi⟩ := bounded hl h₁
  obtain ⟨eqM,eqD,eqJ,eqS⟩ := add_exterior_measurements f g (K:=1) hl
    (show l<2 by linarith) (fun r hr => supp r (by linarith [hr.1]))
  refine ⟨f+exterior,g,add_test hf exterior_test,hg,?_,eqM.trans level,?_,?_,?_,eqS⟩
  · have h := exterior_energy hf
    linarith
  · exact eqD.trans_lt trans
  · rw [eqJ,eqD]
    exact lo
  · rw [eqJ,eqD]
    exact hi

#print axioms exists_uniform_radiative_packets
end HBL.TypeIIDynamicSelection.RadiativeBoundedPacket
