import HBL.TypeIIDynamicSelection.GroundCoreApproximants
import HBL.TypeIIDynamicSelection.GroundPacketAlgebra

/-! Near-ground incoming terminal packets, with exact ball mass and
asymptotically calibrated boundary current on every shrinking scale. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.NearGroundPackets
open TerminalMassRigidity DynamicMassRadius QuadraticGalerkinTests QuadraticGalerkinEnergyDensity
open QuadraticCriticalDilation QuadraticBubbleCoordinate QuadraticGalerkinVanishingMass
open BoundedTerminalPacket GroundPacketAlgebra GroundCoreApproximants

theorem exists_near_ground_packets (l : ℕ→ℝ) (hl : ∀ n, 0<l n)
    (shrink : Tendsto l atTop (𝓝 0)) :
    ∃ (p q : ℕ→ℝ→ℝ) (hp : ∀ n, Test (p n)) (hq : ∀ n, Test (q n)),
      let F := fun n => modelPair (p n) (q n)
      let D := fun n => transverse massFraction (fun _ => F n) 0 (l n)
      let J := fun n => current (fun _ => F n) 0 (l n)
      Tendsto (fun n => ‖smoothRay (p n) (hp n)-ground (inv_pos.mpr (hl n))‖+
        ‖smoothRay (q n) (hq n)‖) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, massInside (fun _ => F n) 0 (l n)=massFraction*(l n)^2 ∧ D n<0) ∧
      Tendsto (fun n => J n/(D n*√(l n))) atTop (𝓝 1) := by
  obtain ⟨w,f,hf,wp,wsq,energy,Aconv,jet⟩ := unit_cutoff_limits
  obtain ⟨g,hg,gz,gd⟩ := exists_tangent
  let K := massFraction
  have kp : 0<K := by dsimp [K,massFraction]; linarith [Real.pi_lt_four]
  let d := 2*K-w^2
  have dn : d<0 := by dsimp [d,K,massFraction]; rw [wsq]; linarith [Real.pi_gt_three]
  let β := d/w
  let b := fun n => β*(l n*√(l n))
  have bc : Tendsto b atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using (shrink.mul shrink.sqrt).const_mul β
  let H := ∫ x in (0:ℝ)..1,(g x)^2
  let A := fun n => (∫ x in (0:ℝ)..1,(f n x)^2)+(b n)^2*H
  have ac : Tendsto A atTop (𝓝 K) := by
    simpa only [zero_pow (by decide : 2≠0),zero_mul,add_zero] using Aconv.add ((bc.pow 2).mul_const H)
  let s := fun n => √(K/A n)
  have sc : Tendsto s atTop (𝓝 1) := by
    have quot := (tendsto_const_nhds (x:=K)).div ac kp.ne'
    simpa only [Function.comp_def,Pi.div_apply,div_self kp.ne',Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp quot)
  let p := fun n => component (l n) (s n) (f n)
  let q := fun n => component (l n) (s n*b n) g
  let hp := fun n => component_test (hl n) (s n) (hf n)
  let hq := fun n => component_test (hl n) (s n*b n) hg
  let F := fun n => modelPair (p n) (q n)
  let D := fun n => transverse K (fun _ => F n) 0 (l n)
  let J := fun n => current (fun _ => F n) 0 (l n)
  let E := fun n => 2*K-(s n)^2*(f n 1)^2
  have ec : Tendsto E atTop (𝓝 d) := by
    simpa only [one_pow,one_mul] using tendsto_const_nhds.sub ((sc.pow 2).mul (jet.pow 2))
  have laws n : massInside (fun _ => F n) 0 (l n)=(l n)^2*(s n)^2*A n ∧
      D n=l n*E n ∧ J n=(s n)^2*f n 1*b n := packet_laws (hl n) (s n) (b n) K (hf n) hg gz gd
  have cre : Tendsto (fun n => (s n:ℂ) • smoothRay (f n) (hf n)) atTop (𝓝 (ground (l:=1) zero_lt_one)) := by
    simpa only [Function.comp_apply,Complex.ofReal_one,one_smul] using ((Complex.continuous_ofReal.tendsto 1).comp sc).smul energy
  have re : Tendsto (fun n => ‖smoothRay (p n) (hp n)-ground (inv_pos.mpr (hl n))‖) atTop (𝓝 0) := by
    have id (n : ℕ) : ‖smoothRay (p n) (hp n)-ground (inv_pos.mpr (hl n))‖ =
        ‖(s n:ℂ) • smoothRay (f n) (hf n)-ground (l:=1) zero_lt_one‖ := by
      rw [show ‖smoothRay (p n) (hp n)-ground (inv_pos.mpr (hl n))‖=_
        from scaled_error (inv_pos.mpr (hl n)) (mult_test (s n) (hf n)),mult_energy (s n) (hf n)]
    simp only [id]
    exact tendsto_iff_norm_sub_tendsto_zero.mp cre
  have im : Tendsto (fun n => ‖smoothRay (q n) (hq n)‖) atTop (𝓝 0) := by
    have id (n : ℕ) : ‖smoothRay (q n) (hq n)‖=|s n*b n| *‖smoothRay g hg‖ := by
      rw [show smoothRay (q n) (hq n)=_ from scaled_energy (inv_pos.mpr (hl n)) (mult_test (s n*b n) hg),
        dilate_isometry,mult_energy (s n*b n) hg,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    simp only [id]
    simpa only [one_mul,abs_zero,zero_mul] using ((sc.mul bc).abs.mul_const ‖smoothRay g hg‖)
  refine ⟨p,q,hp,hq,by simpa only [zero_add] using re.add im,?_,?_⟩
  · filter_upwards [ac.eventually (Ioi_mem_nhds kp),ec.eventually (Iio_mem_nhds dn)] with n ha he
    refine ⟨?_,(laws n).2.1.trans_lt (mul_neg_of_pos_of_neg (hl n) he)⟩
    rw [(laws n).1,show (s n)^2=K/A n from Real.sq_sqrt (div_nonneg kp.le ha.le)]
    field_simp [ha.ne']
    rfl
  · have N := ((sc.pow 2).mul jet).mul_const β
    have ratio := N.div ec dn.ne
    have target : (1:ℝ)^2*w*β/d=1 := by
      dsimp [β]
      field_simp [wp.ne',dn.ne]
    have reduce (n : ℕ) : J n/(D n*√(l n))=((s n)^2*f n 1*β)/E n := by
      rw [(laws n).2.2,(laws n).2.1]
      have h : l n*√(l n)≠0 := (mul_pos (hl n) (Real.sqrt_pos.mpr (hl n))).ne'
      change (s n)^2*f n 1*(β*(l n*√(l n)))/(l n*E n*√(l n))=_
      rw [show l n*E n*√(l n)=E n*(l n*√(l n)) by ring,←mul_assoc,mul_div_mul_right _ _ h]
    change Tendsto (fun n => J n/(D n*√(l n))) atTop (𝓝 1)
    simp only [reduce]
    rw [target] at ratio
    exact ratio

#print axioms exists_near_ground_packets
end HBL.TypeIIDynamicSelection.NearGroundPackets
