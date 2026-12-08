import HBL.TypeIIDynamicSelection.QuadraticCoreMatchedPotential

/-! Estimate the true reference density after removal of the smooth physical
radiation. The bound on the spatial derivative costs only b² for the
bubble-radiation product, regardless of the size of its support. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticReferenceDensity
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticCentralPotential (centralMoment c)
open HBL.TypeIIDynamicSelection.QuadraticCenteredGradient
open HBL.TypeIIDynamicSelection.QuadraticCorePotential (decay)
open HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
open HBL.TypeIIDynamicSelection.QuadraticCoreMatchedPotential (referenceDensity)
open HBL.TypeIIDynamicSelection.QuadraticMixedMoment
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity (firstOrder)
open HBL.TypeIIDynamicSelection.QuadraticTwoZonePotential (two_zone_moment)

private structure Control (f : ℝ → ℝ) (S J : ℝ) : Prop where
  meas : Measurable f
  int : IntegrableOn f (Ioi 0)
  center : |centralMoment f| ≤ S
  jet (y : ℝ) (hy : 0<y) : Bound y f J

private theorem Control.add {f g : ℝ → ℝ} {S T A B : ℝ} (hf : Control f S A) (hg : Control g T B) :
    Control (f+g) (S+T) (A+B) := by
  have e : centralMoment (f+g)=centralMoment f+centralMoment g := by
    simp only [centralMoment,Pi.add_apply,integral_add hf.int hg.int,mul_add]
  exact ⟨hf.meas.add hg.meas,hf.int.add hg.int,e ▸ (abs_add_le _ _).trans (add_le_add hf.center hg.center),
    fun y hy => (hf.jet y hy).add (hg.jet y hy)⟩

private theorem compact_control {f : ℝ → ℝ} {U A : ℝ} (hU : 0<U) (hA : 0≤A) (mf : Measurable f)
    (hb : ∀ y, 0<y → y≤U → Bound y f A) (off : ∀ y, U<y → f y=0) :
    Control f (2*|c| *A*U) A := by
  obtain ⟨i,s⟩ := compact_moment hU.le mf (fun y hy h => (le_add_of_nonneg_right (abs_nonneg _)).trans (hb y hy h).bound) off
  refine ⟨mf,i,s,fun y hy => ?_⟩
  by_cases h : y≤U
  · exact hb y hy h
  · have e : f =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with z hz using off z hz
    exact ⟨(differentiableAt_const _).congr_of_eventuallyEq e,by simpa only [firstOrder,e.eq_of_nhds,e.deriv_eq,deriv_const,mul_zero,abs_zero,add_zero] using hA⟩

private theorem fourth_diff {f g : ℝ → ℝ} {y M E : ℝ} (hf : Bound y f M) (hg : Bound y g M)
    (d : Bound y (f-g) E) : Bound y (f^4-g^4) (4*E*M^3) := by
  have eq : f^4-g^4=(f-g)*(f+g)*(f^2+g^2) := by ring
  rw [eq]
  apply ((d.mul (hf.add hg)).mul ((hf.pow 2).add (hg.pow 2))).change
  apply le_of_eq; ring

structure Components (W G Y z : ℝ → ℝ) (C l b R U : ℝ) : Prop where
  mW : Measurable W
  mG : Measurable G
  mY : Measurable Y
  mz : Measurable z
  localized : ∀ y, 0<y → y<R → G y=W y
  exterior : ∀ y, R≤y → Bound y G (C/y) ∧ Bound y W (C/y) ∧ Bound y (G-W) (C*l)
  cross : ∀ y, 0<y → y≤U → Bound y G (C*decay y) ∧ Bound y Y (b*(1+y))
  radiationOff : ∀ y, U<y → Y y=0
  correction : ∀ y, 0<y → y≤8*R → Bound y Y (b*(1+8*R)) ∧
    Bound y z (b*(1+8*R)) ∧ Bound y (Y-z) b
  exteriorMatch : ∀ y, 8*R<y → Y y=z y

def tailA (C l : ℝ) := 4*C^4*l
def crossA (C b : ℝ) := 2*C^2*b^2
def innerA (b R : ℝ) := 4*b^4*(1+8*R)^3

/-- z is the physical radiation and Y contains the same imaginary correction
used to define the moment. U is the actual radiation support in bubble variables. -/
theorem true_reference_density {W G Y z : ℝ → ℝ} {C l b R U r : ℝ}
    (hl : 0≤l) (hR : 0<R) (hU : 0<U) (hr : 0<r)
    (h : Components W G Y z C l b R U) :
    let f := referenceDensity W G Y-z^4
    let M := tailA C l/R^3+crossA C b+innerA b R
    let S := tailA C l/(2*R^2)+crossA C b*U+innerA b R*(8*R)
    (∀ x, 0<x → rowIntegrable x f) ∧ IntegrableOn f (Ioi 0) ∧ |centralMoment f| ≤ 2*|c| *S ∧
    DifferentiableAt ℝ (radialHartreePotential f) r ∧
    |radialHartreePotential f r-centralMoment f| ≤ gradConstant*M*r ∧
    |deriv (radialHartreePotential f) r| ≤ gradConstant*M := by
  let q := G^4-W^4
  let u := k 2*G^2*Y^2
  let v := Y^4-z^4
  let A := tailA C l
  let B := crossA C b
  let H := innerA b R
  have A0 : 0≤A := by dsimp [A,tailA]; positivity
  have B0 : 0≤B := by dsimp [B,crossA]; positivity
  have H0 : 0≤H := by dsimp [H,innerA]; positivity
  have mq : Measurable q := (h.mG.pow_const 4).sub (h.mW.pow_const 4)
  have mu : Measurable u := (measurable_const.mul (h.mG.pow_const 2)).mul (h.mY.pow_const 2)
  have mv : Measurable v := (h.mY.pow_const 4).sub (h.mz.pow_const 4)
  have inner (y : ℝ) (hy : 0<y) (hR' : y<R) : Bound y q 0 := by
    have e : q =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [Ioo_mem_nhds hy hR'] with a ha
      simp only [q,Pi.sub_apply,Pi.pow_apply,h.localized a ha.1 ha.2,sub_self]
    exact ⟨(differentiableAt_const _).congr_of_eventuallyEq e,by simp [firstOrder,e.eq_of_nhds,e.deriv_eq]⟩
  have outer (y : ℝ) (hy : R≤y) : Bound y q (A/y^3) := by
    obtain ⟨g,w,d⟩ := h.exterior y hy
    apply (fourth_diff g w d).change
    dsimp [A,tailA]; apply le_of_eq; ring
  have cq : Control q (2*|c| *(A/(2*R^2))) (A/R^3) := by
    obtain ⟨_,i,s,_,_,_⟩ := two_zone_moment (f:=q) (D:=0) (A:=A) (B:=0) (by norm_num) A0
      (by norm_num) hR hr mq (fun y hy hh => by simpa using inner y hy hh) (fun y hy => by simpa using outer y hy)
    refine ⟨mq,i,by simpa using s,?_⟩
    intro y hy
    by_cases ll : y<R
    · exact (inner y hy ll).change (by positivity)
    · exact (outer y (le_of_not_gt ll)).change (div_le_div_of_nonneg_left A0 (pow_pos hR 3)
        (pow_le_pow_left₀ hR.le (le_of_not_gt ll) 3))
  have cu : Control u (2*|c| *B*U) B := by
    apply compact_control hU B0 mu
    · intro y hy hu
      obtain ⟨g,zz⟩ := h.cross y hy hu
      apply (((Bnat y 2).mul (g.pow 2)).mul (zz.pow 2)).change
      dsimp [decay,B,crossA]; apply le_of_eq
      field_simp [show 1+y≠0 by linarith]
    · intro y hy
      simp [u,h.radiationOff y hy]
  have cv : Control v (2*|c| *H*(8*R)) H := by
    apply compact_control (by positivity) H0 mv
    · intro y hy hu
      obtain ⟨yy,zz,d⟩ := h.correction y hy hu
      apply (fourth_diff yy zz d).change
      dsimp [H,innerA]; apply le_of_eq; ring
    · intro y hy
      simp [v,h.exteriorMatch y hy]
  have eq : referenceDensity W G Y-z^4=q+u+v := by
    have norm4 (t : ℂ) : ‖t‖^4=(t.re*t.re+t.im*t.im)^2 := by
      rw [show ‖t‖^4=(‖t‖^2)^2 by ring,Complex.sq_norm,Complex.normSq_apply]
    funext y
    simp only [referenceDensity,q,u,v,k,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,norm4,pair]
    ring
  have all := (cq.add cu).add cv
  dsimp only
  rw [eq]
  refine ⟨fun x hx => row_of_bounded_integrable hx all.meas all.int
    (fun y hy => (le_add_of_nonneg_right (abs_nonneg _)).trans (all.jet y hy).bound),all.int,?_,
      true_centered_gradient hr all.meas all.int (fun y hy => (all.jet y hy).smooth)
        (fun y hy => (all.jet y hy).bound)⟩
  exact all.center.trans_eq (by ring)

#print axioms true_reference_density
end HBL.TypeIIDynamicSelection.QuadraticReferenceDensity
