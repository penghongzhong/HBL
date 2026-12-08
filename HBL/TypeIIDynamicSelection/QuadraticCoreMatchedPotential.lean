import HBL.TypeIIDynamicSelection.QuadraticMixedMoment
import HBL.TypeIIDynamicSelection.QuadraticRealMoment
import HBL.TypeIIDynamicSelection.QuadraticStaticCore

/-! The real and imaginary estimates are assembled on one and the same
complex field with its central moment fixed by the reference field. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticCoreMatchedPotential
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticCentralPotential (centralMoment c)
open HBL.TypeIIDynamicSelection.QuadraticCenteredGradient
open HBL.TypeIIDynamicSelection.QuadraticCorePotential (decay)
open HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
open HBL.TypeIIDynamicSelection.QuadraticRealMoment
open HBL.TypeIIDynamicSelection.QuadraticMixedMoment
open HBL.TypeIIDynamicSelection.QuadraticStaticCore (series P₁ P₂)

def referenceDensity (W G Y : ℝ → ℝ) := (fun y => ‖pair G Y y‖^4)-W^4
def correction (χ X T w : ℝ → ℝ) (m : ℝ) := k m*χ*X+k (m^2)*χ*T+w
def realGrowth (C m R : ℝ) := |m|^3*(66*C^4)+19*C^4*|m| /R^3+10*C^4*m^2/R^2
def realMass (C m R : ℝ) := |m|^3*(66*C^4)*Real.log (1+R)+19*C^4*|m| /(2*R^2)+10*C^4*m^2/R
def mixedGrowth (C m b R : ℝ) := 6*C^2*|m| *b^2*(1+8*R)

/-- Inner matching and outer component bounds for the candidate. -/
structure Matching (W X T G J Y : ℝ → ℝ) (m b R C : ℝ) : Prop where
  mW : Measurable W
  mX : Measurable X
  mT : Measurable T
  mG : Measurable G
  mJ : Measurable J
  mY : Measurable Y
  matched : ∀ z, 0<z → z<R → G z = W z ∧ J z=m*X z+m^2*T z
  inner : ∀ z, 0<z → z<R → Bound z W (C*decay z) ∧ Bound z X C ∧ Bound z T C
  outer : ∀ z, R≤z → Bound z W (C/z) ∧ Bound z X C ∧ Bound z T (C*z) ∧
    Bound z G (C/z) ∧ Bound z J (C*|m|) ∧ Bound z J (C/z)
  innerComplex : ∀ z, 0<z → z≤8*R → Bound z G (C*decay z) ∧ Bound z J (C*|m|) ∧
    Bound z Y (b*(1+z))
  off : ∀ z, 8*R<z → J z=0

/-- The fixed reference and bubble coefficient integrals use the same radial kernel. -/
structure BaselineRows (W X T G Y : ℝ → ℝ) : Prop where
  rows : ∀ r, 0<r → rowIntegrable r (W^4) ∧ rowIntegrable r (referenceDensity W G Y) ∧
    rowIntegrable r (linearDensity W X) ∧ rowIntegrable r (quadraticDensity W X T)
  bubble : ∀ r, 0<r → radialHartreePotential (W^4) r=3*W r^2

/-- After subtracting the centered reference potential, both the actual central
error and the actual ordinary spatial derivative satisfy the two-region bounds.
The reference density uses exactly the same imaginary field as the corrected field. -/
theorem true_matched_potential (W X T G Y χ w : ℝ → ℝ) {b R C r : ℝ} (hC : 0≤C)
    (hR : 0<R) (hr : 0<r)
    (hm : |centralMoment (referenceDensity W G Y)| *(1+8*R)≤1)
    (h : Matching W X T G (correction χ X T w (centralMoment (referenceDensity W G Y))) Y
      (centralMoment (referenceDensity W G Y)) b R C)
    (base : BaselineRows W X T G Y) :
    let ref := referenceDensity W G Y
    let m := centralMoment ref
    let J := correction χ X T w m
    let v := pair (G+J) Y
    let V := radialHartreePotential (fun y => ‖v y‖^4)
    let E := V-series W X T m-(radialHartreePotential ref-k m)
    let E₀ := centralMoment (pure W X T G J m)+centralMoment (mixed G J Y)
    let M := gradConstant*(realGrowth C m R+mixedGrowth C m b R)
    |E₀| ≤ 2*|c| *(realMass C m R+mixedGrowth C m b R*(8*R)) ∧
    DifferentiableAt ℝ E r ∧ |E r-E₀| ≤ M*r ∧ |deriv E r| ≤ M := by
  dsimp only
  let ref := referenceDensity W G Y
  let m := centralMoment ref
  let J := correction χ X T w m
  let a := pure W X T G J m
  let d := mixed G J Y
  let v := pair (G+J) Y
  have small : |m| *(1+R)≤1 := by
    change |m| *(1+8*R)≤1 at hm
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith : 1+R≤1+8*R) (abs_nonneg _)) hm
  obtain ⟨ia,_,ca,da,pa,ga⟩ := true_real_moment W X T G J hC hR hr small
    h.mW h.mX h.mT h.mG h.mJ h.matched h.inner h.outer
  obtain ⟨id',_,cd,dd,pd,gd⟩ := true_mixed_moment G J Y hC (show 0<8*R by positivity) hr hm
    h.mG h.mJ h.mY h.innerComplex h.off
  change |centralMoment a| ≤ 2*|c| *realMass C m R at ca
  change |centralMoment d| ≤ 2*|c| *mixedGrowth C m b R*(8*R) at cd
  let E := radialHartreePotential (fun y => ‖v y‖^4)-series W X T m-(radialHartreePotential ref-k m)
  have eq : E =ᶠ[𝓝 r] radialHartreePotential a+radialHartreePotential d := by
    filter_upwards [Ioi_mem_nhds hr] with z hz
    obtain ⟨iw,ir,i1,i2⟩ := base.rows z hz
    obtain ⟨im1,em1⟩ := pot_scale i1 m
    obtain ⟨im2,em2⟩ := pot_scale i2 (m^2)
    obtain ⟨u0,e0⟩ := pot_add iw ir
    obtain ⟨u1,e1⟩ := pot_add u0 im1
    obtain ⟨u2,e2⟩ := pot_add u1 im2
    obtain ⟨u3,e3⟩ := pot_add u2 (ia z hz)
    have e4 := (pot_add u3 (id' z hz)).2
    have al : W^4+referenceDensity W G Y+k m*linearDensity W X+k (m^2)*quadraticDensity W X T+
        pure W X T G J m+mixed G J Y=fun y => ‖v y‖^4 := by
      funext y
      simp only [referenceDensity,QuadraticRealMoment.pure,mixed,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.mul_apply,k,v]
      ring
    rw [al,e3,e2,e1,e0,em1,em2,base.bubble z hz] at e4
    simp only [E,series,P₁,P₂,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.mul_apply,k,a,d,ref]
    linarith only [e4]
  refine ⟨?_,(da.add dd).congr_of_eventuallyEq eq,?_,?_⟩
  · linarith only [abs_add_le (centralMoment a) (centralMoment d),ca,cd]
  · change |E r-(centralMoment a+centralMoment d)| ≤ _
    rw [eq.eq_of_nhds]
    change |radialHartreePotential a r+radialHartreePotential d r-(centralMoment a+centralMoment d)| ≤ _
    rw [show radialHartreePotential a r+radialHartreePotential d r-(centralMoment a+centralMoment d)=
      (radialHartreePotential a r-centralMoment a)+(radialHartreePotential d r-centralMoment d) by ring]
    change |radialHartreePotential a r-centralMoment a| ≤ gradConstant*realGrowth C m R*r at pa
    change |radialHartreePotential d r-centralMoment d| ≤ gradConstant*mixedGrowth C m b R*r at pd
    linarith only [abs_add_le (radialHartreePotential a r-centralMoment a) (radialHartreePotential d r-centralMoment d),pa,pd]
  · change |deriv E r| ≤ _
    rw [eq.deriv_eq,deriv_add da dd]
    change |deriv (radialHartreePotential a) r| ≤ gradConstant*realGrowth C m R at ga
    change |deriv (radialHartreePotential d) r| ≤ gradConstant*mixedGrowth C m b R at gd
    linarith only [abs_add_le (deriv (radialHartreePotential a) r) (deriv (radialHartreePotential d) r),ga,gd]

#print axioms true_matched_potential
end HBL.TypeIIDynamicSelection.QuadraticCoreMatchedPotential
