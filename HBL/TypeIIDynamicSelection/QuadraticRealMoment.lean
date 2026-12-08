import HBL.TypeIIDynamicSelection.QuadraticTwoZonePotential

/-! The real density remaining after the uncut Taylor coefficients is
integrated on both sides of the matching sphere. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticRealMoment
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticCentralPotential (centralMoment c)
open HBL.TypeIIDynamicSelection.QuadraticCenteredGradient
open HBL.TypeIIDynamicSelection.QuadraticCorePotential (decay)
open HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity (firstOrder)
open HBL.TypeIIDynamicSelection.QuadraticTwoZonePotential

def pure (W X T G J : ℝ → ℝ) (m : ℝ) :=
  (G+J)^4-G^4-k m*linearDensity W X-k (m^2)*quadraticDensity W X T

private theorem subB {f g : ℝ → ℝ} {r A B : ℝ} (hf : Bound r f A) (hg : Bound r g B) :
    Bound r (f-g) (A+B) := by
  refine ⟨hf.smooth.sub hg.smooth,?_⟩
  calc
    firstOrder (f-g) r ≤ firstOrder f r + firstOrder g r := by
      simp only [firstOrder,Pi.sub_apply,deriv_sub hf.smooth hg.smooth,mul_sub]
      linarith [abs_sub (f r) (g r),abs_sub (r*deriv f r) (r*deriv g r)]
    _ ≤ A+B := add_le_add hf.bound hg.bound

private theorem far_pure (W X T G J : ℝ → ℝ) {y C m : ℝ} (hy : 0<y)
    (w : Bound y W (C/y)) (x : Bound y X C) (t : Bound y T (C*y))
    (g : Bound y G (C/y)) (j : Bound y J (C*|m|)) (jj : Bound y J (C/y)) :
    Bound y (pure W X T G J m) (19*C^4*|m| /y^3+10*C^4*m^2/y^2) := by
  have e : (G+J)^4-G^4=J*(k 2*G+J)*((G+J)^2+G^2) := by
    funext z; simp [k]; ring
  have a := (j.mul (((Bnat y 2).mul g).add jj)).mul (((g.add jj).pow 2).add (g.pow 2))
  have l := ((Bconst y m).mul (((Bnat y 4).mul (w.pow 3)).mul x))
  have q := (Bconst y (m^2)).mul (((((Bnat y 4).mul (w.pow 3)).mul t)).add
      (((Bnat y 6).mul (w.pow 2)).mul (x.pow 2)))
  unfold pure; rw [e]
  apply (subB (subB a l) q).change
  push_cast
  rw [abs_sq]
  apply le_of_eq
  field_simp
  ring

/-- Separate geometric hypotheses concern the actual component fields, including their
matching to the static inner profile. No bound on the density residual is assumed. -/
theorem true_real_moment (W X T G J : ℝ → ℝ) {C m R r : ℝ} (hC : 0≤C)
    (hR : 0<R) (hr : 0<r) (hm : |m| *(1+R) ≤ 1)
    (mW : Measurable W) (mX : Measurable X) (mT : Measurable T)
    (mG : Measurable G) (mJ : Measurable J)
    (matchCore : ∀ z, 0<z → z<R → G z = W z ∧ J z = m*X z+m^2*T z)
    (inner : ∀ y, 0<y → y<R → Bound y W (C*decay y) ∧ Bound y X C ∧ Bound y T C)
    (outer : ∀ y, R≤y → Bound y W (C/y) ∧ Bound y X C ∧ Bound y T (C*y) ∧
      Bound y G (C/y) ∧ Bound y J (C*|m|) ∧ Bound y J (C/y)) :
    let D := |m|^3*(66*C^4)
    let A := 19*C^4*|m|
    let B := 10*C^4*m^2
    let f := pure W X T G J m
    let M := D+A/R^3+B/R^2
    (∀ z, 0<z → rowIntegrable z f) ∧ IntegrableOn f (Ioi 0) ∧ |centralMoment f| ≤ 2*|c| *(D*Real.log (1+R)+A/(2*R^2)+B/R) ∧
    DifferentiableAt ℝ (radialHartreePotential f) r ∧
    |radialHartreePotential f r-centralMoment f| ≤ gradConstant*M*r ∧
    |deriv (radialHartreePotential f) r| ≤ gradConstant*M := by
  dsimp only
  apply two_zone_moment (by positivity) (by positivity) (by positivity) hR hr
  · change Measurable (fun y => (G y+J y)^4-G y^4-m*(4*W y^3*X y)-
      m^2*(4*W y^3*T y+6*W y^2*X y^2))
    fun_prop
  · intro y hy h
    have e : pure W X T G J m =ᶠ[𝓝 y] remainder W X T m := by
      filter_upwards [Ioo_mem_nhds hy h] with z hz
      obtain ⟨eg,ej⟩ := matchCore z hz.1 hz.2
      simp only [pure,remainder,amplitude,k,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.mul_apply,eg,ej]
      ring
    have small : |m| ≤ decay y := by
      apply (le_div_iff₀ (by positivity : 0<1+y)).2
      nlinarith only [hm,mul_le_mul_of_nonneg_left h.le (abs_nonneg m)]
    obtain ⟨w,x,t⟩ := inner y hy h
    have b := taylor_bound W X T hy hC small w x t
    refine ⟨b.smooth.congr_of_eventuallyEq e,?_⟩
    simpa only [firstOrder,e.eq_of_nhds,e.deriv_eq] using b.bound
  · intro y hy
    obtain ⟨w,x,t,g,j,jj⟩ := outer y hy
    exact far_pure W X T G J (hR.trans_le hy) w x t g j jj

#print axioms true_real_moment
end HBL.TypeIIDynamicSelection.QuadraticRealMoment
