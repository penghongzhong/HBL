import HBL.TypeIIDynamicSelection.QuadraticGalerkinHamiltonian
import HBL.TypeIIDynamicSelection.QuadraticGalerkinPhysicalMass
import HBL.TypeIIDynamicSelection.MovingHartreeWork
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The total physical mass of the error against a fixed represented
comparison profile evolves by an unprojected physical work pairing. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace HBL.TypeIIDynamicSelection.GalerkinMassErrorWork
open HBL.Modulation.Monopole TerminalMassRigidity QuadraticTypeII QuadraticGalerkinODE
open QuadraticGalerkinHartree QuadraticGalerkinFlow QuadraticGalerkinHamiltonian
open QuadraticGalerkinPhysicalMass RadialHartreePotentialEnergy MovingHartreeWork
variable {ι : Type*} [Fintype ι] (E : Frame ι)

def residualPair (v d : RayL2) : ℝ :=
  work (complexRadialHartreeNonlinearity (rayField v)) (rayField d)-⟪v,d⟫_ℝ

theorem model_add_state (x y : State ι) : model E (x+y)=model E x+model E y := by
  simp only [model,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem model_sub_state (x y : State ι) : model E (x-y)=model E x-model E y := by
  simp only [model,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem model_scale_state (x : State ι) (s : ℂ) : model E (s • x)=s • model E x := by
  simp only [model,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem kinetic_model (x : State ι) : kinetic E x=(1/2:ℝ)*‖model E x‖^2 := by
  rw [kinetic_ray,←real_inner_self_eq_norm_sq (x:=model E x),L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [model_ae E x] with r h
  rw [(hasDerivAt_massField E x r).deriv,h]

theorem laplace_pair (x d : State ι) :
    (∑ j, (star (d j)*lin E x j).re)= -⟪model E x,model E d⟫_ℝ := by
  let p := fun t : ℝ => x + t • d
  have p0 : p 0=x := by simp [p]
  have hd : HasDerivAt p d 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [p,Pi.add_apply,Pi.smul_apply,id_eq,one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const (d j)).const_add (x j)
  have a := kinetic_jac E hd
  rw [p0] at a
  have path (t : ℝ) : kinetic E (p t)=(1/2:ℝ)*‖model E x+(t:ℝ) • model E d‖^2 := by
    rw [kinetic_model,show model E (p t)=_ from model_add_state E x (t • d), RCLike.real_smul_eq_coe_smul (K:=ℂ), model_scale_state]
    rfl
  simp_rw [path] at a
  have h := (((hasDerivAt_id (0:ℝ)).smul_const (model E d)).const_add (model E x)).norm_sq
  have eq := a.unique (h.const_mul (1/2:ℝ))
  simp only [id_eq,zero_smul,add_zero,one_smul] at eq
  linarith

private theorem rotated_self (q : RayL2) : ⟪q,(-Complex.I) • q⟫_ℝ=0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_smul (-Complex.I) q] with r hr
  rw [hr]
  change ⟪q r,(-Complex.I) • q r⟫_ℝ=0
  rw [real_inner_eq_re_inner ℂ,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [←Complex.ofReal_pow]

private theorem field_sub_state (x a : State ι) (r : ℝ) : field E (x-a) r=field E x r-field E a r := by
  simp only [field,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem difference_work (x a d : State ι) :
    work (nonlinDiff (rayField (model E a)) (rayField (model E (x-a)))) (rayField (model E d)) =
      work (complexRadialHartreeNonlinearity (field E x)) (field E d) -
      work (complexRadialHartreeNonlinearity (field E a)) (field E d) := by
  simp only [rayField_model]
  unfold work nonlinDiff
  simp only [field_sub_state,add_sub_cancel]
  simp only [inner_sub_left,mul_sub]
  exact integral_sub (force_pair_integrable E x d) (force_pair_integrable E a d)

theorem frozen_mass_derivative {X : ℝ→State ι} {t : ℝ} (a : State ι)
    (hd : HasDerivAt X (rhs E (X t)) t) :
    let A := model E a
    let g := model E (X t-a)
    let d := (-Complex.I) • g
    HasDerivAt (fun s => mass (X s-a))
      (2*(residualPair A d + work (nonlinDiff (rayField A) (rayField g)) (rayField d))) t := by
  let x := X t
  let e := x-a
  let d : State ι := (-Complex.I) • e
  have ed : model E d=(-Complex.I) • model E e := model_scale_state E e _
  have phys (b : State ι) : work (complexRadialHartreeNonlinearity (field E b)) (field E d)=
      ∑ j, (star (d j)*nl E b j).re := force_work E b d
  have loc (j : ι) : ⟪e j,rhs E x j⟫_ℝ =
      (star (d j)*lin E x j).re+(star (d j)*nl E x j).re := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
    change (rhs E x j*star (e j)).re=_
    have rs : rhs E x j=Complex.I*(lin E x j+nl E x j) := by
      simp only [rhs,lin,nl,Complex.ofReal_add,mul_add,Finset.sum_add_distrib]
    rw [rs]
    change _ = (star ((-Complex.I)*e j)*_).re + (star ((-Complex.I)*e j)*_).re
    simp only [Complex.star_def,map_mul,map_neg,Complex.conj_I,neg_neg,←Complex.add_re]
    congr 1
    ring
  have heq : ⟪model E x,model E d⟫_ℝ=⟪model E a,model E d⟫_ℝ := by
    have clean := rotated_self (model E e)
    rw [←ed,show model E e=model E x-model E a from model_sub_state E x a,inner_sub_left] at clean
    linarith
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => ((hasDerivAt_pi.mp hd j).sub_const (a j)).norm_sq)
  apply h.congr_deriv
  change ∑ j, 2*⟪e j,rhs E x j⟫_ℝ = 2*(residualPair (model E a) ((-Complex.I) • model E e)+_)
  rw [←Finset.mul_sum]
  congr 1
  simp only [loc,Finset.sum_add_distrib]
  rw [←ed,difference_work E x a d,residualPair,rayField_model,rayField_model,phys,phys,laplace_pair,heq]
  ring

#print axioms frozen_mass_derivative
end HBL.TypeIIDynamicSelection.GalerkinMassErrorWork
