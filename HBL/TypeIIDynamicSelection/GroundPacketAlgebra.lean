import HBL.TypeIIDynamicSelection.BoundedTerminalPacket

/-! A fixed compact imaginary direction changes the boundary current while
leaving the field value at the crossing unchanged. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GroundPacketAlgebra
open DynamicMassRadius QuadraticGalerkinTests QuadraticGalerkinEnergyDensity
open QuadraticGalerkinVanishingMass BoundedTerminalPacket

theorem exists_tangent : ∃ (g : ℝ→ℝ) (_ : Test g), g 1=0 ∧ deriv g 1=1 := by
  let χ : ContDiffBump (1:ℝ) := ⟨1/16,1/8,by norm_num,by norm_num⟩
  let g (x : ℝ) := (x-1)*χ x
  have ht : Test χ := by
    refine ⟨χ.contDiff,χ.hasCompactSupport,?_⟩
    intro x hx
    rw [χ.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
    change -(1/8:ℝ) ≤ x-1 ∧ x-1 ≤ 1/8 at hx
    exact show 0<x by linarith [hx.1]
  have gv : Test g := ⟨(contDiff_id.sub contDiff_const).mul ht.1,ht.2.1.mul_left,
    tsupport_mul_subset_right.trans ht.2.2⟩
  have one : χ 1=1 := χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_self]; exact χ.rIn_pos.le)
  refine ⟨g,gv,by simp [g],?_⟩
  apply HasDerivAt.deriv
  have d := ((hasDerivAt_id (1:ℝ)).sub_const 1).mul (ht.1.differentiable (by simp) 1).hasDerivAt
  rw [show g = (fun x:ℝ => x-1)*(χ : ℝ→ℝ) from funext fun _ => rfl]
  simpa only [id_eq,sub_self,one,mul_zero,zero_mul,one_mul,add_zero] using d

def component (l s : ℝ) (f : ℝ→ℝ) := scaled l⁻¹ (multTest s f)

theorem component_test {l : ℝ} (hl : 0<l) (s : ℝ) {f : ℝ→ℝ} (hf : Test f) : Test (component l s f) :=
  scaled_test (inv_pos.mpr hl) (mult_test s hf)

theorem component_eq (l s : ℝ) (f : ℝ→ℝ) (r : ℝ) : component l s f r=√l*(s*f (r/l)) := by
  simp only [component,scaled,multTest,Real.sqrt_inv,inv_inv,div_eq_inv_mul]

private theorem density (l s b : ℝ) (f g : ℝ→ℝ) (hl : 0<l) (x : ℝ) :
    ‖modelPair (component l s f) (component l (s*b) g) x‖^2 =
      l*s^2*((f (x/l))^2+b^2*(g (x/l))^2) := by
  simp only [modelPair,component_eq,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  nlinarith only [congrArg (fun t : ℝ => t*(s*f (x/l))^2) (Real.sq_sqrt hl.le),
    congrArg (fun t : ℝ => t*((s*b)*g (x/l))^2) (Real.sq_sqrt hl.le)]

/-- Exact physical mass, transverse derivative and spatial current at scale l. -/
theorem packet_laws {l : ℝ} (hl : 0<l) (s b K : ℝ) {f g : ℝ→ℝ} (hf : Test f) (hg : Test g)
    (gz : g 1=0) (gd : deriv g 1=1) :
    let F := modelPair (component l s f) (component l (s*b) g)
    massInside (fun _ => F) 0 l=l^2*s^2*((∫ x in (0:ℝ)..1, (f x)^2)+b^2*(∫ x in (0:ℝ)..1,(g x)^2)) ∧
    transverse K (fun _ => F) 0 l=l*(2*K-s^2*(f 1)^2) ∧
    current (fun _ => F) 0 l=s^2*f 1*b := by
  let p := component l s f
  let q := component l (s*b) g
  let F := modelPair p q
  have mass : massInside (fun _ => F) 0 l = l^2*s^2*((∫ x in (0:ℝ)..1,(f x)^2)+b^2*(∫ x in (0:ℝ)..1,(g x)^2)) := by
    change (∫ x in (0:ℝ)..l, ‖modelPair (component l s f) (component l (s*b) g) x‖^2)=
      l^2*s^2*((∫ x in (0:ℝ)..1, (f x)^2)+b^2*(∫ x in (0:ℝ)..1,(g x)^2))
    simp only [density _ _ _ _ _ hl,intervalIntegral.integral_const_mul]
    let h (x : ℝ) := (f x)^2+b^2*(g x)^2
    change (l*s^2)*(∫ x in (0:ℝ)..l, h (x/l))=_
    simp only [div_eq_inv_mul]
    rw [intervalIntegral.integral_comp_mul_left _ (inv_ne_zero hl.ne')]
    simp only [mul_zero,inv_mul_cancel₀ hl.ne',inv_inv,smul_eq_mul,h]
    have i₁ : IntervalIntegrable (fun x => (f x)^2) volume 0 1 := (hf.1.continuous.pow 2).intervalIntegrable _ _
    have i₂ : IntervalIntegrable (fun x => b^2*(g x)^2) volume 0 1 := (continuous_const.mul (hg.1.continuous.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i₁ i₂,intervalIntegral.integral_const_mul]
    ring
  have den : transverse K (fun _ => F) 0 l=l*(2*K-s^2*(f 1)^2) := by
    unfold transverse
    rw [show ‖F l‖^2=_ from density _ _ _ _ _ hl l]
    simp only [div_self hl.ne',gz,zero_pow (by decide : 2≠0),mul_zero,add_zero]
    ring
  have pq : p l=√l*(s*f 1) := by rw [show p l=_ from component_eq l s f l,div_self hl.ne']
  have qz : q l=0 := by rw [show q l=_ from component_eq l (s*b) g l,div_self hl.ne',gz,mul_zero,mul_zero]
  have aq : deriv q l=√l*(s*b)*(1/l) := by
    have dt : HasDerivAt (fun x : ℝ => x/l) (1/l) l := (hasDerivAt_id l).div_const l
    have dv : HasDerivAt (fun x : ℝ => g (x/l)) (1*(1/l)) l := (show HasDerivAt g 1 (l/l) by
      rw [div_self hl.ne']; exact (hg.1.differentiable (by simp) 1).hasDerivAt.congr_deriv gd).comp (h:=fun x : ℝ => x/l) l dt
    have dex := (dv.const_mul (s*b)).const_mul (√l)
    rw [show q=(fun x : ℝ => √l*((s*b)*g (x/l))) from funext fun x => component_eq _ _ _ x]
    rw [dex.deriv]
    ring
  have hp := (component_test hl s hf).1
  have hq := (component_test hl (s*b) hg).1
  have der : deriv F l=((deriv p l:ℝ):ℂ)+((deriv q l:ℝ):ℂ)*Complex.I :=
    ((hp.differentiable (by simp) l).hasDerivAt.ofReal_comp.add
      ((hq.differentiable (by simp) l).hasDerivAt.ofReal_comp.mul_const Complex.I)).deriv
  refine ⟨mass,den,?_⟩
  change (star (modelPair p q l)*deriv F l).im=_
  rw [der,aq]
  simp only [modelPair,pq,qz,Complex.ofReal_zero,zero_mul,add_zero,Complex.star_def,
    Complex.conj_ofReal,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
    Complex.I_im,Complex.I_re,mul_one,zero_add]
  field_simp [hl.ne']
  nlinarith only [congrArg (fun t : ℝ => t*s^2*f 1*b) (Real.sq_sqrt hl.le)]

#print axioms exists_tangent
#print axioms packet_laws
end HBL.TypeIIDynamicSelection.GroundPacketAlgebra
