import HBL.TypeIIDynamicSelection.QuadraticGalerkinRelativeEnergy
import HBL.TypeIIDynamicSelection.QuadraticGalerkinODE
import Mathlib.Analysis.ODE.Gronwall

/-! Backward stability in the actual mass of the projected Hartree flow.
The real symmetric Laplace form cancels exactly. Only the nonlinear force
enters the local growth constant. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff Classical
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinMassStability
open QuadraticGalerkinHartree QuadraticGalerkinHamiltonian QuadraticGalerkinRelativeEnergy
variable {ι : Type*} [Fintype ι]
abbrev qmass (z : State ι) := QuadraticGalerkinODE.mass z
def nonlin (E : Frame ι) (z : State ι) := rotate (nl E z)

private theorem hermitian (B : ι → ι → ℝ) (sym : ∀ i j, B i j=B j i) (z : State ι) :
    work z (fun j => Complex.I*∑ i, z i*(B i j:ℂ))=0 := by
  let m (i j : ι) := ((z j).im*(z i).re-(z j).re*(z i).im)*B i j
  have h (j : ι) : (star (z j)*(Complex.I*∑ i,z i*(B i j:ℂ))).re=∑ i,m i j := by
    simp only [Finset.mul_sum,Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      m,mul_zero,sub_zero,zero_sub,neg_mul,one_mul,zero_mul,zero_add]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  unfold work
  simp_rw [h]
  have neg (i j : ι) : m i j= -m j i := by unfold m; rw [sym i j];ring
  have eq : (∑ j,∑ i, m i j)= -(∑ j,∑ i,m i j) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => neg i j))
  linarith

theorem linear_cancellation (E : Frame ι) (a z : State ι) :
    work (z-a) (rhs E z-rhs E a)=work (z-a) (nonlin E z-nonlin E a) := by
  have h : rhs E z-rhs E a=(fun j => Complex.I*∑ i, (z-a) i*(laplaceMatrix E i j : ℂ))+
        (nonlin E z-nonlin E a) := by
    ext j : 1
    simp only [rhs,nonlin,rotate,nl,Complex.ofReal_add,Pi.sub_apply,Pi.add_apply,
      mul_add,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  rw [h]
  have sum (u v w : State ι) : work u (v+w)=work u v+work u w := by
    simp only [work,Pi.add_apply,mul_add,Complex.add_re,Finset.sum_add_distrib]
  rw [sum,hermitian _ (laplace_symmetric E),zero_add]

private theorem qnonneg (v : State ι) : 0≤qmass v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
private theorem sup_sq_le (v : State ι) : ‖v‖^2≤qmass v := by
  have he : ‖v‖≤Real.sqrt (qmass v) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ j))
  simpa only [Real.sq_sqrt (qnonneg v)] using pow_le_pow_left₀ (norm_nonneg _) he 2
private theorem young (u v : State ι) : 2*|work u v|≤qmass u + qmass v := by
  calc
    _ ≤ 2*∑ j, |(star (u j)*v j).re| := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, 2*|(star (u j)*v j).re| := Finset.mul_sum _ _ _
    _ ≤ ∑ j, (‖u j‖^2 + ‖v j‖^2) := by
      apply Finset.sum_le_sum
      intro j _
      have hj := Complex.abs_re_le_norm (star (u j)*v j)
      rw [norm_mul,norm_star] at hj
      nlinarith [sq_nonneg (‖u j‖-‖v j‖)]
    _ = _ := Finset.sum_add_distrib

private theorem q_deriv {W : ℝ → State ι} {d : State ι} {t : ℝ} (h : HasDerivAt W d t) :
    HasDerivAt (fun s => qmass (W s)) (2*work (W t) d) t := by
  have each := hasDerivAt_pi.mp h
  apply (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (each j).norm_sq)).congr_deriv
  rw [work,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply,mul_comm (d j)]
  rfl

def massProduction (E : Frame ι) (a z d : State ι) :=
  2*(work (z-a) (nonlin E z-nonlin E a)-work (z-a) (d-rhs E a))

theorem error_mass_derivative (E : Frame ι) {A Z : ℝ → State ι} {d : State ι} {t : ℝ}
    (hz : HasDerivAt Z (rhs E (Z t)) t) (ha : HasDerivAt A d t) :
    HasDerivAt (fun s => qmass (Z s-A s)) (massProduction E (A t) (Z t) d) t := by
  apply (q_deriv (hz.sub ha)).congr_deriv
  have eq : rhs E (Z t)-d = (rhs E (Z t)-rhs E (A t))-(d-rhs E (A t)) := by abel
  rw [eq]
  have sub (u v w : State ι) : work u (v-w)=work u v-work u w := by
    simp only [work,Pi.sub_apply,mul_sub,Complex.sub_re,Finset.sum_sub_distrib]
  simp only [Pi.sub_apply,massProduction]
  rw [sub _ (rhs E (Z t)-rhs E (A t)),linear_cancellation]

private theorem smooth_nonlin (E : Frame ι) : ContDiff ℝ (⊤ : ℕ∞) (nonlin E) := by
  have sl : ContDiff ℝ (⊤ : ℕ∞) (lin E) := contDiff_pi.mpr (fun j =>
    ContDiff.sum (fun i _ => (contDiff_apply ℝ ℂ i).mul contDiff_const))
  have eq : nonlin E=fun z => rotate (flux E z-lin E z) := by
    ext z j : 2
    simp [nonlin,rotate,flux_eq,lin,nl]
  rw [eq]
  exact contDiff_pi.mpr (fun j => contDiff_const.mul ((contDiff_apply ℝ ℂ j).comp ((smooth_flux E).sub sl)))

set_option backward.isDefEq.respectTransparency false
/-- The finite ball Lipschitz bound uses only the nonlinear Hartree field. -/
theorem nonlinear_bound (E : Frame ι) (R : ℝ) : ∃ L : ℝ, 0≤L ∧ ∀ a z : State ι, ‖a‖≤R → ‖z‖≤R →
    |work (z-a) (nonlin E z-nonlin E a)| ≤ L*qmass (z-a) := by
  have ds := (smooth_nonlin E).fderiv_right (m:=(⊤:ℕ∞)) (by simp)
  obtain ⟨P,hP⟩ := (isCompact_closedBall (0:State ι) R).exists_bound_of_continuousOn
    (f:=fderiv ℝ (nonlin E)) ds.continuous.continuousOn
  let B := max 0 P
  let N : ℝ := Fintype.card ι
  have b0 : 0≤B := le_max_left _ _
  have n0 : 0≤N := Nat.cast_nonneg _
  refine ⟨N*B,mul_nonneg n0 b0,?_⟩
  intro a z ha hz
  have lip : ‖nonlin E z-nonlin E a‖≤B*‖z-a‖ :=
    (convex_closedBall (0:State ι) R).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (smooth_nonlin E).differentiable (by simp) x) (fun x hx => (hP x hx).trans (le_max_right _ _))
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using ha)
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  have wb (u v : State ι) : |work u v|≤N*‖u‖*‖v‖ := by
    calc
      _ ≤ ∑ j, |(star (u j)*v j).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, ‖u‖*‖v‖ := Finset.sum_le_sum (fun j _ => (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul,norm_star]; gcongr <;> exact norm_le_pi_norm _ _))
      _ = _ := by simp [N,mul_assoc]
  calc
    _ ≤ N*‖z-a‖*‖nonlin E z-nonlin E a‖ := wb _ _
    _ ≤ N*‖z-a‖*(B*‖z-a‖) := mul_le_mul_of_nonneg_left lip (by positivity)
    _ = N*B*‖z-a‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sup_sq_le _) (mul_nonneg n0 b0)

/-- Backward mass propagation with an arbitrary admissible estimate on the
nonlinear work. The error itself need not be bounded in advance. -/
theorem backward_from_nonlinear_work (E : Frame ι) {Z A d : ℝ → State ι} {a b L D : ℝ}
    (hab : a≤b)
    (curve : ∀ t∈Icc a b, HasDerivAt Z (rhs E (Z t)) t ∧ HasDerivAt A (d t) t)
    (nlb : ∀ t∈Icc a b, |work (Z t-A t) (nonlin E (Z t)-nonlin E (A t))|≤L*qmass (Z t-A t))
    (res : ∀ t∈Icc a b, qmass (d t-rhs E (A t))≤D) :
    qmass (Z a-A a) ≤ gronwallBound (qmass (Z b-A b)) (2*L+1) D (b-a) := by
  let g := fun s => qmass (Z (b-s)-A (b-s))
  let p := fun s => -massProduction E (A (b-s)) (Z (b-s)) (d (b-s))
  have inside (s : ℝ) (hs : s∈Icc 0 (b-a)) : b-s∈Icc a b := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have dh (s : ℝ) (hs : s∈Icc 0 (b-a)) : HasDerivAt g (p s) s := by
    obtain ⟨hz,ha⟩ := curve (b-s) (inside s hs)
    have re : HasDerivAt (fun u : ℝ => b-u) (-1) s := (hasDerivAt_id s).const_sub b
    simpa [g,p,Function.comp_def] using (error_mass_derivative E hz ha).comp s re
  have bp (s : ℝ) (hs : s∈Ico 0 (b-a)) : ‖p s‖≤(2*L+1)*‖g s‖+D := by
    let t := b-s
    let e := Z t-A t
    let r := d t-rhs E (A t)
    let n := nonlin E (Z t)-nonlin E (A t)
    have ht := inside s (Ico_subset_Icc_self hs)
    have h1 : |work e n|≤L*qmass e := nlb t ht
    have h2 := young e r
    have h3 : qmass r≤D := res t ht
    have tri : |work e n-work e r|≤|work e n|+|work e r| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (work e n) (-work e r)
    change ‖-(2*(work e n-work e r))‖≤(2*L+1)*‖qmass e‖+D
    rw [norm_neg,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),Real.norm_of_nonneg (qnonneg e)]
    linarith
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (show ContinuousOn g (Icc 0 (b-a)) from fun s hs => (dh s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dh s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (show ‖g 0‖≤qmass (Z b-A b) by simp [g,Real.norm_of_nonneg (qnonneg _)]) bp (b-a)
    (right_mem_Icc.mpr (sub_nonneg.mpr hab))
  simpa only [g,sub_zero,sub_sub_cancel,Real.norm_of_nonneg (qnonneg _)] using H

/-- A single constant for the ball works for every terminal time, data, and
comparison curve. The only smallness input can be the ODE residual. -/
theorem backward_mass_bound (E : Frame ι) (R : ℝ) : ∃ L : ℝ, 0≤L ∧
    ∀ (Z A d : ℝ → State ι) (a b D : ℝ), a≤b →
    (∀ t∈Icc a b, HasDerivAt Z (rhs E (Z t)) t ∧ HasDerivAt A (d t) t ∧
      ‖A t‖≤R ∧ ‖Z t‖≤R ∧ qmass (d t-rhs E (A t))≤D) →
    qmass (Z a-A a) ≤ gronwallBound (qmass (Z b-A b)) (2*L+1) D (b-a) := by
  obtain ⟨L,hL,cb⟩ := nonlinear_bound E R
  refine ⟨L,hL,?_⟩
  intro Z A d a b D hab h
  apply backward_from_nonlinear_work E hab
  · exact fun t ht => ⟨(h t ht).1,(h t ht).2.1⟩
  · exact fun t ht => cb _ _ (h t ht).2.2.1 (h t ht).2.2.2.1
  · exact fun t ht => (h t ht).2.2.2.2

/-- The comparison data alone produce a global exact finite-dimensional
orbit through the terminal vector and a backward error bound. No hypothesis
on an unknown exact orbit is present. -/
theorem exists_terminal_shadow (E : Frame ι) {R : ℝ} (hR : 0≤R) : ∃ L : ℝ, 0≤L ∧
    ∀ (A d : ℝ → State ι) (x : State ι) (a b D : ℝ), qmass x≤R^2 →
    (∀ s∈Icc a b, HasDerivAt A (d s) s ∧ ‖A s‖≤R ∧ qmass (d s-rhs E (A s))≤D) →
    ∃ Z : ℝ → State ι, Z b=x ∧
      (∀ s, HasDerivAt Z (rhs E (Z s)) s ∧ qmass (Z s)=qmass x) ∧
      ∀ t∈Icc a b, qmass (Z t-A t) ≤ gronwallBound (qmass (x-A b)) (2*L+1) D (b-t) := by
  obtain ⟨L,hL,cb⟩ := backward_mass_bound E R
  refine ⟨L,hL,?_⟩
  intro A d x a b D hx hc
  obtain ⟨Z,terminal,hz⟩ := QuadraticGalerkinODE.global_trajectory ((smooth_rhs E).of_le (by simp))
    (mass_tangent E) b x
  refine ⟨Z,terminal,hz,?_⟩
  intro t ht
  have fb (s : ℝ) : ‖Z s‖≤R := le_of_sq_le_sq (((sup_sq_le (Z s)).trans_eq (hz s).2).trans hx) hR
  have est := cb Z A d t b D ht.2 (fun s hs => by
    obtain ⟨hd,ha,hres⟩ := hc s ⟨ht.1.trans hs.1,hs.2⟩
    exact ⟨(hz s).1,hd,ha,fb s,hres⟩)
  simpa only [terminal] using est

#print axioms exists_terminal_shadow
#print axioms backward_mass_bound
#print axioms error_mass_derivative
#print axioms nonlinear_bound
end HBL.TypeIIDynamicSelection.QuadraticGalerkinMassStability
