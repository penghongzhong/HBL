import HBL.TypeIIDynamicSelection.QuadraticGalerkinHamiltonian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The Hessian terms in the relative physical Hamiltonian cancel for an
exact Galerkin trajectory and a differentiable comparison curve. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace ContDiff Classical
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinRelativeEnergy
open QuadraticGalerkinHartree QuadraticGalerkinHamiltonian RadialHartreePotentialEnergy
variable {ι : Type*} [Fintype ι]
abbrev State (ι : Type*) := ι → ℂ
def work (v w : State ι) := ∑ j, (star (v j)*w j).re
def flux (E : Frame ι) (z : State ι) : State ι := fun j => (-Complex.I)*rhs E z j
variable (E : Frame ι)

theorem flux_eq (z : State ι) (j : ι) :
    flux E z j=(∑ i, z i*(laplaceMatrix E i j:ℂ))+(∑ i, z i*(nonlinearMatrix E z i j:ℂ)) := by
  simp only [flux,rhs,←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,Complex.ofReal_add,mul_add,Finset.sum_add_distrib]

theorem smooth_flux : ContDiff ℝ (⊤ : ℕ∞) (flux E) := by
  exact contDiff_pi.mpr (fun j => contDiff_const.mul ((contDiff_apply ℝ ℂ j).comp (smooth_rhs E)))

theorem work_chain {Z d : ℝ → State ι} {t : ℝ} {J : Set ℝ} (hj : J ∈ 𝓝 t)
    (hd : ∀ s∈J, HasDerivAt Z (d s) s) (hc : ContinuousAt d t) :
    HasDerivAt (fun s => energy E (Z s)) (-work (d t) (flux E (Z t))) t := by
  simpa only [work,flux_eq,lin,nl] using energy_jac E hj hd hc

private theorem row_scale (x : ℝ) (z : State ι) (r : ℝ) :
    field E (x • z) r=(x:ℂ)*field E z r := by
  simp only [field,Pi.smul_apply,Complex.real_smul,Finset.mul_sum,mul_assoc]

private theorem kinetic_scale (x : ℝ) (z : State ι) :
    kinetic E (x • z)=x^2*kinetic E z := by
  simp only [kinetic_physical,Pi.smul_apply,Complex.real_smul,Finset.mul_sum,Complex.star_def,
    map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_mul,add_zero]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

private theorem potential_scale (x : ℝ) (z : State ι) :
    potentialEnergy (field E (x • z))=x^8*potentialEnergy (field E z) := by
  have h (p : ℝ × ℝ) :
      kernel p*‖field E (x • z) p.1‖^4*‖field E (x • z) p.2‖^4=
      x^8*(kernel p*‖field E z p.1‖^4*‖field E z p.2‖^4) := by
    simp only [row_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      (show Even 4 by decide).pow_abs]
    ring
  simp only [potentialEnergy,h,integral_const_mul]
  ring

theorem energy_polynomial (z : State ι) :
    energy E z=(3/4:ℝ)*kinetic E z-(1/8:ℝ)*work z (flux E z) := by
  let f := fun t : ℝ => t^2*kinetic E z+t^8*potentialEnergy (field E z)
  have hf (t : ℝ) : energy E (t • z)=f t := by rw [energy,kinetic_scale,potential_scale]
  have line (s : ℝ) : HasDerivAt (fun t : ℝ => t • z) z s := by
    simpa using (hasDerivAt_id s).smul_const z
  have hd := work_chain E (J:=univ) (t:=(1:ℝ)) univ_mem (fun s _ => line s) continuousAt_const
  simp only [one_smul,hf] at hd
  have h2 := ((hasDerivAt_id (1:ℝ)).pow 2).mul_const (kinetic E z)
  have h8 := ((hasDerivAt_id (1:ℝ)).pow 8).mul_const (potentialEnergy (field E z))
  have eq := hd.unique (h2.add h8)
  norm_num at eq
  unfold energy
  linarith

theorem smooth_energy : ContDiff ℝ (⊤ : ℕ∞) (energy E) := by
  have he : energy E=fun z => (3/4:ℝ)*kinetic E z-(1/8:ℝ)*work z (flux E z) := funext (energy_polynomial E)
  rw [he]
  have cross (j : ι) (F : State ι → ℂ) (h : ContDiff ℝ (⊤ : ℕ∞) F) :
      ContDiff ℝ (⊤ : ℕ∞) (fun z : State ι => (star (z j)*F z).re) :=
    Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ j)).mul h)
  have hk : ContDiff ℝ (⊤ : ℕ∞) (kinetic E) := by
    rw [show kinetic E=fun z => -(1/2:ℝ)*∑ j, ∑ i, (star (z j)*z i).re*laplaceMatrix E i j from funext (kinetic_physical E)]
    exact contDiff_const.mul (ContDiff.sum (fun j _ => ContDiff.sum (fun i _ =>
      (cross j _ (contDiff_apply ℝ ℂ i)).mul contDiff_const)))
  exact (contDiff_const.mul hk).sub (contDiff_const.mul (ContDiff.sum (fun j _ =>
    cross j _ ((contDiff_apply ℝ ℂ j).comp (smooth_flux E)))))

private theorem work_deriv {u v : ℝ → State ι} {u' v' : State ι} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t => work (u t) (v t)) (work u' (v s)+work (u s) v') s := by
  have h (j : ι) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_pi.mp hu j).star.mul (hasDerivAt_pi.mp hv j))
  apply (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => h j)).congr_deriv
  simp only [work,Complex.reCLM_apply,Complex.add_re,Finset.sum_add_distrib]

private theorem line_deriv (a v : State ι) (s : ℝ) :
    HasDerivAt (fun t : ℝ => a+t • v) v s := by
  simpa only [id_eq,one_smul] using ((hasDerivAt_id s).smul_const v).const_add a

theorem gradient_identity (a v : State ι) : fderiv ℝ (energy E) a v = -work v (flux E a) := by
  have h1 := ((smooth_energy E).differentiable (by simp) (a+(0:ℝ) • v)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt 0 (show HasDerivAt (fun t : ℝ => a+t • v) v 0 from line_deriv a v 0)
  have h3 := work_chain E (J:=univ) (t:=(0:ℝ)) univ_mem (fun s _ => line_deriv a v s) continuousAt_const
  simp only [zero_smul,add_zero] at h3
  simpa only [zero_smul,add_zero] using h2.unique h3

theorem hessian_symmetric (a v w : State ι) :
    work w (fderiv ℝ (flux E) a v)=work v (fderiv ℝ (flux E) a w) := by
  have h (b c : State ι) : (fderiv ℝ (fderiv ℝ (energy E)) a b) c =
      -work c (fderiv ℝ (flux E) a b) := by
    have l := line_deriv a b 0
    have lin := (smooth_energy E).fderiv_right (m:=1) (by simp)
    have h1 := (lin.differentiable (by norm_num) (a+(0:ℝ) • b)).hasFDerivAt.comp_hasDerivAt 0 l
    have h2 := h1.clm_apply (hasDerivAt_const (0:ℝ) c)
    have h3 := ((smooth_flux E).differentiable (by simp) (a+(0:ℝ) • b)).hasFDerivAt.comp_hasDerivAt 0 l
    have h4 := (work_deriv (hasDerivAt_const (0:ℝ) c) h3).neg
    simp only [zero_smul,add_zero,map_zero,add_zero,Function.comp_apply] at h2 h4
    simp only [gradient_identity] at h2
    simpa [work] using h2.unique h4
  have eq := (smooth_energy E).contDiffAt.isSymmSndFDerivAt (x:=a) (by simp) v w
  rw [h,h] at eq
  linarith

def rotate (z : State ι) : State ι := fun j => Complex.I*z j
def remainder (a z : State ι) := flux E z-flux E a-fderiv ℝ (flux E) a (z-a)
def relative (a z : State ι) := energy E z-energy E a+work (z-a) (flux E a)
def production (a z d : State ι) := -work (remainder E a z) (rhs E a)+
    work (z-a) (fderiv ℝ (flux E) a (d-rhs E a))

private theorem work_sub_left (u v w : State ι) : work (u-v) w=work u w-work v w := by
  simp only [work,Pi.sub_apply,star_sub,sub_mul,Complex.sub_re,Finset.sum_sub_distrib]
private theorem work_sub_right (u v w : State ι) : work u (v-w)=work u v-work u w := by
  simp only [work,Pi.sub_apply,mul_sub,Complex.sub_re,Finset.sum_sub_distrib]
private theorem work_symm (u v : State ι) : work u v=work v u := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring
private theorem work_rotate (u v : State ι) : work (rotate u) v = -work u (rotate v) := by
  unfold work
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rotate,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.conj_re,Complex.conj_im]
  ring
private theorem rhs_flux (z : State ι) : rotate (flux E z)=rhs E z := by
  ext j : 1
  simp only [rotate,flux,←mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]

/-- The relative energy derivative has just a quadratic Taylor remainder
and the residual of the comparison curve. Only the derivative at this
time is required. -/
theorem relative_derivative {Z A : ℝ → State ι} {s : ℝ} {d : State ι}
    (hz : HasDerivAt Z (rhs E (Z s)) s) (ha : HasDerivAt A d s) :
    HasDerivAt (fun t => relative E (A t) (Z t)) (production E (A s) (Z s) d) s := by
  have hZ := ((smooth_energy E).differentiable (by simp) (Z s)).hasFDerivAt.comp_hasDerivAt s hz
  have hA := ((smooth_energy E).differentiable (by simp) (A s)).hasFDerivAt.comp_hasDerivAt s ha
  have hF := ((smooth_flux E).differentiable (by simp) (A s)).hasFDerivAt.comp_hasDerivAt s ha
  have h := (hZ.sub hA).add (work_deriv (hz.sub ha) hF)
  apply h.congr_deriv
  have rot (z : State ι) (a : State ι) : work (rhs E z) (flux E a) = -work (flux E z) (rhs E a) := by
    rw [← rhs_flux E z,work_rotate,rhs_flux]
  have vanish (z : State ι) : work (flux E z) (rhs E z)=0 := by
    have e := rot z z
    rw [work_symm (rhs E z)] at e
    linarith
  simp only [Function.comp_apply,Pi.sub_apply,gradient_identity,production,remainder,map_sub,work_sub_left,work_sub_right,
    rot,vanish]
  have sym (v : State ι) : work (fderiv ℝ (flux E) (A s) v) (rhs E (A s))=
      work v (fderiv ℝ (flux E) (A s) (rhs E (A s))) := by
    rw [work_symm,hessian_symmetric]
  simp only [sym]
  ring

private theorem abs_work_le (u v : State ι) : |work u v| ≤ Fintype.card ι*‖u‖*‖v‖ := by
  calc
    |work u v| ≤ ∑ j, |(star (u j)*v j).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, ‖u‖*‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ‖star (u j)*v j‖ := Complex.abs_re_le_norm _
        _ = ‖u j‖*‖v j‖ := by rw [norm_mul,norm_star]
        _ ≤ ‖u‖*‖v‖ := mul_le_mul (norm_le_pi_norm u j) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

set_option backward.isDefEq.respectTransparency false

/-- On every fixed coefficient ball, the true seventh-degree flux has a
quadratic remainder. The bound is constructed from its Hessian on the ball. -/
theorem remainder_bound (R : ℝ) : ∃ B : ℝ, 0≤B ∧ ∀ a z : State ι, ‖a‖≤R → ‖z‖≤R →
    ‖remainder E a z‖ ≤ B*‖z-a‖^2 := by
  let D := fderiv ℝ (flux E)
  have ds : ContDiff ℝ (⊤ : ℕ∞) D := (smooth_flux E).fderiv_right (by simp)
  have cs : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ D) := ds.fderiv_right (by simp)
  let U := Metric.closedBall (0 : State ι) R
  obtain ⟨B,bd⟩ := (isCompact_closedBall (0 : State ι) R).exists_bound_of_continuousOn (f:=fderiv ℝ D) cs.continuous.continuousOn
  let C := max B 0
  have cp : 0≤C := le_max_right _ _
  have lip (x y : State ι) (hx : x∈U) (hy : y∈U) : ‖D y-D x‖≤C*‖y-x‖ :=
    (convex_closedBall (0:State ι) R).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => ds.differentiable (by simp) u) (fun u hu => (bd u hu).trans (le_max_left _ _)) hx hy
  refine ⟨C,cp,?_⟩
  intro a z ha hz
  have haU : a∈U := by simpa [U,Metric.mem_closedBall,dist_zero_right] using ha
  have hzU : z∈U := by simpa [U,Metric.mem_closedBall,dist_zero_right] using hz
  let V := U ∩ Metric.closedBall a ‖z-a‖
  have haV : a∈V := ⟨haU,by simp⟩
  have hzV : z∈V := ⟨hzU,by simp [Metric.mem_closedBall,dist_eq_norm]⟩
  have cv : Convex ℝ V := (convex_closedBall (0:State ι) R).inter (convex_closedBall a _)
  have rem := cv.norm_image_sub_le_of_norm_fderiv_le' (φ:=D a)
    (fun x _ => (smooth_flux E).differentiable (by simp) x)
    (fun x hx => (lip a x haU hx.1).trans (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx.2) cp))
    haV hzV
  simpa only [remainder,D,pow_two,mul_assoc] using rem

/-- The relative energy production is quadratic in the error plus the product
of the error and the ODE residual of the comparison curve. -/
theorem production_bound (R : ℝ) : ∃ C : ℝ, 0≤C ∧ ∀ a z d : State ι, ‖a‖≤R → ‖z‖≤R →
    |production E a z d| ≤ C*(‖z-a‖^2 + ‖z-a‖*‖d-rhs E a‖) := by
  obtain ⟨B,hB,hr⟩ := remainder_bound E R
  let U := Metric.closedBall (0 : State ι) R
  have cs : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (flux E)) := (smooth_flux E).fderiv_right (by simp)
  obtain ⟨P,hP⟩ := (isCompact_closedBall (0:State ι) R).exists_bound_of_continuousOn
    (smooth_rhs E).continuous.continuousOn
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:State ι) R).exists_bound_of_continuousOn (f:=fderiv ℝ (flux E)) cs.continuous.continuousOn
  let N : ℝ := Fintype.card ι
  let C := max 0 (max (N*B*P) (N*L))
  have c1 : N*B*P≤C := (le_max_left _ _).trans (le_max_right _ _)
  have c2 : N*L≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro a z d ha hz
  have haU : a∈U := by simpa [U,Metric.mem_closedBall,dist_zero_right] using ha
  have a1 : |work (remainder E a z) (rhs E a)| ≤ C*‖z-a‖^2 := by
    calc
      _ ≤ N*‖remainder E a z‖*‖rhs E a‖ := abs_work_le _ _
      _ ≤ N*(B*‖z-a‖^2)*P := by
        gcongr
        · exact hr a z ha hz
        · exact hP a haU
      _ = (N*B*P)*‖z-a‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c1 (sq_nonneg _)
  have a2 : |work (z-a) (fderiv ℝ (flux E) a (d-rhs E a))| ≤ C*(‖z-a‖*‖d-rhs E a‖) := by
    calc
      _ ≤ N*‖z-a‖*‖fderiv ℝ (flux E) a (d-rhs E a)‖ := abs_work_le _ _
      _ ≤ N*‖z-a‖*(L*‖d-rhs E a‖) := by
        gcongr
        exact ((fderiv ℝ (flux E) a).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hL a haU) (norm_nonneg _))
      _ = (N*L)*(‖z-a‖*‖d-rhs E a‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c2 (by positivity)
  calc
    _ ≤ |work (remainder E a z) (rhs E a)|+|work (z-a) (fderiv ℝ (flux E) a (d-rhs E a))| := by
      simpa only [production,abs_neg] using abs_add_le (-work (remainder E a z) (rhs E a))
        (work (z-a) (fderiv ℝ (flux E) a (d-rhs E a)))
    _ ≤ _ := by rw [mul_add]; exact add_le_add a1 a2

/-- A backward estimate for the physical relative energy on a finite window,
with no initial smallness or sign condition on the focusing Hamiltonian. -/
theorem backward_relative_bound (R : ℝ) : ∃ C : ℝ, 0≤C ∧
    ∀ (Z A d : ℝ → State ι) (t b U D : ℝ), t≤b → 0≤U → 0≤D →
    (∀ s∈Icc t b, HasDerivAt Z (rhs E (Z s)) s ∧ HasDerivAt A (d s) s ∧
      ‖A s‖≤R ∧ ‖Z s‖≤R ∧ ‖Z s-A s‖≤U ∧ ‖d s-rhs E (A s)‖≤D) →
    |relative E (A t) (Z t)-relative E (A b) (Z b)| ≤ C*(U^2 + U*D)*(b-t) := by
  obtain ⟨C,hC,h⟩ := production_bound E R
  refine ⟨C,hC,?_⟩
  intro Z A d t b U D htb hU hD box
  let f := fun s => relative E (A s) (Z s)
  let p := fun s => production E (A s) (Z s) (d s)
  have hd (s : ℝ) (hs : s∈Icc t b) : HasDerivAt f (p s) s :=
    relative_derivative E (box s hs).1 (box s hs).2.1
  have bd (s : ℝ) (hs : s∈Ico t b) : ‖p s‖≤C*(U^2+U*D) := by
    obtain ⟨_,_,ha,hz,he,hr⟩ := box s (Ico_subset_Icc_self hs)
    rw [Real.norm_eq_abs]
    exact (h _ _ _ ha hz).trans (by gcongr)
  have out := norm_image_sub_le_of_norm_deriv_le_segment' (fun s hs => (hd s hs).hasDerivWithinAt) bd
    b (right_mem_Icc.mpr htb)
  simpa only [f,Real.norm_eq_abs,abs_sub_comm (relative E (A b) (Z b))] using out

#print axioms production_bound
#print axioms backward_relative_bound
#print axioms relative_derivative
#print axioms smooth_energy
end HBL.TypeIIDynamicSelection.QuadraticGalerkinRelativeEnergy
