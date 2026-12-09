import HBL.TypeIIDynamicSelection.QuadraticGalerkinHartree
import HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The real conserved Hamiltonian is the exact variational restriction of the
kinetic and nonlocal Hartree energies to the finite-dimensional mass field. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace ContDiff Classical
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinHamiltonian
open HBL.Modulation.Monopole
open QuadraticGalerkinHartree RadialHartreePotentialEnergy
variable {ι : Type*} [Fintype ι] (E : Frame ι)

private theorem shape_regular (i : ι) : Continuous (shape E i) ∧ HasCompactSupport (shape E i) := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : r=0
    · subst r
      have hs : 0 ∉ tsupport (E.test i) := fun h => (lt_irrefl (0:ℝ)) (E.positive i h)
      apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with x hx
      simp [shape,show E.test i x=0 from hx]
    · exact (E.smooth i).continuous.continuousAt.div continuousAt_id hr
  · change HasCompactSupport (fun r => E.test i r / r)
    simp only [div_eq_mul_inv]
    exact (E.compact i).mul_right

private def envelopeShape (R : ℝ) (r : ℝ) := R*(∑ i, |shape E i r|)

private theorem env_regular (R : ℝ) : Continuous (envelopeShape E R) ∧ HasCompactSupport (envelopeShape E R) := by
  constructor
  · exact continuous_const.mul (continuous_finsetSum _ (fun i _ => (shape_regular E i).1.abs))
  · apply HasCompactSupport.mul_left (f:=fun _ => R)
    rw [show (fun r => ∑ i, |shape E i r|) = ∑ i, (fun r => |shape E i r|) by ext x; simp]
    exact HasCompactSupport.finset_sum (s:=Finset.univ)
      (f:=fun i r => |shape E i r|) (fun i _ => (shape_regular E i).2.abs)

private theorem env_major (R : ℝ) (z : ι → ℂ) (hz : ‖z‖≤R) (r : ℝ) :
    ‖field E z r‖ ≤ envelopeShape E R r := by
  refine (norm_sum_le _ _).trans ?_
  rw [envelopeShape,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm z i).trans hz) (abs_nonneg _)

private theorem env_integrable (R : ℝ) : Integrable (envelope (envelopeShape E R)) (rayMeasure.prod rayMeasure) := by
  let G := envelopeShape E R
  obtain ⟨hc,hs⟩ := env_regular E R
  have hs4 : HasCompactSupport (fun x => G x^4) := hs.comp_left (g:=fun x : ℝ => x^4) (by norm_num)
  have hc4 : Continuous (fun x => G x^4) := hc.pow 4
  have b : HasCompactSupport (fun r : ℝ => r^2*(G r)^4) := hs4.mul_left
  obtain ⟨C,bound⟩ := b.exists_bound_of_continuous ((continuous_id.pow 2).mul hc4)
  have cb : 0≤C := (norm_nonneg _).trans (bound 0)
  exact envelope_integrable cb hc.measurable (fun r _ => (le_abs_self _).trans (bound r))
    ((continuous_id.mul hc4).integrable_of_hasCompactSupport hs4.mul_left).integrableOn

private theorem field_cont (z : ι → ℂ) : Continuous (field E z) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (Complex.continuous_ofReal.comp (shape_regular E i).1)

private theorem field_comp (z : ι → ℂ) : HasCompactSupport (field E z) := by
  have h (i : ι) : HasCompactSupport (fun r => z i*(shape E i r:ℂ)) :=
    ((shape_regular E i).2.comp_left (g:=Complex.ofReal) rfl).mul_left
  rw [show field E z=∑ i, (fun r => z i*(shape E i r:ℂ)) by ext x; simp [field]]
  exact HasCompactSupport.finset_sum (s:=Finset.univ) (f:=fun i r => z i*(shape E i r:ℂ)) (fun i _ => h i)

private theorem row_int (z : ι → ℂ) (i j : ι) :
    Integrable (fun r => radialHartreePotential (fun s => ‖field E z s‖^4) r * ‖field E z r‖^2 * E.test i r * E.test j r) := by
  have hc := (field_cont E z).norm.pow 4
  have hs := (field_comp E z).norm
  have hsp : HasCompactSupport (fun r : ℝ => r^2*‖field E z r‖^4) := (hs.comp_left (g:=fun x : ℝ => x^4) (by norm_num)).mul_left
  obtain ⟨C,b⟩ := hsp.exists_bound_of_continuous ((continuous_id.pow 2).mul hc)
  have pc (x : ℝ) (hx : 0<x) := QuadraticContinuousPotential.true_potential_continuousAt (C:=C) hx
    hc.measurable (fun _ _ => hc.continuousAt) (fun y _ => b y)
  apply Continuous.integrable_of_hasCompactSupport _ (E.compact j).mul_left
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : 0<r
  · exact (((pc _ hr).mul ((field_cont E z).norm.pow 2).continuousAt).mul (E.smooth i).continuous.continuousAt).mul
      (E.smooth j).continuous.continuousAt
  · have h : r∉tsupport (E.test i) := fun h => hr (E.positive i h)
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [show E.test i y=0 from hy]

def lin (z : ι → ℂ) (j : ι) := ∑ i, z i*(laplaceMatrix E i j : ℂ)
def nl (z : ι → ℂ) (j : ι) := ∑ i, z i*(nonlinearMatrix E z i j : ℂ)
def kinetic (z : ι → ℂ) := -(1/2:ℝ)*∑ j, (star (z j)*lin E z j).re
def energy (z : ι → ℂ) := kinetic E z + potentialEnergy (field E z)

theorem force_pair_integrable (z d : ι → ℂ) :
    Integrable (fun r => r^2 * ⟪complexRadialHartreeNonlinearity (field E z) r, field E d r⟫_ℝ) rayMeasure := by
  let R := max ‖z‖ ‖d‖
  apply force_integrable
  apply (env_integrable E R).mono' (half_meas (field_cont E z).measurable (field_cont E d).measurable).aestronglyMeasurable
  exact .of_forall (half_bound (env_major E R z (le_max_left _ _)) (env_major E R d (le_max_right _ _)))

theorem force_work (z d : ι → ℂ) :
    (∫ r in Ioi (0:ℝ), r^2*⟪complexRadialHartreeNonlinearity (field E z) r,field E d r⟫_ℝ) =
      ∑ j, (star (d j)*nl E z j).re := by
  let g := fun i j r => radialHartreePotential (fun y => ‖field E z y‖^4) r *
    ‖field E z r‖^2 * E.test i r * E.test j r
  let c := fun i j => (star (d j)*z i).re
  have h (r : ℝ) (hr : 0<r) :
      r^2*⟪complexRadialHartreeNonlinearity (field E z) r,field E d r⟫_ℝ =
      ∑ j, ∑ i, c i j*g i j r := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply,complexRadialHartreeNonlinearity]
    let p := radialHartreePotential (fun y => ‖field E z y‖^4) r
    let a := ‖field E z r‖^2
    change r^2*(field E d r * star ((p:ℂ)*(a:ℂ)*field E z r)).re = _
    rw [field_eq,field_eq]
    have reId (x y : ℂ) : r^2*(y/(r:ℂ) * star ((p:ℂ)*(a:ℂ)*(x/(r:ℂ)))).re =
        p*a*(star y*x).re := by
      simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
        zero_mul,add_zero]
      field_simp
    rw [reId]
    simp only [massField,star_sum,star_mul']
    rw [Fintype.sum_mul_sum]
    simp only [Complex.re_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    dsimp [g,c,p,a]
    simp only [Complex.conj_ofReal,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => h r hr)]
  have ig (i j : ι) : Integrable (g i j) := row_int E z i j
  have ic (i j : ι) : Integrable (fun r => c i j*g i j r) := (ig i j).const_mul _
  have ij (j : ι) : IntegrableOn (fun r => ∑ i, c i j*g i j r) (Ioi (0:ℝ)) :=
    (integrable_finsetSum _ (fun i _ => ic i j)).integrableOn
  have value (i j : ι) : (∫ r in Ioi (0:ℝ), g i j r)=nonlinearMatrix E z i j := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_matrix E z i j
    · intro r hr
      have h := image_eq_zero_of_notMem_tsupport (show r∉tsupport (E.test i) from fun h => hr (E.positive i h))
      simp [g,h]
  rw [integral_finsetSum _ (fun j _ => ij j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun i _ => (ic i j).integrableOn)]
  simp only [integral_const_mul,value,nl,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [c]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem cross_symm (z d : ι → ℂ) :
    (∑ j, (star (z j)*lin E d j).re) = ∑ i, (star (d i)*lin E z i).re := by
  simp only [lin,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [laplace_symmetric E i j]
  simp only [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem kinetic_jac {z : ℝ → ι → ℂ} {d : ι → ℂ} {t : ℝ} (hz : HasDerivAt z d t) :
    HasDerivAt (fun s => kinetic E (z s)) (-(∑ j, (star (d j)*lin E (z t) j).re)) t := by
  have linD (j : ι) : HasDerivAt (fun s => lin E (z s) j) (lin E d j) t :=
    HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (hasDerivAt_pi.mp hz i).mul_const _)
  have h (j : ι) := ((hasDerivAt_pi.mp hz j).star.mul (linD j))
  have v (j : ι) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h j)
  have out := (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => v j)).const_mul (-(1/2:ℝ))
  apply out.congr_deriv
  simp only [Complex.reCLM_apply,Complex.add_re,Finset.sum_add_distrib,cross_symm E (z t) d]
  ring

/-- Energy first variation along any continuously differentiable coefficient curve.
All spatial integral bounds are supplied by the fixed tests and the coefficient curve. -/
theorem energy_jac {Z d : ℝ → ι → ℂ} {t : ℝ} {J : Set ℝ} (hJ : J∈𝓝 t)
    (hd : ∀ s∈J, HasDerivAt Z (d s) s) (hct : ContinuousAt d t) :
    HasDerivAt (fun s => energy E (Z s))
      (-(∑ j, (star (d t j)*(lin E (Z t) j + nl E (Z t) j)).re)) t := by
  have h0 := hd t (mem_of_mem_nhds hJ)
  let R := max ‖Z t‖ ‖d t‖+1
  have hz : ∀ᶠ s in 𝓝 t, ‖Z s‖ < R := h0.continuousAt.norm.eventually (gt_mem_nhds
    (show ‖Z t‖<R by dsimp [R];linarith [le_max_left ‖Z t‖ ‖d t‖]))
  have hw : ∀ᶠ s in 𝓝 t, ‖d s‖ < R := hct.norm.eventually (gt_mem_nhds
    (show ‖d t‖<R by dsimp [R];linarith [le_max_right ‖Z t‖ ‖d t‖]))
  let U := J∩{s | ‖Z s‖<R}∩{s | ‖d s‖<R}
  have hU : U∈𝓝 t := inter_mem (inter_mem hJ hz) hw
  have he := potential_energy_derivative (v:=fun s => field E (Z s)) (v':=fun s => field E (d s)) hU
    (env_integrable E R) (fun s _ => (field_cont E (Z s)).measurable) (field_cont E (d t)).measurable
    (fun s hs r => env_major E R (Z s) (show ‖Z s‖<R from hs.1.2).le r)
    (fun s hs r => env_major E R (d s) (show ‖d s‖<R from hs.2).le r)
    (fun s hs r => HasDerivAt.fun_sum (u:=Finset.univ)
      (fun i _ => (hasDerivAt_pi.mp (hd s hs.1.1) i).mul_const (shape E i r:ℂ)))
  rw [force_work] at he
  apply ((kinetic_jac E h0).add he).congr_deriv
  simp only [mul_add,Complex.add_re,Finset.sum_add_distrib,neg_add]

/-- The actual projected Hartree vector is Hamiltonian for the true restricted energy. -/
theorem energy_deriv_zero {Z : ℝ → ι → ℂ} {J : Set ℝ} {t : ℝ} (hJ : J∈𝓝 t)
    (hz : ∀ s∈J, HasDerivAt Z (rhs E (Z s)) s) :
    HasDerivAt (fun s => energy E (Z s)) 0 t := by
  have h0 := hz t (mem_of_mem_nhds hJ)
  have h := energy_jac E (d:=fun s => rhs E (Z s)) hJ hz
    ((smooth_rhs E).continuous.continuousAt.comp h0.continuousAt)
  apply h.congr_deriv
  have each (j : ι) : (star (rhs E (Z t) j)*(lin E (Z t) j+nl E (Z t) j)).re=0 := by
    have he (z : ι → ℂ) : rhs E z j=Complex.I*(lin E z j+nl E z j) := by
      simp only [rhs,lin,nl,Complex.ofReal_add,mul_add,Finset.sum_add_distrib]
    rw [he]
    generalize lin E (Z t) j+nl E (Z t) j=x
    simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im]
    ring
  simp only [each,Finset.sum_const_zero,neg_zero]

/-- Conservation throughout any global trajectory of the projected equation. -/
theorem energy_conserved {Z : ℝ → ι → ℂ}
    (hz : ∀ t, HasDerivAt Z (rhs E (Z t)) t) (a b : ℝ) : energy E (Z a)=energy E (Z b) := by
  have h (t : ℝ) : HasDerivAt (fun s => energy E (Z s)) 0 t :=
    energy_deriv_zero E (J:=univ) univ_mem (fun s _ => hz s)
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) a b

theorem kinetic_physical (z : ι → ℂ) :
    kinetic E z = -(1/2:ℝ) * ∑ j, ∑ i, (star (z j)*z i).re * laplaceMatrix E i j := by
  simp only [kinetic,lin,Finset.mul_sum,Complex.re_sum,← mul_assoc,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- The kinetic quadratic form is the physical Dirichlet energy of the mass field. -/
theorem kinetic_ray (z : ι → ℂ) :
    kinetic E z=(1/2:ℝ)*(∫ r, ‖deriv (massField E z) r‖^2) := by
  let g (i : ι) := deriv (E.test i)
  have gc (i : ι) : Continuous (g i) := (contDiff_infty_iff_deriv.mp (E.smooth i)).2.continuous
  have gs (i : ι) : HasCompactSupport (g i) := (E.compact i).deriv
  have gi (i j : ι) : Integrable (fun x => g i x*g j x) :=
    ((gc i).mul (gc j)).integrable_of_hasCompactSupport (gs i).mul_right
  have ibp (i j : ι) : laplaceMatrix E i j= -(∫ r, g i r*g j r) := by
    have dv := (contDiff_infty_iff_deriv.mp (E.smooth j)).2
    apply integral_mul_deriv_eq_deriv_mul_of_integrable
    · exact fun x _ => ((E.smooth i).differentiable (by simp) x).hasDerivAt
    · exact fun x _ => (dv.differentiable (by simp) x).hasDerivAt
    · exact ((E.smooth i).continuous.mul (dv.continuous_deriv (by simp))).integrable_of_hasCompactSupport (E.compact i).mul_right
    · exact gi i j
    · exact ((E.smooth i).continuous.mul (gc j)).integrable_of_hasCompactSupport (E.compact i).mul_right
  have dm (r : ℝ) : deriv (massField E z) r=∑ i, z i*(g i r:ℂ) := by
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro i _
    have h := ((E.smooth i).differentiable (by simp) r).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r h).const_mul (z i)
  let c (i j : ι) := (star (z j)*z i).re
  have pt (r : ℝ) : ‖deriv (massField E z) r‖^2=
      ∑ j, ∑ i, c i j*(g i r*g j r) := by
    rw [dm,Complex.sq_norm,Complex.normSq_apply]
    simp only [c,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      mul_zero,sub_zero,zero_add,Finset.sum_mul,Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have integr (i j : ι) : Integrable (fun r => c i j*(g i r*g j r)) := (gi i j).const_mul _
  have inner (j : ι) : Integrable (fun r => ∑ i, c i j*(g i r*g j r)) :=
    integrable_finsetSum _ (fun i _ => integr i j)
  simp only [pt,integral_finsetSum _ (fun j _ => inner j),
    integral_finsetSum _ (fun i _ => integr i _),integral_const_mul,kinetic_physical,ibp,
    mul_neg,Finset.sum_neg_distrib,neg_mul,neg_neg,c]

#print axioms kinetic_ray
#print axioms energy_conserved
#print axioms energy_deriv_zero
#print axioms energy_jac
end HBL.TypeIIDynamicSelection.QuadraticGalerkinHamiltonian
