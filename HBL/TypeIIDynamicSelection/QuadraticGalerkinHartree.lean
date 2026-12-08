import HBL.TypeIIDynamicSelection.QuadraticContinuousPotential
import HBL.TypeIIDynamicSelection.QuadraticCenteredGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Finite-mode projection of the actual three-dimensional radial Hartree weak law.
The real matrix polynomial uses fixed integrals of the original Riesz kernel. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators ContDiff Classical
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinHartree
open HBL.Modulation.Monopole HBL.Modulation.AffineTail

variable {ι : Type*} [Fintype ι]
structure Frame (ι : Type*) [Fintype ι] where
  test : ι → ℝ → ℝ
  smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (test i)
  compact : ∀ i, HasCompactSupport (test i)
  positive : ∀ i, tsupport (test i) ⊆ Ioi 0
  gram : ∀ i j, (∫ r, test i r * test j r) = if i=j then 1 else 0

variable (E : Frame ι)
def massField (z : ι → ℂ) (r : ℝ) : ℂ := ∑ i, z i*(E.test i r : ℂ)
def shape (i : ι) (r : ℝ) := E.test i r / r
def field (z : ι → ℂ) (r : ℝ) : ℂ := ∑ i, z i*(shape E i r : ℂ)

theorem field_eq (z : ι → ℂ) (r : ℝ) : field E z r = massField E z r/(r:ℂ) := by
  simp only [field,massField,shape,Complex.ofReal_div,Finset.sum_div,mul_div_assoc]

private theorem compact_shape (i : ι) : HasCompactSupport (shape E i) := by
  change HasCompactSupport (fun x => E.test i x / x)
  simp only [div_eq_mul_inv]
  exact (show HasCompactSupport ((E.test i)*(fun x : ℝ => x⁻¹)) from (E.compact i).mul_right)

private theorem continuous_shape (i : ι) : Continuous (shape E i) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases h : r=0
  · subst r
    have h0 : (0:ℝ) ∉ tsupport (E.test i) := fun h => (lt_irrefl (0:ℝ)) (E.positive i h)
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with y hy
    simp [shape,show E.test i y=0 from hy]
  · exact ((E.smooth i).continuous.continuousAt.div continuousAt_id h)

abbrev Pair (ι : Type*) := ι × ι
abbrev Quad (ι : Type*) := Pair ι × Pair ι
def pairWeight (z : ι → ℂ) (a : Pair ι) := (z a.1).re*(z a.2).re+(z a.1).im*(z a.2).im
def pairShape (a : Pair ι) (r : ℝ) := shape E a.1 r * shape E a.2 r
def quadWeight (z : ι → ℂ) (a : Quad ι) := pairWeight z a.1 * pairWeight z a.2
def quadShape (a : Quad ι) (r : ℝ) := pairShape E a.1 r * pairShape E a.2 r

private theorem pair_comp (a : Pair ι) : HasCompactSupport (pairShape E a) :=
  (compact_shape E a.1).mul_right
private theorem pair_cont (a : Pair ι) : Continuous (pairShape E a) :=
  (continuous_shape E a.1).mul (continuous_shape E a.2)
private theorem quad_comp (a : Quad ι) : HasCompactSupport (quadShape E a) :=
  (pair_comp E a.1).mul_right
private theorem quad_cont (a : Quad ι) : Continuous (quadShape E a) :=
  (pair_cont E a.1).mul (pair_cont E a.2)

theorem norm_sq_expansion (z : ι → ℂ) (r : ℝ) :
    ‖field E z r‖^2 = ∑ a : Pair ι, pairWeight z a*pairShape E a r := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [field,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,Finset.sum_mul,Finset.mul_sum,
    Fintype.sum_prod_type,pairWeight,pairShape]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem norm_four_expansion (z : ι → ℂ) (r : ℝ) :
    ‖field E z r‖^4 = ∑ a : Quad ι, quadWeight z a*quadShape E a r := by
  rw [show 4=2+2 by decide,pow_add,norm_sq_expansion]
  simp only [Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type,quadWeight,quadShape]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem bounded (f : ℝ → ℝ) (c : Continuous f) (s : HasCompactSupport f) :
    ∃ B : ℝ, ∀ r, |f r|≤B := by
  simpa only [Real.norm_eq_abs] using s.exists_bound_of_continuous c

private theorem kernel_int (a : Quad ι) {r : ℝ} (hr : 0<r) :
    IntegrableOn (fun y => y*hartreeRadialLog r y*quadShape E a y) (Ioi (0:ℝ)) := by
  obtain ⟨B,h⟩ := bounded _ (quad_cont E a) (quad_comp E a)
  exact QuadraticCenteredGradient.row_of_bounded_integrable (B:=B) hr (quad_cont E a).measurable
    ((quad_cont E a).integrable_of_hasCompactSupport (quad_comp E a)).integrableOn (fun y _ => h y)

theorem potential_expansion (z : ι → ℂ) {r : ℝ} (hr : 0<r) :
    radialHartreePotential (fun y => ‖field E z y‖^4) r =
      ∑ a : Quad ι, quadWeight z a*radialHartreePotential (quadShape E a) r := by
  have e (y : ℝ) : y*hartreeRadialLog r y*‖field E z y‖^4 =
      ∑ a, quadWeight z a*(y*hartreeRadialLog r y*quadShape E a y) := by
    rw [norm_four_expansion,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [radialHartreePotential,e,integral_finsetSum _ (fun a _ => (kernel_int E a hr).const_mul (quadWeight z a)),
    integral_const_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

abbrev Index (ι : Type*) := Quad ι × Pair ι
def weight (z : ι → ℂ) (a : Index ι) := quadWeight z a.1 * pairWeight z a.2
def spatial (a : Index ι) (i j : ι) (r : ℝ) :=
  radialHartreePotential (quadShape E a.1) r * pairShape E a.2 r * E.test i r * E.test j r
def coefficient (a : Index ι) (i j : ι) := ∫ r, spatial E a i j r
def nonlinearMatrix (z : ι → ℂ) (i j : ι) := ∑ a : Index ι, weight z a * coefficient E a i j
def laplaceMatrix (i j : ι) := ∫ r, E.test i r * deriv (deriv (E.test j)) r
def rhs (z : ι → ℂ) (j : ι) := Complex.I *
    ∑ i, z i * ((laplaceMatrix E i j + nonlinearMatrix E z i j : ℝ) : ℂ)

private theorem shapePotential {a : Quad ι} {r : ℝ} (hr : 0<r) :
    ContinuousAt (radialHartreePotential (quadShape E a)) r := by
  have c : Continuous (fun y : ℝ => y^2*quadShape E a y) :=
    (continuous_id.pow 2).mul (quad_cont E a)
  have sc : HasCompactSupport (fun y : ℝ => y^2*quadShape E a y) :=
    (quad_comp E a).mul_left
  obtain ⟨C,b⟩ := bounded _ c sc
  exact QuadraticContinuousPotential.true_potential_continuousAt (C:=C) hr
    (quad_cont E a).measurable (fun _ _ => (quad_cont E a).continuousAt) (fun y _ => b y)

private theorem spatial_integrable (a : Index ι) (i j : ι) : Integrable (spatial E a i j) := by
  have cc : Continuous (spatial E a i j) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : 0<r
    · exact (((shapePotential E hr).mul (pair_cont E a.2).continuousAt).mul
        (E.smooth i).continuous.continuousAt).mul (E.smooth j).continuous.continuousAt
    · have h : r∉tsupport (E.test i) := fun h => hr (E.positive i h)
      apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      simp [spatial,show E.test i y=0 from hy]
  exact cc.integrable_of_hasCompactSupport (E.compact j).mul_left

private theorem integrand_expansion (z : ι → ℂ) (i j : ι) (r : ℝ) :
    radialHartreePotential (fun y => ‖field E z y‖^4) r * ‖field E z r‖^2 * E.test i r * E.test j r
      = ∑ a : Index ι, weight z a * spatial E a i j r := by
  by_cases hr : 0<r
  · rw [potential_expansion E z hr,norm_sq_expansion,Fintype.sum_mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold weight spatial
    ring
  · have h := image_eq_zero_of_notMem_tsupport (show r∉tsupport (E.test i) from fun h => hr (E.positive i h))
    simp [spatial,h]

theorem integral_matrix (z : ι → ℂ) (i j : ι) :
    (∫ r, radialHartreePotential (fun y => ‖field E z y‖^4) r * ‖field E z r‖^2 * E.test i r * E.test j r)
      = nonlinearMatrix E z i j := by
  simp only [integrand_expansion,integral_finsetSum _ (fun a _ => (spatial_integrable E a i j).const_mul (weight z a)),
    integral_const_mul,nonlinearMatrix,coefficient]

private theorem matrix_integrable (z : ι → ℂ) (i j : ι) :
    Integrable (fun r => radialHartreePotential (fun y => ‖field E z y‖^4) r * ‖field E z r‖^2 * E.test i r * E.test j r) := by
  simp only [integrand_expansion]
  exact integrable_finsetSum _ (fun a _ => (spatial_integrable E a i j).const_mul _)

private theorem laplace_integrable (i j : ι) : Integrable (fun r => E.test i r * deriv (deriv (E.test j)) r) := by
  have d := (contDiff_infty_iff_deriv.mp (E.smooth j)).2
  exact ((E.smooth i).continuous.mul (d.continuous_deriv (by simp))).integrable_of_hasCompactSupport
    (E.compact i).mul_right

theorem laplace_symmetric (i j : ι) : laplaceMatrix E i j = laplaceMatrix E j i := by
  have h (u v : ι) : laplaceMatrix E u v = -(∫ r, deriv (E.test u) r * deriv (E.test v) r) := by
    have du := (contDiff_infty_iff_deriv.mp (E.smooth u)).2
    have dv := (contDiff_infty_iff_deriv.mp (E.smooth v)).2
    apply integral_mul_deriv_eq_deriv_mul_of_integrable
    · exact fun x _ => ((E.smooth u).differentiable (by simp) x).hasDerivAt
    · exact fun x _ => (dv.differentiable (by simp) x).hasDerivAt
    · exact laplace_integrable E u v
    · exact (du.continuous.mul dv.continuous).integrable_of_hasCompactSupport (E.compact u).deriv.mul_right
    · exact ((E.smooth u).continuous.mul dv.continuous).integrable_of_hasCompactSupport (E.compact u).mul_right
  rw [h i j,h j i]
  congr 1
  apply integral_congr_ae
  exact .of_forall (fun _ => mul_comm _ _)

theorem nonlinear_symmetric (z : ι → ℂ) (i j : ι) : nonlinearMatrix E z i j=nonlinearMatrix E z j i := by
  simp only [← integral_matrix]
  apply integral_congr_ae
  exact .of_forall (fun _ => mul_right_comm _ _ _)

theorem mass_tangent (z : ι → ℂ) : ∑ j, (star (z j) * rhs E z j).re=0 := by
  let A (i j : ι) := laplaceMatrix E i j+nonlinearMatrix E z i j
  have hs (i j : ι) : A i j=A j i := by simp only [A,laplace_symmetric E i j,nonlinear_symmetric E z i j]
  let m (i j : ι) := ((z j).im*(z i).re-(z j).re*(z i).im)*A i j
  have h (j : ι) : (star (z j) * rhs E z j).re = ∑ i, m i j := by
    simp only [rhs,Finset.mul_sum,Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      m,A,mul_zero,sub_zero,zero_sub,neg_mul,one_mul,zero_mul,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [h]
  have neg (i j : ι) : m i j = -m j i := by unfold m;rw [hs i j];ring
  have van : (∑ j, ∑ i, m i j) = -(∑ j, ∑ i, m i j) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl (fun i _ => neg i j)
  linarith

theorem smooth_rhs : ContDiff ℝ (⊤ : ℕ∞) (rhs E) := by
  have re (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (fun z : ι → ℂ => (z i).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
  have im (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (fun z : ι → ℂ => (z i).im) :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
  have pw (a : Pair ι) : ContDiff ℝ (⊤ : ℕ∞) (fun z : ι → ℂ => pairWeight z a) :=
    ((re _).mul (re _)).add ((im _).mul (im _))
  apply contDiff_pi.mpr
  intro j
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply (contDiff_apply ℝ ℂ i).mul
  apply Complex.ofRealCLM.contDiff.comp
  apply contDiff_const.add
  apply ContDiff.sum
  intro a _
  exact ((((pw _).mul (pw _)).mul (pw _)).mul contDiff_const)

private def integrand (z : ι → ℂ) (i j : ι) (r : ℝ) :=
  E.test i r*deriv (deriv (E.test j)) r+
  radialHartreePotential (fun y => ‖field E z y‖^4) r*‖field E z r‖^2*E.test i r*E.test j r

private theorem mode_integrable (z : ι → ℂ) (i j : ι) : Integrable (integrand E z i j) :=
  (laplace_integrable E i j).add (matrix_integrable E z i j)

private theorem sum_test (z : ι → ℂ) (j : ι) (r : ℝ) :
    massField E z r * ((deriv (deriv (E.test j)) r : ℝ):ℂ)+
    (r : ℂ)*complexRadialHartreeNonlinearity (field E z) r*(E.test j r :ℂ) =
    ∑ i, z i*(integrand E z i j r : ℂ) := by
  by_cases hr : r=0
  · subst r
    have u (i : ι) : E.test i 0=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl (0:ℝ)) (E.positive i h))
    simp [massField,integrand,u]
  have e : (r:ℂ)*field E z r=massField E z r := by
    rw [field_eq]; field_simp [Complex.ofReal_ne_zero.mpr hr]
  rw [complexRadialHartreeNonlinearity]
  calc _ = massField E z r * ((deriv (deriv (E.test j)) r : ℝ):ℂ) +
      massField E z r * (radialHartreePotential (fun y => ‖field E z y‖^4) r :ℂ)*
        (‖field E z r‖^2:ℝ)*(E.test j r:ℂ) := by rw [←e]; ring
    _ = _ := by
      simp only [massField,Finset.sum_mul,integrand,Complex.ofReal_add,Complex.ofReal_mul]
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem projected_equation (z : ι → ℂ) (j : ι) :
    rhs E z j = Complex.I * ∫ r, massField E z r * ((deriv (deriv (E.test j)) r : ℝ):ℂ) +
      (r:ℂ)*complexRadialHartreeNonlinearity (field E z) r*(E.test j r :ℂ) := by
  have ii (i : ι) : Integrable (fun r => z i*(integrand E z i j r:ℂ)) :=
    (mode_integrable E z i j).ofReal.const_mul _
  simp only [sum_test,integral_finsetSum _ (fun i _ => ii i),integral_const_mul,integral_complex_ofReal,rhs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_matrix E z i j]
  simp only [integrand,laplaceMatrix,integral_add (laplace_integrable E i j) (matrix_integrable E z i j)]

theorem tested_mass (z : ι → ℂ) (j : ι) : (∫ r, massField E z r*(E.test j r:ℂ))=z j := by
  have ii (i : ι) : Integrable (fun r => E.test i r*E.test j r) :=
    ((E.smooth i).continuous.mul (E.smooth j).continuous).integrable_of_hasCompactSupport
      (E.compact i).mul_right
  have hh (r : ℝ) : massField E z r*(E.test j r:ℂ)=∑ i, z i*(↑(E.test i r*E.test j r):ℂ) := by
    simp only [massField,Finset.sum_mul,Complex.ofReal_mul,mul_assoc]
  have hhI (i : ι) : Integrable (fun r => z i*(↑(E.test i r*E.test j r):ℂ)) := (ii i).ofReal.const_mul _
  simp only [hh,integral_finsetSum _ (fun i _ => hhI i),integral_const_mul,integral_complex_ofReal,E.gram]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · simp

#print axioms smooth_rhs
#print axioms projected_equation
#print axioms tested_mass
#print axioms mass_tangent
#print axioms integral_matrix
#print axioms potential_expansion
end HBL.TypeIIDynamicSelection.QuadraticGalerkinHartree
