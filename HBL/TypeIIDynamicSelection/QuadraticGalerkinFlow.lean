import HBL.TypeIIDynamicSelection.QuadraticGalerkinHartree
import HBL.TypeIIDynamicSelection.QuadraticGalerkinODE
import HBL.TypeIIDynamicSelection.QuadraticWeakLimit

/-! Exact finite-dimensional orbits in the original radial energy coordinate.
Every basis moment follows the original Hartree evolution at every real time. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators NNReal
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinFlow
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticGalerkinHartree
open QuadraticGalerkinODE (State mass)
variable {ι : Type*} [Fintype ι] (E : Frame ι)

private theorem jet_mem (j : ι) :
    MemLp (fun r : ℝ => ((deriv (E.test j) r:ℝ):ℂ)) 2 volume :=
  (Complex.continuous_ofReal.comp ((E.smooth j).continuous_deriv (by norm_num))).memLp_of_hasCompactSupport
    ((E.compact j).deriv.comp_left (g:=Complex.ofReal) rfl)

def mode (j : ι) : RayL2 := (jet_mem E j).toLp _
def model (z : State ι) : RayL2 := ∑ j, z j • mode E j
def jet (z : State ι) (r : ℝ) : ℂ := ∑ j, z j*((deriv (E.test j) r:ℝ):ℂ)

theorem continuous_model : Continuous (model E) := by
  unfold model
  fun_prop

theorem model_ae (z : State ι) : (model E z : ℝ → ℂ) =ᵐ[volume] jet E z := by
  let U := fun j => z j • mode E j
  have sm (j : ι) : (U j : ℝ → ℂ) =ᵐ[volume] fun r => z j*((deriv (E.test j) r:ℝ):ℂ) := by
    apply (Lp.coeFn_smul (z j) (mode E j)).trans
    filter_upwards [(jet_mem E j).coeFn_toLp] with r hr
    change z j*(mode E j r)=_
    rw [show mode E j r = _ from hr]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ U, ae_all_iff.mpr sm] with r hr all
  change (∑ j, U j) r=_
  rw [hr,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => all j)

theorem positive_model (z : State ι) : ∀ᵐ r : ℝ, r≤0 → model E z r=0 := by
  filter_upwards [model_ae E z] with r he hr
  rw [he,jet]
  apply Finset.sum_eq_zero
  intro j _
  have h : r∉tsupport (E.test j) := fun h => (not_lt.mpr hr) (E.positive j h)
  simp [deriv_of_notMem_tsupport h]

theorem hasDerivAt_massField (z : State ι) (r : ℝ) :
    HasDerivAt (massField E z) (jet E z r) r := by
  apply HasDerivAt.fun_sum
  intro j _
  exact (((E.smooth j).differentiable (by norm_num) r).hasDerivAt.ofReal_comp).const_mul _

private theorem zero_massField (z : State ι) {r : ℝ} (hr : r≤0) : massField E z r=0 := by
  unfold massField
  apply Finset.sum_eq_zero
  intro j _
  have h : r∉tsupport (E.test j) := fun h => (not_lt.mpr hr) (E.positive j h)
  simp [image_eq_zero_of_notMem_tsupport h]

theorem primitive_model (z : State ι) (r : ℝ) : energyPrimitive (model E z) r=massField E z r := by
  rcases le_total 0 r with h|h
  · have c (j : ι) : Continuous (fun x : ℝ => ((deriv (E.test j) x:ℝ):ℂ)) :=
      Complex.continuous_ofReal.comp ((E.smooth j).continuous_deriv (by norm_num))
    have cj : Continuous (jet E z) := by
      unfold jet
      apply continuous_finsetSum
      intro j _
      exact continuous_const.mul (c j)
    rw [energyPrimitive,integral_congr_ae (ae_restrict_of_ae (model_ae E z)),←intervalIntegral.integral_of_le h,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_massField E z x)
        (cj.intervalIntegrable _ _),zero_massField E z (r:=0) le_rfl,sub_zero]
  · simp [energyPrimitive,Ioc_eq_empty h.not_gt,zero_massField E z h]

theorem rayField_model (z : State ι) : rayField (model E z) = field E z := by
  ext r
  rw [rayField,primitive_model,field_eq]

theorem testedField_model (z : State ι) (j : ι) :
    testedField (E.test j) (model E z)=z j := by
  simp only [testedField,primitive_model,tested_mass]

theorem testedRHS_model (z : State ι) (j : ι) :
    testedRHS (E.test j) (model E z)=rhs E z j := by
  simp only [testedRHS,primitive_model,rayField_model,projected_equation]

theorem weak_basis {X : ℝ → State ι} {t : ℝ} (hd : HasDerivAt X (rhs E (X t)) t) (j : ι) :
    HasDerivAt (fun x => testedField (E.test j) (model E (X x))) (testedRHS (E.test j) (model E (X t))) t := by
  simp only [testedField_model,testedRHS_model]
  exact hasDerivAt_pi.mp hd j

/-- Arbitrarily large terminal data determine a single global projected orbit.
No infinite-dimensional local existence principle is an input. -/
theorem global_galerkin (t₀ : ℝ) (z : State ι) :
    ∃ X : ℝ → State ι, X t₀=z ∧ Continuous (fun t => model E (X t)) ∧
      ∀ t : ℝ, HasDerivAt X (rhs E (X t)) t ∧ mass (X t)=mass z ∧
        (∀ᵐ r : ℝ, r≤0 → model E (X t) r=0) ∧ ∀ j : ι,
        HasDerivAt (fun x => testedField (E.test j) (model E (X x)))
          (testedRHS (E.test j) (model E (X t))) t := by
  obtain ⟨X,hX,d⟩ := QuadraticGalerkinODE.global_trajectory ((smooth_rhs E).of_le (by simp))
    (mass_tangent E) t₀ z
  refine ⟨X,hX,(continuous_model E).comp (continuous_iff_continuousAt.mpr (fun t => (d t).1.continuousAt)),?_⟩
  intro t
  exact ⟨(d t).1,(d t).2,positive_model E _,weak_basis E (d t).1⟩

theorem continuous_galerkin_family {a b t₀ : ℝ} (hab : a<b) (ht : t₀∈Icc a b) (R : ℝ≥0) :
    ∃ F : State ι × ℝ → State ι, ContinuousOn (fun p => model E (F p)) (Metric.closedBall 0 R ×ˢ Icc a b) ∧
      ∀ z ∈ Metric.closedBall (0:State ι) R, F (z,t₀)=z ∧ ∀ t ∈ Ioo a b,
        mass (F (z,t))=mass z ∧ ∀ j : ι,
        HasDerivAt (fun x => testedField (E.test j) (model E (F (z,x))))
          (testedRHS (E.test j) (model E (F (z,t)))) t := by
  obtain ⟨F,c,sol⟩ := QuadraticGalerkinODE.flow_on_window ((smooth_rhs E).of_le (by simp))
    (mass_tangent E) R hab ht
  refine ⟨F,(continuous_model E).comp_continuousOn c,?_⟩
  intro z hz
  refine ⟨(sol z hz).1,?_⟩
  intro t ht'
  obtain ⟨d,m⟩ := (sol z hz).2 t (Ioo_subset_Icc_self ht')
  exact ⟨m,weak_basis E (d.hasDerivAt (Icc_mem_nhds ht'.1 ht'.2))⟩

#print axioms model_ae
#print axioms primitive_model
#print axioms global_galerkin
#print axioms continuous_galerkin_family
end HBL.TypeIIDynamicSelection.QuadraticGalerkinFlow
