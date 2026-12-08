import HBL.TypeIIDynamicSelection.QuadraticGalerkinSequence
import HBL.TypeIIDynamicSelection.QuadraticGalerkinEnergyDensity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The conserved finite-dimensional mass is the physical squared radial
mass, with the conventional angular factor omitted. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinPhysicalMass
open TerminalMassRigidity QuadraticGalerkinHartree QuadraticGalerkinTests QuadraticGalerkinHierarchy
open QuadraticGalerkinSequence QuadraticGalerkinEnergyDensity QuadraticGalerkinFlow

theorem physical_mass {ι : Type*} [Fintype ι] (E : Frame ι) (z : ι → ℂ) :
    (∫ r, ‖massField E z r‖^2)=QuadraticGalerkinODE.mass z := by
  classical
  have row (r : ℝ) : ‖massField E z r‖^2=
      ∑ i, ∑ j, pairWeight z (i,j)*(E.test i r*E.test j r) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [massField,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,Finset.sum_mul,Finset.mul_sum,
      pairWeight]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have inte (i j : ι) : Integrable (fun r => pairWeight z (i,j)*(E.test i r*E.test j r)) :=
    (((E.smooth i).continuous.mul (E.smooth j).continuous).integrable_of_hasCompactSupport
      (E.compact i).mul_right).const_mul _
  rw [show (fun r => ‖massField E z r‖^2) = _ from funext row]
  simp only [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => inte i j)),
    integral_finsetSum _ (fun j _ => inte _ j),integral_const_mul,E.gram,QuadraticGalerkinODE.mass]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [pairWeight,Complex.sq_norm,Complex.normSq_apply]
  · intro j _ hn
    simp [Ne.symm hn]
  · simp

/-- The fixed hierarchy contains a function with nonzero value at any
prescribed positive radius; it can supply regular terminal radiation. -/
theorem family_nonzero_at {r : ℝ} (hr : 0<r) : ∃ j, family j r≠0 := by
  obtain ⟨φ,hs,hc,hsm,_,hv⟩ := exists_contDiff_tsupport_subset (n:=(⊤:ℕ∞)) (Ioi_mem_nhds hr)
  obtain ⟨k,hk,a⟩ := dense_tests (φ:=φ) ⟨hsm,hc,hs⟩
  obtain ⟨j,_,app⟩ := a (1/2) (by norm_num)
  have hw := hk (subset_tsupport φ (show φ r≠0 by rw [hv]; norm_num))
  refine ⟨j,fun h => ?_⟩
  have v := (app r hw).1
  norm_num [hv,h] at v

theorem exists_nonzero_family : ∃ j, family j≠0 := by
  obtain ⟨j,h⟩ := family_nonzero_at (show (0:ℝ)<1 by norm_num)
  exact ⟨j,fun e => h (congrFun e 1)⟩

theorem family_mass_pos (j : ℕ) (h : family j ≠ 0) : 0 < ∫ r, (family j r)^2 := by
  have sm := family_test j
  obtain ⟨r,hr⟩ := Function.ne_iff.mp h
  have cs : HasCompactSupport (fun x => family j x ^ 2) :=
    sm.2.1.comp_left (g:=fun a => a^2) (by norm_num)
  exact integral_pos_of_integrable_nonneg_nonzero (sm.1.continuous.pow 2)
    ((sm.1.continuous.pow 2).integrable_of_hasCompactSupport cs)
    (fun x => sq_nonneg _) (x:=r) (pow_ne_zero _ hr)

theorem represented_mass_real (j n : ℕ) (hj : j<n) : ∃ w : Fin (count n) → ℝ,
    (∀ r, massField (frame n) (fun i => (w i:ℂ)) r=(family j r:ℂ)) ∧
    QuadraticGalerkinODE.mass (fun i => (w i:ℂ))=(∫ r, (family j r)^2) := by
  obtain ⟨c,h⟩ := represented n ⟨j,hj⟩
  let w := fun i => ((c i:ℝ):ℂ)
  have hm (r : ℝ) : massField (frame n) w r=(family j r:ℂ) := by
    rw [h r]
    simp only [massField,Complex.ofReal_sum,Complex.ofReal_mul,w]
  refine ⟨c,hm,?_⟩
  change QuadraticGalerkinODE.mass w=_
  simp only [←physical_mass (frame n) w,hm,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem represented_mass (j n : ℕ) (hj : j<n) : ∃ w : Fin (count n) → ℂ,
    (∀ r, massField (frame n) w r=(family j r:ℂ)) ∧
    QuadraticGalerkinODE.mass w=(∫ r, (family j r)^2) := by
  obtain ⟨c,h,m⟩ := represented_mass_real j n hj
  exact ⟨fun i => (c i:ℂ),h,m⟩

theorem model_eq_smoothRay {ι : Type*} [Fintype ι] (E : Frame ι) (w : ι → ℂ)
    {φ : ℝ → ℝ} (h : Test φ) (rep : ∀ r, massField E w r=(φ r:ℂ)) :
    model E w=smoothRay φ h := by
  apply Lp.ext
  filter_upwards [model_ae E w,smoothRay_ae φ h] with r hv hw
  rw [hv,hw]
  have d := hasDerivAt_massField E w r
  rw [funext rep] at d
  exact d.unique ((h.1.differentiable (by simp) r).hasDerivAt.ofReal_comp)

theorem represented_mass_ray_real (j n : ℕ) (hj : j<n) : ∃ w : Fin (count n) → ℝ,
    (∀ r, massField (frame n) (fun i => (w i:ℂ)) r=(family j r:ℂ)) ∧
    model (frame n) (fun i => (w i:ℂ))=smoothRay (family j) (family_test j) ∧
    QuadraticGalerkinODE.mass (fun i => (w i:ℂ))=(∫ r, (family j r)^2) := by
  obtain ⟨c,h,m⟩ := represented_mass_real j n hj
  exact ⟨c,h,model_eq_smoothRay (frame n) _ (family_test j) h,m⟩

theorem represented_mass_ray (j n : ℕ) (hj : j<n) : ∃ w : Fin (count n) → ℂ,
    (∀ r, massField (frame n) w r=(family j r:ℂ)) ∧
    model (frame n) w=smoothRay (family j) (family_test j) ∧
    QuadraticGalerkinODE.mass w=(∫ r, (family j r)^2) := by
  obtain ⟨w,h,m⟩ := represented_mass j n hj
  exact ⟨w,h,model_eq_smoothRay (frame n) w (family_test j) h,m⟩

theorem orbit_physical_mass (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t : ℝ) :
    (∫ r, ‖energyPrimitive (orbit k τ z t) r‖^2)=QuadraticGalerkinODE.mass z := by
  simp only [orbit,QuadraticGalerkinFlow.primitive_model,physical_mass,coordinate_mass]

#print axioms physical_mass
#print axioms represented_mass
end HBL.TypeIIDynamicSelection.QuadraticGalerkinPhysicalMass
