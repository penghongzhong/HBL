import HBL.TypeIIDynamicSelection.QuadraticGalerkinTests
import HBL.TypeIIDynamicSelection.QuadraticGalerkinHartree
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Real smooth representatives for the orthonormal basis of each finite
test space. A linearly dependent or zero test does not obstruct the
construction. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators Classical
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinBasis
open QuadraticGalerkinTests QuadraticGalerkinHartree
private abbrev L2R := Lp ℝ 2 (volume : Measure ℝ)
private def toVec (f : ℝ → ℝ) (h : Test f) : L2R :=
  (h.1.continuous.memLp_of_hasCompactSupport h.2.1).toLp f
private theorem vec_ae {φ : ℝ → ℝ} (h : Test φ) : ⇑(toVec φ h) =ᵐ[volume] φ :=
  MemLp.coeFn_toLp _
private def subspace (n : ℕ) : Submodule ℝ L2R :=
  Submodule.span ℝ (range (fun j : Fin n => toVec (family j.val) (family_test _)))
private instance (n : ℕ) : FiniteDimensional ℝ (subspace n) :=
  Module.Finite.span_of_finite _ (finite_range _)

private theorem has_rep (n : ℕ) (u : L2R) (hu : u ∈ subspace n) :
    ∃ f : ℝ → ℝ, Test f ∧ ⇑u =ᵐ[volume] f := by
  unfold subspace at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact ⟨_,family_test _,vec_ae _⟩
  | zero =>
    exact ⟨0,⟨contDiff_const,HasCompactSupport.zero,by simp⟩,Lp.coeFn_zero ..⟩
  | add x y _ _ ix iy =>
    obtain ⟨f,hf,af⟩ := ix
    obtain ⟨g,hg,ag⟩ := iy
    refine ⟨f+g,⟨hf.1.add hg.1,hf.2.1.add hg.2.1,(tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩,?_⟩
    filter_upwards [Lp.coeFn_add x y,af,ag] with t ha hb hc
    exact ha.trans (congrArg₂ (·+·) hb hc)
  | smul c x _ ix =>
    obtain ⟨f,hf,af⟩ := ix
    refine ⟨fun t => c*f t,⟨contDiff_const.mul hf.1,hf.2.1.mul_left,
      tsupport_mul_subset_right.trans hf.2.2⟩,?_⟩
    filter_upwards [Lp.coeFn_smul c x,af] with r ha hb
    exact ha.trans (congrArg (fun z => c*z) hb)

/-- The Galerkin mass frame is defined in the physical primitive coordinate
F=r u. Every member of the first n tests belongs to its actual pointwise
span. The spaces spanned as n increases are nested. -/
theorem finite_test_frame (n : ℕ) : ∃ (m : ℕ) (E : Frame (Fin m)), ∀ j : Fin n,
    ∃ c : Fin m → ℝ, ∀ r : ℝ, family j.val r = ∑ i, c i*E.test i r := by
  classical
  let V := subspace n
  let m := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  let g : Fin m → L2R := fun i => (b i).val
  have reps (i : Fin m) := has_rep n (g i) (b i).property
  choose e t ae using reps
  have gram (i j : Fin m) : (∫ r, e i r*e j r) = if i=j then 1 else 0 := by
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    change ⟪g i,g j⟫_ℝ = _ at h
    rw [L2.inner_def] at h
    apply Eq.trans _ h
    apply integral_congr_ae
    filter_upwards [ae i,ae j] with r hi hj
    rw [hi,hj,Real.inner_apply,mul_comm]
  let E : Frame (Fin m) := ⟨e,fun i => (t i).1,fun i => (t i).2.1,fun i => (t i).2.2,fun i j => by by_cases h : i=j <;> simpa [h] using gram i j⟩
  refine ⟨m,E,?_⟩
  intro j
  let w := toVec (family j.val) (family_test _)
  let v : V := ⟨w,Submodule.subset_span (mem_range_self j)⟩
  let c := b.repr v
  refine ⟨fun i => c i,?_⟩
  have h := congrArg V.subtype (b.sum_repr v)
  change V.subtype (∑ i, c i • b i) = w at h
  rw [map_sum] at h
  simp only [map_smul] at h
  change (∑ i, c i • g i)=w at h
  have ae_sum : ⇑(∑ i, c i • g i) =ᵐ[volume] (fun r => ∑ i, c i*e i r) := by
    apply (Lp.coeFn_finsetSum _ _).trans
    have eq (i : Fin m) : ⇑(c i • g i) =ᵐ[volume] fun x => c i*e i x := by
      filter_upwards [Lp.coeFn_smul (c i) (g i),ae i] with x hx hy
      exact hx.trans (congrArg (fun a => c i*a) hy)
    exact (eventuallyEq_sum (s:=Finset.univ) (fun i _ => eq i)).trans (Eventually.of_forall fun x => Finset.sum_apply ..)
  rw [h] at ae_sum
  have eq := Measure.eq_of_ae_eq ((vec_ae (family_test j.val)).symm.trans ae_sum)
    (family_test _).1.continuous (continuous_finsetSum _ (fun i _ => continuous_const.mul (t i).1.continuous))
  exact congrFun eq

#print axioms finite_test_frame
end HBL.TypeIIDynamicSelection.QuadraticGalerkinBasis
