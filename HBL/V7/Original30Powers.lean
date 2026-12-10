module
public import HBL.V7.Original41ClosedGraph
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.V7.Item30
abbrev X := EuclideanSpace ℝ (Fin 3)

def base (r : ℝ) := (r^2)⁻¹
def part (s : Set ℝ) (x : X) := s.indicator base ‖x‖

theorem cutoff {s : Set ℝ} (hs : MeasurableSet s) {p : ℝ} (hp : 0 < p)
    (hi : IntegrableOn (fun t : ℝ => t^((2:ℝ)-2*p)) (s ∩ Ioi 0)) :
    MemLp (part s) (ENNReal.ofReal p) volume := by
  have hm : Measurable (part s) :=
    ((show Measurable base by unfold base; fun_prop).indicator hs).comp measurable_norm
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  apply (integrable_fun_norm_addHaar volume (f := fun r => ‖s.indicator base r‖^p)).2
  have hi' : IntegrableOn (s.indicator (fun t : ℝ => t^((2:ℝ)-2*p))) (Ioi 0) :=
    (integrableOn_indicator_iff hs.nullMeasurableSet).mpr hi
  apply hi'.congr_fun _ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  simp only [X,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul]
  by_cases h : r ∈ s
  · rw [indicator_of_mem h,indicator_of_mem h,base,Real.norm_of_nonneg (by positivity),
        Real.inv_rpow (sq_nonneg r),← Real.rpow_natCast_mul hr'.le,
        Real.rpow_sub hr', Real.rpow_two,div_eq_mul_inv]
    norm_num
  · rw [indicator_of_notMem h,indicator_of_notMem h,norm_zero,Real.zero_rpow hp.ne',mul_zero]

def near := part (Iic 1)
def far := part (Ioi 1)

theorem near_lp : MemLp near (ENNReal.ofReal (6/5)) volume := by
  apply cutoff measurableSet_Iic (by norm_num)
  rw [inter_comm,Ioi_inter_Iic]
  exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num :
    (-1:ℝ) < 2-2*(6/5))).1

theorem far_lp : MemLp far (ENNReal.ofReal 3) volume := by
  apply cutoff measurableSet_Ioi (by norm_num)
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (2:ℝ)-2*3 < -1) one_pos).mono_set
    inter_subset_left

#print axioms near_lp
#print axioms far_lp

def size (f : X → ℝ) (p : ℝ) := (∫ y, ‖f y‖ ^ p) ^ (1/p)
theorem size_nonneg (f : X → ℝ) (p : ℝ) : 0 ≤ size f p :=
  Real.rpow_nonneg (integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg (f y)) p)) _
def kernel (x : X) := (‖x‖^2)⁻¹
def potential (f : X → ℝ) (x : X) := ∫ y, kernel (y-x)*f y

theorem translated {p q : ℝ} (h : Real.HolderConjugate p q)
    {u f : X → ℝ} (hu : MemLp u (ENNReal.ofReal p) volume)
    (hf : MemLp f (ENNReal.ofReal q) volume) (x : X) :
    Integrable (fun y => u (y-x)*f y) ∧
      ‖∫ y, u (y-x)*f y‖ ≤ size u p * size f q := by
  have := h.ennrealOfReal
  have hx := hu.comp_measurePreserving (measurePreserving_sub_right volume x)
  refine ⟨hx.integrable_mul hf,?_⟩
  have hh := integral_mul_norm_le_Lp_mul_Lq h hx hf
  simp only [Function.comp_apply] at hh
  have hs : (∫ y, ‖u (y-x)‖ ^ p) = ∫ y, ‖u y‖ ^ p :=
    integral_sub_right_eq_self (fun y => ‖u y‖ ^ p) x
  rw [hs] at hh
  apply le_trans (norm_integral_le_integral_norm _)
  simp only [norm_mul]
  exact hh

theorem potential_bound {f : X → ℝ}
    (h₁ : MemLp f (ENNReal.ofReal (3/2)) volume)
    (h₂ : MemLp f (ENNReal.ofReal 6) volume) (x : X) :
    Integrable (fun y => kernel (y-x)*f y) ∧
    ‖potential f x‖ ≤ size near (6/5)*size f 6 + size far 3*size f (3/2) := by
  obtain ⟨i,b⟩ := translated (by rw [Real.holderConjugate_iff]; norm_num) near_lp h₂ x
  obtain ⟨j,c⟩ := translated (by rw [Real.holderConjugate_iff]; norm_num) far_lp h₁ x
  have h : (fun y => kernel (y-x)*f y) =
      fun y => near (y-x)*f y + far (y-x)*f y := by
    funext y
    rw [← add_mul]
    by_cases he : ‖y-x‖ ≤ 1
    · simp [near,far,part,base,kernel,he,not_lt.mpr he]
    · simp [near,far,part,base,kernel,he,lt_of_not_ge he]
  unfold potential
  rw [h,integral_add i j]
  exact ⟨i.add j,(norm_add_le _ _).trans (add_le_add b c)⟩

#print axioms translated
#print axioms potential_bound

variable {D Y Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

structure Input (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  f : D →ₗ[ℝ] X → ℝ
  low : ∀ x, MemLp (f x) (ENNReal.ofReal (3/2)) volume
  high : ∀ x, MemLp (f x) (ENNReal.ofReal 6) volume
  bound : ∀ x, size (f x) (3/2) ≤ ‖x‖ ∧ size (f x) 6 ≤ ‖x‖

namespace Input
variable (H : Input D)
omit [CompleteSpace D] in
theorem row (x : X) : ∃ L : D →L[ℝ] ℝ, ∀ u, potential (H.f u) x = L u := by
  have hi (u : D) := (potential_bound (H.low u) (H.high u) x).1
  let f : D →ₗ[ℝ] ℝ := {
    toFun := fun u => potential (H.f u) x
    map_add' := by
      intro u v
      simp only [potential,map_add,Pi.add_apply,mul_add]
      exact integral_add (hi u) (hi v)
    map_smul' := by
      intro c u
      simp only [potential,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      have he (y : X) : kernel (y-x)*(c*H.f u y) = c*(kernel (y-x)*H.f u y) :=
        mul_left_comm _ _ _
      simp_rw [he,integral_const_mul] }
  have h (u : D) : ‖f u‖ ≤ (size near (6/5)+size far 3)*‖u‖ := by
    refine (potential_bound (H.low u) (H.high u) x).2.trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (H.bound u).2 (size_nonneg _ _))
      (mul_le_mul_of_nonneg_left (H.bound u).1 (size_nonneg _ _))
  exact ⟨f.mkContinuous _ h,fun _ => rfl⟩

/-- The output satisfies weak test identities. Only qualitative membership
and an absolutely convergent test integral are requested; no norm estimates
are included, and linearity is a consequence of the test identities. -/
structure WeakTests (H : Input D) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ι : Type*) where
  out : D → Y
  test : ι → Y →L[ℝ] ℝ
  sep : ∀ a b, (∀ i, test i a = test i b) → a = b
  phi : ι → X → ℝ
  integrable : ∀ i u, Integrable (fun x => phi i x * potential (H.f u) x)
  weak : ∀ i u, test i (out u) = ∫ x, phi i x * potential (H.f u) x

theorem bounded {ι : Type*} (W : WeakTests H Y ι) :
    ∃ T : D →L[ℝ] Y, ∀ u, T u = W.out u := by
  choose L hL using H.row
  apply Item41.lift_linear W.test W.sep W.out
  intro i
  let R := fun x => W.phi i x • L x
  have hi (u : D) : Integrable (fun x => R x u) := by
    change Integrable (fun x => W.phi i x * L x u)
    simp_rw [← hL]
    exact W.integrable i u
  obtain ⟨l,hl⟩ := Item41.lift_integral volume R hi
  refine ⟨l,fun u => ?_⟩
  rw [W.weak]
  simp_rw [hL]
  exact hl u

theorem original30_corrected {ι κ : Type*} (G : WeakTests H Y ι) (B : WeakTests H Z κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u x, Integrable (fun y => kernel (y-x)*H.f u y) ∧
      ‖potential (H.f u) x‖ + ‖G.out u‖ + ‖B.out u‖ ≤ C*‖u‖ := by
  obtain ⟨g,hg⟩ := H.bounded G
  obtain ⟨b,hb⟩ := H.bounded B
  have hn : 0 ≤ size near (6/5) := size_nonneg _ _
  have hf : 0 ≤ size far 3 := size_nonneg _ _
  refine ⟨size near (6/5)+size far 3+‖g‖+‖b‖+1,by positivity,?_⟩
  intro u x
  obtain ⟨i,h⟩ := potential_bound (H.low u) (H.high u) x
  refine ⟨i,?_⟩
  rw [← hg,← hb]
  have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_left (H.bound u).2 hn)
    (mul_le_mul_of_nonneg_left (H.bound u).1 hf))
  linarith only [h',g.le_opNorm u,b.le_opNorm u,norm_nonneg u]

#print axioms row
#print axioms bounded
#print axioms original30_corrected
end Input
end HBL.V7.Item30

