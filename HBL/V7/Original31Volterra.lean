module
public import HBL.V7.Original31Unique
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Weighted terminal Green operator. The domain D carries two extra spatial
derivatives relative to E in the intended application. The right hand side is
rotated before applying the real-linear propagator. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item31.Frame
variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ} {a M C K : ℝ} {g : ℝ → D} (H : Frame D E T)

theorem derivative_bound (h : Source g T a M) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (p : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ‖H.propagate t r‖ ≤ C)
    (b : ∀ t ∈ Icc 0 T, ‖H.A t‖ ≤ K) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    r*‖deriv (fun s => H.j (H.solution g s)) r‖ ≤
      (‖H.j‖ + T*K*C/a)*M*r^a := by
  have he := H.energy h (Ioo_subset_Ioc_self hr) hc p
  have hA := ((H.A r).le_opNorm _).trans
    (mul_le_mul (b r (Ioo_subset_Icc_self hr)) he (norm_nonneg _) hk)
  have hJ := (H.j.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h.bound r (Ioo_subset_Ioc_self hr)) (norm_nonneg _))
  rw [(H.deriv_solution h hr).deriv]
  calc
    _ ≤ r*(K*(C*M*r^a/a) + ‖H.j‖*(M*r^(a-1))) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hJ)) hr.1.le
    _ = r*(K*(C*M*r^a/a)) + ‖H.j‖*M*r^a := by
      rw [mul_add,Real.rpow_sub_one hr.1.ne']
      congr 1
      calc
        _ = ‖H.j‖*M*(r*(r^a/r)) := by ring
        _ = _ := by rw [mul_div_cancel₀ _ hr.1.ne']
    _ ≤ T*(K*(C*M*r^a/a)) + ‖H.j‖*M*r^a :=
      add_le_add_left (mul_le_mul_of_nonneg_right hr.2.le
        (mul_nonneg hk (div_nonneg (mul_nonneg (mul_nonneg hc h.size)
          (Real.rpow_nonneg hr.1.le _)) h.pos.le))) _
    _ = _ := by ring

variable [CompleteSpace E]

/-- The constant controlling the propagator is chosen independently of the
source and the order a. Existence and uniqueness hold on the full interval;
the time derivative is taken in the weaker space on its interior. -/
theorem original31_corrected (L : Extension H) (hT : 0 < T) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    (∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ‖H.propagate t r‖ ≤ C) ∧
    (∀ t ∈ Icc 0 T, ‖H.A t‖ ≤ K) ∧
    ∀ (g : ℝ → D) (a M : ℝ), Source g T a M →
      H.IsSolution g (H.solution g) ∧
      (∀ w, H.IsSolution g w → EqOn w (H.solution g) (Icc 0 T)) ∧
      (∀ t ∈ Ioc 0 T,
        H.solution g t = ∫ r in (0:ℝ)..t, H.propagate t r (g r)) ∧
      (∀ t ∈ Ioc 0 T, ‖H.solution g t‖ ≤ C*M*t^a/a) ∧
      (∀ t ∈ Ioo 0 T, t*‖deriv (fun s => H.j (H.solution g s)) t‖ ≤
        (‖H.j‖ + T*K*C/a)*M*t^a) := by
  obtain ⟨C,K,_,hc,hk,_,p,b,_⟩ := H.bounds
  refine ⟨C,K,hc,hk,p,b,?_⟩
  intro g a M h
  have hz : H.IsSolution g (H.solution g) :=
    ⟨by simp [solution,prim], H.continuous_solution h hT, fun _ hr => H.deriv_solution h hr⟩
  exact ⟨hz,fun _ hw => H.unique L hw hz,fun _ ht => H.formula h ht,
    fun _ ht => H.energy h ht hc.le p,
    fun _ ht => H.derivative_bound h hc.le hk.le p b ht⟩

#print axioms derivative_bound
#print axioms original31_corrected
end HBL.V7.Item31.Frame

