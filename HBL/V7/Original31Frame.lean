module
public import HBL.V7.Original31Kernel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item31
variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ}

/-- Real-linear evolution in a strong space with generator in a weaker space.
Time is measured from the terminal endpoint. The inverse group on the weaker
space is needed for uniqueness, but not existence. -/
structure Frame (D E : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) where
  j : D →L[ℝ] E
  inj : Function.Injective j
  U : ℝ → D →L[ℝ] D
  V : ℝ → D →L[ℝ] D
  A : ℝ → D →L[ℝ] E
  cU : Continuous (fun p : ℝ × D => U p.1 p.2)
  cV : Continuous (fun p : ℝ × D => V p.1 p.2)
  cA : ∀ x, ContinuousOn (fun t => A t x) (Icc 0 T)
  uv : ∀ t ∈ Icc 0 T, ∀ x, U t (V t x) = x
  vu : ∀ t ∈ Icc 0 T, ∀ x, V t (U t x) = x
  evol : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => j (U s x)) (A t (U t x)) t

namespace Frame
variable (H : Frame D E T)

def propagate (t s : ℝ) : D →L[ℝ] D := (H.U t).comp (H.V s)
def pull (g : ℝ → D) (s : ℝ) := H.V s (g s)
def prim (g : ℝ → D) (t : ℝ) := ∫ s in (0:ℝ)..t, H.pull g s
def solution (g : ℝ → D) (t : ℝ) := H.U t (H.prim g t)

theorem bounds : ∃ C K B : ℝ, 0 < C ∧ 0 < K ∧ 0 < B ∧
    (∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ‖H.propagate t r‖ ≤ C) ∧
    (∀ t ∈ Icc 0 T, ‖H.A t‖ ≤ K) ∧
    (∀ t ∈ Icc 0 T, ‖H.V t‖ ≤ B) := by
  obtain ⟨P,hP,p⟩ := compact_bound (W := H.U) (T := T)
    (fun x => (H.cU.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn)
  obtain ⟨B,hB,b⟩ := compact_bound (W := H.V) (T := T)
    (fun x => (H.cV.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn)
  obtain ⟨K,hK,k⟩ := compact_bound H.cA
  refine ⟨P*B,K,B,mul_pos hP hB,hK,hB,?_,k,b⟩
  intro t ht r hr
  exact ((H.U t).opNorm_comp_le (H.V r)).trans
    (mul_le_mul (p t ht) (b r hr) (norm_nonneg _) hP.le)

variable {g : ℝ → D} {a M : ℝ}

structure Source (g : ℝ → D) (T a M : ℝ) : Prop where
  pos : 0 < a
  size : 0 ≤ M
  cont : ContinuousOn g (Ioc 0 T)
  bound : ∀ r ∈ Ioc 0 T, ‖g r‖ ≤ M*r^(a-1)

omit [CompleteSpace D] in
theorem pull_cont (h : Source g T a M) :
    ContinuousOn (H.pull g) (Ioc 0 T) :=
  H.cV.comp_continuousOn (continuousOn_id.prodMk h.cont)

theorem pull_integrable (h : Source g T a M) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntervalIntegrable (H.pull g) volume 0 t := by
  obtain ⟨_,_,B,_,_,hB,_,_,b⟩ := H.bounds
  have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  refine (primitive_bound (M := B*M) h.pos ht.1 ((H.pull_cont h).mono sub) ?_).1
  intro r hr
  have hr' := sub hr
  rw [mul_assoc]
  exact ((H.V r).le_opNorm (g r)).trans
    (mul_le_mul (b r (Ioc_subset_Icc_self hr')) (h.bound r hr') (norm_nonneg _) hB.le)

theorem formula (h : Source g T a M) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    H.solution g t = ∫ r in (0:ℝ)..t, H.propagate t r (g r) :=
  ((H.U t).intervalIntegral_comp_comm (H.pull_integrable h ht)).symm

theorem energy (h : Source g T a M) {t : ℝ} (ht : t ∈ Ioc 0 T) {C : ℝ} (hC : 0 ≤ C)
    (p : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ‖H.propagate t r‖ ≤ C) :
    ‖H.solution g t‖ ≤ C*M*t^a/a := by
  rw [H.formula h ht]
  have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hc : ContinuousOn (fun r => H.propagate t r (g r)) (Ioc 0 t) :=
    (H.U t).continuous.comp_continuousOn ((H.pull_cont h).mono sub)
  refine (primitive_bound (M := C*M) h.pos ht.1 hc ?_).2
  intro r hr
  have hr' := sub hr
  rw [mul_assoc]
  exact ((H.propagate t r).le_opNorm (g r)).trans
    (mul_le_mul (p t (Ioc_subset_Icc_self ht) r (Ioc_subset_Icc_self hr'))
      (h.bound r hr') (norm_nonneg _) hC)

theorem continuous_solution (h : Source g T a M) (hT : 0 < T) :
    ContinuousOn (H.solution g) (Icc 0 T) := by
  have hi : IntegrableOn (H.pull g) (uIcc 0 T) := by
    rw [uIcc_of_le hT.le,integrableOn_Icc_iff_integrableOn_Ioc]
    exact (H.pull_integrable h ⟨hT,le_rfl⟩).1
  have hc : ContinuousOn (H.prim g) (Icc 0 T) := by
    rw [← uIcc_of_le hT.le]
    exact intervalIntegral.continuousOn_primitive_interval hi
  exact H.cU.comp_continuousOn (continuousOn_id.prodMk hc)

theorem deriv_solution (h : Source g T a M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => H.j (H.solution g r)) (H.A t (H.solution g t) + H.j (g t)) t := by
  have hc := (H.pull_cont h).mono Ioo_subset_Ioc_self
  have hp : HasDerivAt (H.prim g) (H.pull g t) t :=
    intervalIntegral.integral_hasDerivAt_right (H.pull_integrable h (Ioo_subset_Ioc_self ht))
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hh := moving_apply (R := fun s => H.j.comp (H.U s))
    (H.j.continuous.comp H.cU) hp (H.evol t ht (H.prim g t))
  rw [add_comm,ContinuousLinearMap.comp_apply,pull,H.uv t (Ioo_subset_Icc_self ht)] at hh
  exact hh

#print axioms bounds
#print axioms formula
#print axioms energy
#print axioms continuous_solution
#print axioms deriv_solution
end Frame
end HBL.V7.Item31

