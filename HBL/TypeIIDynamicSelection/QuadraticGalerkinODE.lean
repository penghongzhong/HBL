import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! Global finite-dimensional mass-conserving flow on an arbitrary finite time
window. The time interval is independent of the size of the initial vector.
The same construction gives joint dependence on terminal data and time. -/
noncomputable section
open Set Metric
open scoped Topology NNReal InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinODE
variable {ι : Type*} [Fintype ι]
abbrev State (ι : Type*) := ι → ℂ
def mass (z : State ι) : ℝ := ∑ j, ‖z j‖^2
def tangent (V : State ι → State ι) := ∀ z, ∑ j, (star (z j) * V z j).re = 0

private theorem mass_cd : ContDiff ℝ 1 (mass : State ι → ℝ) := by
  unfold mass
  apply ContDiff.sum
  intro j _
  exact (contDiff_apply ℝ ℂ j).norm_sq ℝ

private theorem eq_mass {s : Set ℝ} {X : ℝ → State ι} {V : State ι → State ι}
    (hV : tangent V) {t : ℝ} (d : HasDerivWithinAt X (V (X t)) s t) :
    HasDerivWithinAt (fun v => mass (X v)) 0 s t := by
  have each := hasDerivWithinAt_pi.mp d
  have hx := HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun j _ => (each j).norm_sq)
  apply hx.congr_deriv
  rw [←Finset.mul_sum]
  have e (j : ι) : ⟪X t j,V (X t) j⟫_ℝ = (star (X t j)*V (X t) j).re := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply,mul_comm]
    rfl
  simp_rw [e]
  rw [hV,mul_zero]

private def cutoff (M : ℝ) (z : State ι) : ℝ := 1-Real.smoothTransition (mass z-M)
private def boundedField (M : ℝ) (V : State ι → State ι) (z : State ι) := cutoff M z • V z
private theorem bounded_smooth {V : State ι → State ι} (hV : ContDiff ℝ 1 V) (M : ℝ) :
    ContDiff ℝ 1 (boundedField M V) := by
  have cut : ContDiff ℝ 1 (cutoff (ι:=ι) M) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (mass_cd.sub contDiff_const))
  exact cut.smul hV
private theorem bounded_tangent {V : State ι → State ι} (hV : tangent V) (M : ℝ) :
    tangent (boundedField M V) := by
  intro z
  have each (j : ι) : (star (z j)*boundedField M V z j).re =
      cutoff M z*(star (z j)*V z j).re := by
    simp only [boundedField,Pi.smul_apply,Complex.real_smul]
    rw [← mul_assoc,mul_comm (star _),mul_assoc,Complex.re_ofReal_mul]
  simp_rw [each]
  rw [← Finset.mul_sum,hV,mul_zero]
private theorem mass_of_ball {R : ℝ≥0} {x : State ι} (hx : x ∈ closedBall 0 R) :
    mass x ≤ Fintype.card ι*(R:ℝ)^2 := by
  have h : ‖x‖≤(R:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hx
  calc mass x ≤ ∑ _j : ι, (R:ℝ)^2 := Finset.sum_le_sum (fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x j).trans h) _)
       _ = _ := by simp
theorem norm_of_mass {M : ℝ} (hM : 0≤M) {x : State ι} (h : mass x≤M+1) :
    x ∈ closedBall 0 (M+2) := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by linarith)]
  intro j
  have hj : ‖x j‖^2 ≤ mass x := Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖) (Finset.mem_univ j)
  nlinarith only [h,hj,hM,sq_nonneg (‖x j‖-1)]
private theorem bounded_norm {V : State ι → State ι} (hV : ContDiff ℝ 1 V) {M : ℝ} (hM : 0≤M) :
    ∃ L : ℝ≥0, ∀ z, ‖boundedField M V z‖ ≤ L := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:State ι) (M+2)).bddAbove_image
    ((bounded_smooth hV M).continuous.norm.continuousOn)
  refine ⟨Real.toNNReal C,fun z => ?_⟩
  rcases le_or_gt (mass z) (M+1) with h|h
  · exact (hC (mem_image_of_mem _ (norm_of_mass hM h))).trans (Real.le_coe_toNNReal _)
  · have eq : cutoff M z=0 := by
      simp [cutoff,Real.smoothTransition.one_of_one_le (show 1≤mass z-M by linarith)]
    simp [boundedField,eq]

/-- One continuous flow simultaneously solves the exact coefficient equation on
the whole prescribed slab for all terminal data in an arbitrary closed ball. -/
theorem flow_on_window {V : State ι → State ι} (smooth : ContDiff ℝ 1 V)
    (pres : tangent V) (R : ℝ≥0) {a b t₀ : ℝ} (hab : a<b) (ht : t₀∈Icc a b) :
    ∃ F : State ι × ℝ → State ι, ContinuousOn F (closedBall 0 R ×ˢ Icc a b) ∧
      ∀ z ∈ closedBall (0:State ι) R, F (z,t₀)=z ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun u => F (z,u)) (V (F (z,t))) (Icc a b) t ∧
        mass (F (z,t))=mass z := by
  let M : ℝ := Fintype.card ι*(R:ℝ)^2
  have hM : 0≤M := by dsimp [M]; positivity
  obtain ⟨L,lbound⟩ := bounded_norm smooth hM
  let D : ℝ≥0 := R+L*Real.toNNReal (b-a)
  obtain ⟨K,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:State ι) (D:ℝ)) (bounded_smooth smooth M).locallyLipschitz.locallyLipschitzOn
  let t₁ : Icc a b := ⟨t₀,ht⟩
  have PL : IsPicardLindelof (fun _ => boundedField M V) t₁ 0 D R L K := by
    refine ⟨fun _ _ => lip,fun _ _ => continuousOn_const,fun _ _ z _ => lbound z,?_⟩
    dsimp only [D,t₁,NNReal.coe_add,NNReal.coe_mul]
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)]
    have hh : max (b-t₀) (t₀-a) ≤ b-a := max_le (by linarith [ht.1]) (by linarith [ht.2])
    linarith only [mul_le_mul_of_nonneg_left hh L.coe_nonneg]
  obtain ⟨F,ode,cont⟩ := PL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨F,cont,?_⟩
  intro z hz
  obtain ⟨ini,equ⟩ := ode z hz
  refine ⟨ini,?_⟩
  intro t htime
  have der (u : ℝ) (hu : u∈Icc a b) := eq_mass (bounded_tangent pres M) (equ u hu)
  have const := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun u hu => (der u hu).differentiableWithinAt) (fun u hu => by
      rw [(der u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab u hu)]
      simp) htime ht
  change mass (F (z,t))=mass (F (z,t₀)) at const
  rw [show F (z,t₀)=z from ini] at const
  have leM : mass (F (z,t))≤M := const.le.trans (mass_of_ball hz)
  have one : cutoff M (F (z,t))=1 := by
    simp [cutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr leM)]
  exact ⟨by simpa only [boundedField,one,one_smul] using equ t htime,const⟩

theorem exists_on_window {V : State ι → State ι} (smooth : ContDiff ℝ 1 V) (pres : tangent V)
    {a b t₀ : ℝ} (hab : a<b) (ht : t₀∈Icc a b) (z : State ι) :
    ∃ X : ℝ → State ι, X t₀=z ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt X (V (X t)) (Icc a b) t ∧ mass (X t)=mass z := by
  obtain ⟨F,_,sol⟩ := flow_on_window smooth pres ‖z‖₊ hab ht
  exact ⟨fun u => F (z,u),sol _ (by simp)⟩

/-- A single orbit solves the same unrestricted coefficient ODE for all time.
Mass gives a common compact Lipschitz domain for the uniqueness argument
which glues the solutions on overlapping finite slabs. -/
theorem global_trajectory {V : State ι → State ι} (smooth : ContDiff ℝ 1 V) (pres : tangent V)
    (t₀ : ℝ) (z : State ι) :
    ∃ X : ℝ → State ι, X t₀=z ∧ ∀ t : ℝ, HasDerivAt X (V (X t)) t ∧ mass (X t)=mass z := by
  classical
  let A := fun t : ℝ => 1+|t|+|t₀|
  have pos (t : ℝ) : 0<A t := by dsimp [A]; positivity
  have hi (t : ℝ) : t₀ ∈ Ioo (-A t) (A t) := by
    have h := abs_le.mp (le_refl |t₀|)
    dsimp [A]; constructor <;> linarith [h.1,h.2,abs_nonneg t]
  have self (t : ℝ) : t ∈ Ioo (-A t) (A t) := by
    have h := abs_le.mp (le_refl |t|)
    dsimp [A]; constructor <;> linarith [h.1,h.2,abs_nonneg t₀]
  choose X ini sol using fun t : ℝ => exists_on_window smooth pres
    (show -A t < A t by linarith [pos t]) (Ioo_subset_Icc_self (hi t)) z
  have hM : 0 ≤ mass z := Finset.sum_nonneg (fun j _ => sq_nonneg ‖z j‖)
  let B := closedBall (0:State ι) (mass z+2)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:State ι) (mass z+2)) smooth.locallyLipschitz.locallyLipschitzOn
  have law (t s : ℝ) (hs : s∈Ioo (-A t) (A t)) :
      HasDerivAt (X t) (V (X t s)) s ∧ X t s ∈ B := by
    obtain ⟨hd,hm⟩ := sol t s (Ioo_subset_Icc_self hs)
    exact ⟨hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2),norm_of_mass hM (by linarith only [hm])⟩
  have agree (t s : ℝ) (hs : s∈Ioo (-A t) (A t)) : X s s = X t s := by
    let m := min (A s) (A t)
    have sub1 : Ioo (-m) m ⊆ Ioo (-A s) (A s) := fun x hx =>
      ⟨(neg_le_neg (min_le_left _ _)).trans_lt hx.1,hx.2.trans_le (min_le_left _ _)⟩
    have sub2 : Ioo (-m) m ⊆ Ioo (-A t) (A t) := fun x hx =>
      ⟨(neg_le_neg (min_le_right _ _)).trans_lt hx.1,hx.2.trans_le (min_le_right _ _)⟩
    have inside (y : ℝ) (p : y∈Ioo (-A s) (A s)) (q : y∈Ioo (-A t) (A t)) : y∈Ioo (-m) m :=
      ⟨neg_lt.mp (lt_min (neg_lt.mp p.1) (neg_lt.mp q.1)),lt_min p.2 q.2⟩
    exact ODE_solution_unique_of_mem_Ioo (v:=fun _ => V) (s:=fun _ => B)
      (fun _ _ => hK) (inside t₀ (hi s) (hi t))
      (fun x hx => law s x (sub1 hx)) (fun x hx => law t x (sub2 hx))
      ((ini s).trans (ini t).symm) (inside s (self s) hs)
  refine ⟨fun t => X t t,ini t₀,fun t => ?_⟩
  refine ⟨(law t t (self t)).1.congr_of_eventuallyEq ?_,(sol t t (Ioo_subset_Icc_self (self t))).2⟩
  filter_upwards [isOpen_Ioo.mem_nhds (self t)] with s hs using agree t s hs

#print axioms global_trajectory
#print axioms flow_on_window
#print axioms exists_on_window
#print axioms norm_of_mass
end HBL.TypeIIDynamicSelection.QuadraticGalerkinODE
