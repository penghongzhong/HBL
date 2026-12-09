import HBL.TypeIIDynamicSelection.CriticalHartreeEnvelope
import Mathlib.Analysis.Calculus.MeanValue

/-! Critical-norm Taylor estimates for the true focusing Hartree potential
and its physical force paired against an arbitrary radial energy direction. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace HBL.TypeIIDynamicSelection.CriticalHartreeTaylor
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit
open RadialHartreePotentialEnergy HartreeBackgroundRemainder MovingHartreeWork CriticalHartreeEnvelope

def pair (v d g : ℝ → ℂ) := ∫ z, halfBackground v d g z ∂rayMeasure.prod rayMeasure

theorem pair_smul_left (v d g : ℝ → ℂ) (s : ℝ) :
    pair v (fun r => s • d r) g = s*pair v d g := by
  have hi (z) : halfBackground v (fun r => s • d r) g z = s*halfBackground v d g z := by
    unfold halfBackground
    simp only [real_inner_smul_left,real_inner_smul_right]
    ring
  simp only [pair,hi,integral_const_mul]

theorem pair_smul_right (v d g : ℝ → ℂ) (s : ℝ) :
    pair v d (fun r => s • g r) = s*pair v d g := by
  have hi (z) : halfBackground v d (fun r => s • g r) z = s*halfBackground v d g z := by
    unfold halfBackground
    simp only [real_inner_smul_right]
    ring
  simp only [pair,hi,integral_const_mul]

theorem hessian_bound {v : RayL2} (d g : RayL2) {M : ℝ} (hv : ‖v‖≤M) :
    |pair (rayField v) (rayField d) (rayField g)| ≤
      (7*cost (max 1 M))*‖d‖*‖g‖ := by
  let D := direction d
  let G := direction g
  let E := cover v D G
  have hs := kernel_cover (hv.trans (le_max_right 1 M))
    ((direction_norm d).trans (le_max_left 1 M)) ((direction_norm g).trans (le_max_left 1 M))
  have B (r : ℝ) := cover_bounds v D G r
  have bound (z) : ‖halfBackground (rayField v) (rayField D) (rayField G) z‖≤7*envelope E z :=
    background_bound (fun r => (B r).1) (fun r => (B r).2.1) (fun r => (B r).2.2) z
  have i7 : Integrable (fun z => 7*envelope E z) (rayMeasure.prod rayMeasure) := hs.1.const_mul 7
  have hi := i7.mono' (background_meas (field_meas v) (field_meas D) (field_meas G)).aestronglyMeasurable
    (Eventually.of_forall bound)
  have b : |pair (rayField v) (rayField D) (rayField G)| ≤ 7*cost (max 1 M) := by
    calc
      _ ≤ ∫ z, ‖halfBackground (rayField v) (rayField D) (rayField G) z‖ ∂rayMeasure.prod rayMeasure :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, 7*envelope E z ∂rayMeasure.prod rayMeasure := integral_mono hi.norm i7 bound
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hs.2 (by norm_num)
  calc
    _ = ‖d‖*‖g‖*|pair (rayField v) (rayField D) (rayField G)| := by
      conv_lhs => rw [field_direction d,field_direction g,pair_smul_left,pair_smul_right]
      simp only [abs_mul,abs_of_nonneg (norm_nonneg _)]
      ring
    _ ≤ ‖d‖*‖g‖*(7*cost (max 1 M)) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

/-- The measured nonlinear force differs from the full linearized force
by a term quadratic in the perturbation, uniformly on energy balls. -/
theorem force_taylor {v g : RayL2} (d : RayL2) {M : ℝ} (hv : ‖v‖≤M) (hg : ‖g‖≤1) :
    |backgroundWork (rayField v) (rayField d) (rayField g)| ≤
      (120*cost (max 1 M))*‖g‖^2*‖d‖ := by
  let D := direction d
  let G := direction g
  let E := cover v D G
  have hs := kernel_cover (hv.trans (le_max_right 1 M))
    ((direction_norm d).trans (le_max_left 1 M)) ((direction_norm g).trans (le_max_left 1 M))
  have B (r : ℝ) := cover_bounds v D G r
  have bg (r : ℝ) : ‖rayField g r‖≤‖g‖*E r := by
    calc
      _ = ‖g‖*‖rayField G r‖ := by
        rw [congrFun (field_direction g) r,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (B r).2.2 (norm_nonneg _)
  have h := quadratic_background_work (norm_nonneg g) hg (field_meas v) (field_meas g) (field_meas D)
    hs.1 (fun r => (B r).1) bg (fun r => (B r).2.1)
  calc
    _ = ‖d‖*|backgroundWork (rayField v) (rayField D) (rayField g)| := by
      conv_lhs => rw [field_direction d,background_velocity_smul]
      rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖d‖*(120*‖g‖^2*cost (max 1 M)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))) (norm_nonneg _)
    _ = _ := by ring

/-- The force is locally Lipschitz from critical radial energy to its dual. -/
theorem force_difference {v g : RayL2} (d : RayL2) {M : ℝ} (hv : ‖v‖≤M) (hg : ‖g‖≤1) :
    |work (nonlinDiff (rayField v) (rayField g)) (rayField d)| ≤
      (127*cost (max 1 M))*‖g‖*‖d‖ := by
  have h := hessian_bound d g hv
  have t := force_taylor d hv hg
  let P := pair (rayField v) (rayField d) (rayField g)
  let F := work (nonlinDiff (rayField v) (rayField g)) (rayField d)
  change |P-F|≤_ at t
  change |P|≤_ at h
  change |F|≤_
  have major : ‖g‖^2≤‖g‖ := by nlinarith only [mul_nonneg (norm_nonneg g) (sub_nonneg.mpr hg)]
  calc
    _ = |P-(P-F)| := by ring_nf
    _ ≤ |P|+|P-F| := abs_sub _ _
    _ ≤ _ := by
      have X := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left major
        (show 0≤120*cost (max 1 M) by have := cost_nonneg (max 1 M); positivity)) (norm_nonneg d)
      nlinarith only [h,t,X]

private theorem potential_line {v g : RayL2} {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    HasDerivAt (fun t => relativePotential (rayField v) (fun r => t • rayField g r))
      (-work (nonlinDiff (rayField v) (fun r => s • rayField g r)) (rayField g)) s := by
  let E := cover v g g
  have iE := (kernel_cover (a:=v) (b:=g) (c:=g) (M:=max ‖v‖ ‖g‖)
    (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)).1
  have scaled (z) : envelope (fun r => 3*E r) z=3^8*envelope E z := by unfold envelope; ring
  have i3 : Integrable (envelope (fun r => 3*E r)) (rayMeasure.prod rayMeasure) := by
    simpa only [funext scaled] using iE.const_mul ((3:ℝ)^8)
  have B (r : ℝ) := cover_bounds v g g r
  have nn (r : ℝ) : 0≤E r := (norm_nonneg _).trans (B r).1
  have near : Ioo (-2:ℝ) 2 ∈ 𝓝 s := Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  have sb (a : ℝ) (ha : a∈Ioo (-2:ℝ) 2) (r : ℝ) : ‖a • rayField g r‖≤2*E r := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (abs_le.mpr ⟨ha.1.le,ha.2.le⟩) (B r).2.1 (norm_nonneg _) (by norm_num)
  apply relative_potential_error_derivative (rayField v) (field_meas v) near i3
    (g':=fun _ => rayField g)
  · exact fun a _ => (field_meas g).const_smul a
  · exact field_meas g
  · intro r
    linarith [(B r).1,nn r]
  · intro a ha r
    linarith [sb a ha r,nn r]
  · intro a ha r
    exact (norm_add_le _ _).trans (by linarith [(B r).1,sb a ha r])
  · intro _ _ r
    linarith [(B r).2.1,nn r]
  · intro a _ r
    simpa using (hasDerivAt_id a).smul_const (rayField g r)

/-- The potential remainder after removal of the true physical Hessian
is cubic in the critical energy norm, including for infinite-mass fields. -/
theorem potential_taylor {v g : RayL2} {M : ℝ} (hv : ‖v‖≤M) (hg : ‖g‖≤1) :
    |relativePotential (rayField v) (rayField g)+
      (1/2:ℝ)*pair (rayField v) (rayField g) (rayField g)| ≤
      (120*cost (max 1 M))*‖g‖^3 := by
  let H := pair (rayField v) (rayField g) (rayField g)
  let F := fun t : ℝ => relativePotential (rayField v) (fun r => t • rayField g r)+t^2/2*H
  let D := fun t : ℝ => backgroundWork (rayField v) (rayField g) (rayField (t • g))
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    apply ((potential_line (v:=v) (g:=g) ht).add ((((hasDerivAt_id t).pow 2).div_const 2).mul_const H)).congr_deriv
    change -work _ _+_=pair _ _ _-work _ _
    rw [field_smul,pair_smul_right]
    dsimp [H]
    ring
  have bound (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖D t‖≤(120*cost (max 1 M))*‖g‖^3 := by
    have sm : ‖t • g‖ ≤ ‖g‖ := by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have h := force_taylor (g:=t • g) g hv (sm.trans hg)
    calc
      _ ≤ (120*cost (max 1 M))*‖t • g‖^2*‖g‖ := h
      _ ≤ (120*cost (max 1 M))*‖g‖^2*‖g‖ := by
        have hn := cost_nonneg (max 1 M)
        gcongr
      _ = _ := by ring
  have est := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t ht => (hd t ht).hasDerivWithinAt) bound
  have f0 : F 0=0 := by simp [F,relativePotential]
  have f1 : F 1=relativePotential (rayField v) (rayField g)+(1/2:ℝ)*H := by simp [F]
  simpa only [f0,f1,sub_zero,Real.norm_eq_abs] using est

#print axioms force_difference
#print axioms potential_taylor
end HBL.TypeIIDynamicSelection.CriticalHartreeTaylor
