import HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
import HBL.TypeIIDynamicSelection.QuadraticLensDynamics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Physical work identity in the quadratic lens. The moving-reference
contribution is an explicit differentiated symmetric Hartree double integral. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.MovingHartreeWork
open HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
open HBL.TypeIIDynamicSelection.QuadraticLensDynamics

def halfBackground (v d g : ℝ → ℂ) (z : ℝ × ℝ) : ℝ :=
  kernel z * ((2*⟪v z.1,d z.1⟫_ℝ * ⟪v z.1,g z.1⟫_ℝ + ‖v z.1‖^2 * ⟪d z.1,g z.1⟫_ℝ) * ‖v z.2‖^4 +
    (‖v z.1‖^2*⟪v z.1,g z.1⟫_ℝ) * (4*(‖v z.2‖^2*⟪v z.2,d z.2⟫_ℝ)))

theorem background_bound {v d g : ℝ → ℂ} {E : ℝ → ℝ}
    (hv : ∀ r, ‖v r‖ ≤ E r) (hd : ∀ r, ‖d r‖ ≤ E r) (hg : ∀ r, ‖g r‖ ≤ E r)
    (z : ℝ × ℝ) : ‖halfBackground v d g z‖ ≤ 7*envelope E z := by
  have h1 := (norm_nonneg _).trans (hv z.1)
  have h2 := (norm_nonneg _).trans (hv z.2)
  have hinner {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖⟪a,b⟫_ℝ‖ ≤ R^2 := by
    rw [pow_two]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have hh {a b : ℝ} : ‖a+b‖ ≤ ‖a‖+‖b‖ := norm_add_le _ _
  unfold halfBackground envelope
  rw [norm_mul,Real.norm_eq_abs (kernel z)]
  calc
    _ ≤ |kernel z| * ((2*(E z.1)^2 * (E z.1)^2 + (E z.1)^2 * (E z.1)^2) * (E z.2)^4 +
      ((E z.1)^2*(E z.1)^2) * (4*((E z.2)^2*(E z.2)^2))) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply hh.trans
      rw [norm_mul,norm_mul]
      apply add_le_add
      · apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
        · apply hh.trans
          simp only [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
            Real.norm_of_nonneg (sq_nonneg _)]
          gcongr
          · exact hinner (hv _) (hd _)
          · exact hinner (hv _) (hg _)
          · exact hv _
          · exact hinner (hd _) (hg _)
        · rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖v z.2‖^4)]
          gcongr
          exact hv _
      · simp only [norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
        gcongr
        · exact hv _
        · exact hinner (hv _) (hg _)
        · exact hv _
        · exact hinner (hv _) (hd _)
    _ = _ := by ring

theorem background_meas {v d g : ℝ → ℂ} (hv : Measurable v) (hd : Measurable d)
    (hg : Measurable g) : Measurable (halfBackground v d g) := by
  unfold halfBackground kernel HBL.Modulation.AffineTail.hartreeRadialLog
  fun_prop

def work (v y : ℝ → ℂ) : ℝ := ∫ r, r^2 * ⟪v r,y r⟫_ℝ ∂rayMeasure

def nonlinDiff (v g : ℝ → ℂ) (r : ℝ) :=
  complexRadialHartreeNonlinearity (fun y => v y+g y) r - complexRadialHartreeNonlinearity v r

def backgroundWork (v d g : ℝ → ℂ) : ℝ :=
  (∫ z, halfBackground v d g z ∂rayMeasure.prod rayMeasure) - work (nonlinDiff v g) d

/-- Both the background and error move. The background power uses the
complete original convolution at all source radii. -/
theorem moving_relative_potential_derivative
    (v g d e : ℝ → ℝ → ℂ) {t : ℝ} {J : Set ℝ} (ht : J ∈ 𝓝 t)
    {E : ℝ → ℝ} (hE : Integrable (envelope E) (rayMeasure.prod rayMeasure))
    (mv : ∀ a ∈ J, Measurable (v a)) (mg : ∀ a ∈ J, Measurable (g a))
    (md : Measurable (d t)) (me : Measurable (e t))
    (bv : ∀ a ∈ J, ∀ r, ‖v a r‖ ≤ E r) (bg : ∀ a ∈ J, ∀ r, ‖g a r‖ ≤ E r)
    (bd : ∀ a ∈ J, ∀ r, ‖d a r‖ ≤ E r) (be : ∀ a ∈ J, ∀ r, ‖e a r‖ ≤ E r)
    (bW : ∀ a ∈ J, ∀ r, ‖v a r + g a r‖ ≤ E r) (bD : ∀ a ∈ J, ∀ r, ‖d a r + e a r‖ ≤ E r)
    (hv : ∀ a ∈ J, ∀ r, HasDerivAt (fun s => v s r) (d a r) a)
    (hg : ∀ a ∈ J, ∀ r, HasDerivAt (fun s => g s r) (e a r) a) :
    HasDerivAt (fun s => relativePotential (v s) (g s))
      (-work (nonlinDiff (v t) (g t)) (e t) + backgroundWork (v t) (d t) (g t)) t := by
  let W := fun a r => v a r + g a r
  let D := fun a r => d a r + e a r
  let F := fun a => half (v a) (g a)
  let B := fun a => halfBackground (v a) (d a) (g a)
  let DF := fun a z => B a z + half (v a) (e a) z
  have htJ := mem_of_mem_nhds ht
  have mW (a : ℝ) (ha : a ∈ J) : Measurable (W a) := (mv a ha).add (mg a ha)
  have hW := potential_energy_derivative (v:=W) (v':=D) ht hE mW (md.add me) bW bD
    (fun a ha r => (hv a ha r).add (hg a ha r))
  have hV := potential_energy_derivative ht hE mv md bv bd hv
  have hi {z w : ℝ → ℂ} (mz : Measurable z) (mw : Measurable w)
      (bz : ∀ r, ‖z r‖ ≤ E r) (bw : ∀ r, ‖w r‖ ≤ E r) :
      Integrable (half z w) (rayMeasure.prod rayMeasure) :=
    hE.mono' (half_meas mz mw).aestronglyMeasurable (Eventually.of_forall (half_bound bz bw))
  have hBi : Integrable (B t) (rayMeasure.prod rayMeasure) :=
    (hE.const_mul 7).mono' (background_meas (mv t htJ) md (mg t htJ)).aestronglyMeasurable
      (Eventually.of_forall (background_bound (bv t htJ) (bd t htJ) (bg t htJ)))
  have hVi := hi (mv t htJ) me (bv t htJ) (be t htJ)
  have hder (a : ℝ) (ha : a ∈ J) (z : ℝ × ℝ) : HasDerivAt (fun s => F s z) (DF a z) a := by
    have h := (((((hv a ha z.1).norm_sq).mul ((hv a ha z.1).inner ℝ (hg a ha z.1))).const_mul
      (kernel z)).mul (quartic_jet (hv a ha z.2)))
    apply h.congr_deriv
    dsimp [DF,B,F,halfBackground,half]
    ring
  have hFi (a : ℝ) (ha : a ∈ J) := hi (mv a ha) (mg a ha) (bv a ha) (bg a ha)
  have hdom (a : ℝ) (ha : a ∈ J) (z : ℝ × ℝ) : ‖DF a z‖ ≤ 8*envelope E z := by
    apply (norm_add_le _ _).trans
    linarith [background_bound (bv a ha) (bd a ha) (bg a ha) z, half_bound (bv a ha) (be a ha) z,
      show B a z = halfBackground (v a) (d a) (g a) z from rfl]
  obtain ⟨_,hPair⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=rayMeasure.prod rayMeasure)
    (F:=F) (F':=DF) ht (Filter.Eventually.mono ht fun a ha => (hFi a ha).aestronglyMeasurable) (hFi t htJ)
    (hBi.add hVi).aestronglyMeasurable (Eventually.of_forall fun z a ha => hdom a ha z)
    (hE.const_mul 8) (Eventually.of_forall fun z a ha => hder a ha z)
  have hdv : HasDerivAt (fun s => work (complexRadialHartreeNonlinearity (v s)) (g s))
      ((∫ z, B t z ∂rayMeasure.prod rayMeasure) + work (complexRadialHartreeNonlinearity (v t)) (e t)) t := by
    have hh : (∫ z, DF t z ∂rayMeasure.prod rayMeasure) = _ := integral_add hBi hVi
    rw [hh,half_as_force _ _ hVi] at hPair
    apply hPair.congr_of_eventuallyEq
    filter_upwards [ht] with a ha
    exact (half_as_force _ _ (hFi a ha)).symm
  have iW (x : ℝ → ℂ) (mx : Measurable x) (bx : ∀ r, ‖x r‖ ≤ E r) :=
    force_integrable (hi (mW t htJ) mx (bW t htJ) bx)
  have iV (x : ℝ → ℂ) (mx : Measurable x) (bx : ∀ r, ‖x r‖ ≤ E r) :=
    force_integrable (hi (mv t htJ) mx (bv t htJ) bx)
  have hsplit (x : ℝ → ℂ) (mx : Measurable x) (bx : ∀ r, ‖x r‖ ≤ E r) :
      work (nonlinDiff (v t) (g t)) x = work (complexRadialHartreeNonlinearity (W t)) x -
        work (complexRadialHartreeNonlinearity (v t)) x := by
    unfold work nonlinDiff
    simp only [inner_sub_left,mul_sub]
    exact integral_sub (iW x mx bx) (iV x mx bx)
  have hsum : work (complexRadialHartreeNonlinearity (W t)) (D t) =
      work (complexRadialHartreeNonlinearity (W t)) (d t) + work (complexRadialHartreeNonlinearity (W t)) (e t) := by
    unfold work D
    simp only [inner_add_right,mul_add]
    exact integral_add (iW _ md (bd t htJ)) (iW _ me (be t htJ))
  apply ((hW.sub hV).add hdv).congr_deriv
  change (-work (complexRadialHartreeNonlinearity (W t)) (D t) -
    (-work (complexRadialHartreeNonlinearity (v t)) (d t))) + _ = _
  unfold backgroundWork
  rw [hsum,hsplit _ me (be t htJ),hsplit _ md (bd t htJ)]
  dsimp only [B]
  ring


/-- Uniform differentiable domination on a short time window for a polar
weighted square norm. -/
structure SquareWindow (w : ℝ → ℝ) (x dx : ℝ → ℝ → ℂ) (t : ℝ) (J : Set ℝ) where
  bound : ℝ → ℝ
  measure_bound : Integrable (fun r => |w r| * bound r^2) rayMeasure
  weight_meas : Measurable w
  field_meas : ∀ a ∈ J, Measurable (x a)
  velocity_meas : Measurable (dx t)
  field_bound : ∀ a ∈ J, ∀ r, ‖x a r‖ ≤ bound r
  velocity_bound : ∀ a ∈ J, ∀ r, ‖dx a r‖ ≤ bound r
  derivative : ∀ a ∈ J, ∀ r, HasDerivAt (fun s => x s r) (dx a r) a

def squareEnergy (w : ℝ → ℝ) (g : ℝ → ℂ) := (1/2 : ℝ) * ∫ r, w r*‖g r‖^2 ∂rayMeasure

private theorem square_calculus {w : ℝ → ℝ} {x dx : ℝ → ℝ → ℂ} {t : ℝ} {J : Set ℝ}
    (ht : J ∈ 𝓝 t) (h : SquareWindow w x dx t J) :
    Integrable (fun r => w r*⟪x t r,dx t r⟫_ℝ) rayMeasure ∧
    HasDerivAt (fun s => squareEnergy w (x s)) (∫ r, w r * ⟪x t r,dx t r⟫_ℝ ∂rayMeasure) t := by
  have hJ := mem_of_mem_nhds ht
  let F := fun a r => w r * ‖x a r‖^2
  let D := fun a r => w r * ⟪x a r,dx a r⟫_ℝ
  have hi (a : ℝ) (ha : a ∈ J) (r : ℝ) : ‖⟪x a r,dx a r⟫_ℝ‖ ≤ h.bound r^2 := by
    rw [pow_two]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (h.field_bound a ha r) (h.velocity_bound a ha r)
      (norm_nonneg _) ((norm_nonneg _).trans (h.field_bound a ha r)))
  have hDb (a : ℝ) (ha : a ∈ J) (r : ℝ) : ‖D a r‖ ≤ |w r| * h.bound r^2 := by
    dsimp only [D]
    rw [norm_mul,Real.norm_eq_abs (w r)]
    gcongr
    exact hi a ha r
  have hDi : Integrable (D t) rayMeasure := by
    apply h.measure_bound.mono' _ (Eventually.of_forall (hDb t hJ))
    have hx := h.field_meas t hJ
    have hy := h.velocity_meas
    have hw := h.weight_meas
    apply Measurable.aestronglyMeasurable
    unfold D
    fun_prop
  have hme (a : ℝ) (ha : a ∈ J) : Measurable (F a) :=
    h.weight_meas.mul ((h.field_meas a ha).norm.pow_const 2)
  have hFi : Integrable (F t) rayMeasure := by
    apply h.measure_bound.mono' (hme t hJ).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
    dsimp only [F]
    rw [norm_mul,Real.norm_eq_abs (w r),Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    exact h.field_bound t hJ r
  have hgrad (a : ℝ) (ha : a ∈ J) (r : ℝ) : HasDerivAt (fun s => F s r) (2*D a r) a := by
    apply (((h.derivative a ha r).norm_sq).const_mul (w r)).congr_deriv
    unfold D
    ring
  obtain ⟨_,hmain⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=rayMeasure)
    (F:=F) (F':= fun a r => 2*D a r) ht
    (Filter.Eventually.mono ht fun a ha => (hme a ha).aestronglyMeasurable) hFi (hDi.const_mul 2).aestronglyMeasurable
    (Eventually.of_forall fun r a ha => by
      rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hDb a ha r) (by norm_num))
    (h.measure_bound.const_mul 2) (Eventually.of_forall fun r a ha => hgrad a ha r)
  refine ⟨hDi,((hmain.const_mul (1/2:ℝ)).congr_deriv ?_)⟩
  rw [integral_const_mul]
  dsimp only [D]
  ring

def flux (g e : ℝ → ℂ) (r : ℝ) := r^2 * ⟪deriv g r,e r⟫_ℝ

/-- Radial integration by parts over the full ray. The endpoint trace
and the improper boundary flux are explicit regularity conditions. -/
theorem radial_kinetic_by_parts (g e : ℝ → ℂ)
    (h2 : ∀ r > 0, DifferentiableAt ℝ (deriv g) r) (he : ∀ r > 0, DifferentiableAt ℝ e r)
    (h0 : ContinuousWithinAt (flux g e) (Ici 0) 0) (hinfty : Tendsto (flux g e) atTop (𝓝 0))
    (hkin : Integrable (fun r => r^2*⟪deriv g r,deriv e r⟫_ℝ) rayMeasure)
    (hlap : Integrable (fun r => r^2*⟪complexRadialLaplacian g r,e r⟫_ℝ) rayMeasure) :
    work (deriv g) (deriv e) = -work (complexRadialLaplacian g) e := by
  have hd (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      HasDerivAt (flux g e) (r^2*⟪deriv g r,deriv e r⟫_ℝ + r^2*⟪complexRadialLaplacian g r,e r⟫_ℝ) r := by
    have H := ((hasDerivAt_id r).pow 2).mul (((h2 r hr).hasDerivAt).inner ℝ (he r hr).hasDerivAt)
    apply H.congr_deriv
    have hc : (2/(r:ℂ))*deriv g r = (2/r:ℝ) • deriv g r := by simp [Complex.real_smul]
    simp only [complexRadialLaplacian,hc,inner_add_left,real_inner_smul_left,Pi.pow_apply,id_eq,Nat.cast_ofNat,
      Nat.reduceSub,pow_one,mul_one]
    have hn : r ≠ 0 := (show 0 < r from hr).ne'
    field_simp
    ring
  have H := integral_Ioi_of_hasDerivAt_of_tendsto h0 hd (hkin.add hlap) hinfty
  rw [integral_add hkin hlap] at H
  simp only [flux,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] at H
  unfold work
  linarith

/-- Strong-path conditions on the full Hartree potential energy. The
envelope may depend on the time window. -/
structure PotentialWindow (v g d e : ℝ → ℝ → ℂ) (t : ℝ) (J : Set ℝ) where
  bound : ℝ → ℝ
  int_bound : Integrable (envelope bound) (rayMeasure.prod rayMeasure)
  meas_v : ∀ a ∈ J, Measurable (v a)
  meas_g : ∀ a ∈ J, Measurable (g a)
  meas_d : Measurable (d t)
  meas_e : Measurable (e t)
  bv : ∀ a ∈ J, ∀ r, ‖v a r‖ ≤ bound r
  bg : ∀ a ∈ J, ∀ r, ‖g a r‖ ≤ bound r
  bd : ∀ a ∈ J, ∀ r, ‖d a r‖ ≤ bound r
  be : ∀ a ∈ J, ∀ r, ‖e a r‖ ≤ bound r
  bsum : ∀ a ∈ J, ∀ r, ‖v a r + g a r‖ ≤ bound r
  bdot : ∀ a ∈ J, ∀ r, ‖d a r + e a r‖ ≤ bound r
  dtv : ∀ a ∈ J, ∀ r, HasDerivAt (fun s => v s r) (d a r) a
  dtg : ∀ a ∈ J, ∀ r, HasDerivAt (fun s => g s r) (e a r) a

def totalRelative (v g : ℝ → ℝ → ℂ) (s : ℝ) :=
  squareEnergy (fun r => r^2) (deriv (g s)) + trap s * squareEnergy (fun r => r^4) (g s) +
    relativePotential (v s) (g s)

private theorem trap_derivative {s : ℝ} (hs : 0 < s) : HasDerivAt trap (-(2/s)*trap s) s := by
  apply ((hasDerivAt_const s (1:ℝ)).div (((hasDerivAt_id s).pow 2).const_mul 18) (by change 18*s^2 ≠ 0; positivity)).congr_deriv
  simp only [trap,Pi.pow_apply,Nat.cast_ofNat,id_eq,Nat.reduceSub,pow_one,mul_one]
  field_simp
  ring

private theorem skew (H : ℂ) : ⟪H,-Complex.I*H⟫_ℝ = 0 := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
  change (star H * (-Complex.I*H)).re = 0
  simp only [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  ring

/-- Exact full moving-reference energy identity. The original nonlinear
force, positive harmonic trap, time derivative of the trap, background
variation, and the exact residual work all enter this equality. -/
theorem moving_relative_energy_identity (v g d e : ℝ → ℝ → ℂ)
    {s : ℝ} {J : Set ℝ} (hs : 0 < s) (ht : J ∈ 𝓝 s) (hp : PotentialWindow v g d e s J)
    (hk : SquareWindow (fun r => r^2) (fun a => deriv (g a)) (fun a => deriv (e a)) s J)
    (hm : SquareWindow (fun r => r^4) g e s J)
    (h2 : ∀ r > 0, DifferentiableAt ℝ (deriv (g s)) r)
    (hed : ∀ r > 0, DifferentiableAt ℝ (e s) r)
    (h0 : ContinuousWithinAt (flux (g s) (e s)) (Ici 0) 0)
    (hinfty : Tendsto (flux (g s) (e s)) atTop (𝓝 0))
    (hlap : Integrable (fun r => r^2*⟪complexRadialLaplacian (g s) r,e s r⟫_ℝ) rayMeasure)
    (f : ℝ → ℂ)
    (heq : ∀ r > 0, e s r = -Complex.I*errorHamiltonian (v s) (g s) s r +
      (clockB s:ℂ)*g s r + f r) :
    HasDerivAt (totalRelative v g)
      (work (errorHamiltonian (v s) (g s) s) (fun r => (clockB s:ℂ)*g s r+f r) +
        (-(2/s)*trap s) * squareEnergy (fun r => r^4) (g s) +
        backgroundWork (v s) (d s) (g s)) s := by
  have htJ := mem_of_mem_nhds ht
  obtain ⟨hki,hkd⟩ := square_calculus ht hk
  obtain ⟨hmi,hmd⟩ := square_calculus ht hm
  have hpot := moving_relative_potential_derivative v g d e ht hp.int_bound hp.meas_v hp.meas_g
    hp.meas_d hp.meas_e hp.bv hp.bg hp.bd hp.be hp.bsum hp.bdot hp.dtv hp.dtg
  have hby := radial_kinetic_by_parts (g s) (e s) h2 hed h0 hinfty hki hlap
  have pi {u : ℝ → ℂ} (mu : Measurable u) (bu : ∀ r, ‖u r‖ ≤ hp.bound r) :=
    force_integrable (hp.int_bound.mono' (half_meas mu hp.meas_e).aestronglyMeasurable
      (Eventually.of_forall (half_bound bu (hp.be s htJ))))
  have hN : Integrable (fun r => r^2 * ⟪nonlinDiff (v s) (g s) r,e s r⟫_ℝ) rayMeasure := by
    simp only [nonlinDiff,inner_sub_left,mul_sub]
    exact (pi ((hp.meas_v s htJ).add (hp.meas_g s htJ)) (hp.bsum s htJ)).sub
      (pi (hp.meas_v s htJ) (hp.bv s htJ))
  have hpotkin : work (errorHamiltonian (v s) (g s) s) (e s) =
      -work (complexRadialLaplacian (g s)) (e s) - work (nonlinDiff (v s) (g s)) (e s) +
      trap s * ∫ r, r^4*⟪g s r,e s r⟫_ℝ ∂rayMeasure := by
    unfold work
    have hev (r : ℝ) : r^2 * ⟪errorHamiltonian (v s) (g s) s r,e s r⟫_ℝ =
      (-(r^2 * ⟪complexRadialLaplacian (g s) r,e s r⟫_ℝ) - r^2 * ⟪nonlinDiff (v s) (g s) r,e s r⟫_ℝ) +
      trap s * (r^4*⟪g s r,e s r⟫_ℝ) := by
      have hc : (trap s:ℂ)*(r:ℂ)^2*g s r = (trap s*r^2) • g s r := by simp [Complex.real_smul]
      simp only [errorHamiltonian,hc,inner_add_left,inner_sub_left,inner_neg_left,real_inner_smul_left,nonlinDiff]
      ring
    simp_rw [hev]
    have hn : Integrable (fun r => -(r^2*⟪complexRadialLaplacian (g s) r,e s r⟫_ℝ) -
      r^2*⟪nonlinDiff (v s) (g s) r,e s r⟫_ℝ) rayMeasure := hlap.neg.sub hN
    have hlneg : Integrable (fun r => -(r^2*⟪complexRadialLaplacian (g s) r,e s r⟫_ℝ)) rayMeasure := hlap.neg
    rw [integral_add hn (hmi.const_mul _),integral_sub hlneg hN,integral_neg,integral_const_mul]
  have hpower : work (errorHamiltonian (v s) (g s) s) (e s) =
      work (errorHamiltonian (v s) (g s) s) (fun r => (clockB s:ℂ)*g s r+f r) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
    rw [heq r hr,add_assoc,inner_add_right,skew,zero_add]
  apply ((hkd.add ((trap_derivative hs).mul hmd)).add hpot).congr_deriv
  change work (deriv (g s)) (deriv (e s)) +
    ((-(2/s)*trap s)*squareEnergy (fun r => r^4) (g s) +
      trap s * ∫ r, r^4*⟪g s r,e s r⟫_ℝ ∂rayMeasure) + _ = _
  rw [hby,← hpower,hpotkin]
  ring

abbrev rotatedReference (U : ℝ → ℝ → ℂ) := rotate clockB U
abbrev flowError (u U : ℝ → ℝ → ℂ) :=
  fun a r => rotate clockB u a r - rotate clockB U a r
abbrev velocity (v : ℝ → ℝ → ℂ) := fun a r => deriv (fun x => v x r) a

/-- The complete work identity for an actual finite-window unforced flow.
The forcing on the right is computed directly from the prescribed reference;
there is no hypothesis identifying the energy derivative or error equation. -/
theorem finite_flow_relative_energy (u U : ℝ → ℝ → ℂ) {s : ℝ} {J : Set ℝ}
    (hs : 0 < s) (ht : J ∈ 𝓝 s)
    (hp : PotentialWindow (rotatedReference U) (flowError u U) (velocity (rotatedReference U))
      (velocity (flowError u U)) s J)
    (hk : SquareWindow (fun r => r^2) (fun a => deriv (flowError u U a))
      (fun a => deriv (velocity (flowError u U) a)) s J)
    (hm : SquareWindow (fun r => r^4) (flowError u U) (velocity (flowError u U)) s J)
    (hut : ∀ r > 0, DifferentiableAt ℝ (fun a => u a r) s)
    (hUt : ∀ r > 0, DifferentiableAt ℝ (fun a => U a r) s)
    (hu : ContDiffOn ℝ 2 (u s) (Ioi 0)) (hU : ContDiffOn ℝ 2 (U s) (Ioi 0))
    (h2 : ∀ r > 0, DifferentiableAt ℝ (deriv (flowError u U s)) r)
    (hed : ∀ r > 0, DifferentiableAt ℝ (velocity (flowError u U) s) r)
    (h0 : ContinuousWithinAt (flux (flowError u U s) (velocity (flowError u U) s)) (Ici 0) 0)
    (hinfty : Tendsto (flux (flowError u U s) (velocity (flowError u U) s)) atTop (𝓝 0))
    (hlap : Integrable (fun r => r^2*⟪complexRadialLaplacian (flowError u U s) r,
      velocity (flowError u U) s r⟫_ℝ) rayMeasure)
    (hPDE : ∀ r > 0, complexRadialRenormalizedResidual u (clockB s) 0 s r = 0) :
    let v := rotatedReference U
    let g := flowError u U
    HasDerivAt (totalRelative v g)
      (work (errorHamiltonian (v s) (g s) s)
        (fun r => (clockB s:ℂ)*g s r + Complex.I*phase (clockB s) r *
          complexRadialRenormalizedResidual U (clockB s) 0 s r) +
       (-(2/s)*trap s) * squareEnergy (fun r => r^4) (g s) +
       backgroundWork (v s) (velocity v s) (g s)) s := by
  apply moving_relative_energy_identity _ _ _ _ hs ht hp hk hm h2 hed h0 hinfty hlap
  intro r hr
  exact finite_flow_error_equation u U hs hr (hut r hr) (hUt r hr) hu hU (hPDE r hr)

#print axioms finite_flow_relative_energy
#print axioms radial_kinetic_by_parts
#print axioms moving_relative_potential_derivative
#print axioms moving_relative_energy_identity
end HBL.TypeIIDynamicSelection.MovingHartreeWork
