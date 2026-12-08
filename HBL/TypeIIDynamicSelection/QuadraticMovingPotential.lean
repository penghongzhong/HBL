import HBL.TypeIIDynamicSelection.QuadraticStaticHessian
import HBL.TypeIIDynamicSelection.QuadraticTrapCoercivity

/-! Uniform physical-time differentiation of the exact Hartree potential.
Only field and field-time-derivative sizes are needed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticMovingPotential
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
open HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
open HBL.TypeIIDynamicSelection.QuadraticLocalHessian
private abbrev μ := rayMeasure
private def α := 2*Real.pi*hartreeKappa
def k (r y : ℝ) := α*(y/r*hartreeRadialLog r y)
def cut (L y : ℝ) := (Ioc (0:ℝ) L).indicator (fun _ => (1:ℝ)) y
def coefficient := α*(2*rowMass+4*(Real.pi+1))
private theorem a0 : 0 ≤ α := by unfold α hartreeKappa; positivity
private theorem k0 {r y : ℝ} (hr : 0 < r) (hy : 0 < y) : 0 ≤ k r y :=
  mul_nonneg a0 (mul_nonneg (div_nonneg hy.le hr.le) (hartreeRadialLog_nonneg _ _ hr hy))
private theorem km (r : ℝ) : Measurable (k r) := by unfold k hartreeRadialLog; fun_prop
private theorem pc (f : ℝ → ℝ) (r : ℝ) : radialHartreePotential f r = ∫y, k r y*f y ∂μ := by
  have e (y : ℝ) : k r y*f y = (α/r)*(y*hartreeRadialLog r y*f y) := by unfold k; ring
  simp_rw [e,integral_const_mul]
  rfl
private theorem c0 (L y : ℝ) : 0 ≤ cut L y := by
  unfold cut
  by_cases h : y ∈ Ioc 0 L <;> simp [h]
private theorem w0 (y : ℝ) : 0 ≤ weight y := by unfold weight; positivity

private theorem bounded_row {f : ℝ → ℝ} {r P I : ℝ} (hr : 0 < r) (pp : 0 ≤ P)
    (mf : Measurable f) (fi : Integrable f μ) (fp : ∀ y>0, 0 ≤ f y)
    (fb : ∀ y>0, y*f y ≤ P) (ib : (∫y, f y ∂μ) ≤ I) :
    Integrable (fun y => k r y*f y) μ ∧ (∫y, k r y*f y ∂μ) ≤ α*(2*P*rowMass+4*I) := by
  let B := fun y => α*((2*P)*row r y+4*f y)
  obtain ⟨ir,er⟩ := row_integrable_mass hr
  have iB : Integrable B μ := ((ir.const_mul (2*P)).add (fi.const_mul 4)).const_mul α
  have h : ∀ᵐ y ∂μ, ‖k r y*f y‖ ≤ B y := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    change 0 < y at hy
    rw [Real.norm_of_nonneg (mul_nonneg (k0 hr hy) (fp _ hy))]
    unfold B k
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ a0
    have L := hartreeRadialLog_nonneg _ _ hr hy
    have row0 : 0 ≤ row r y := div_nonneg L hy.le
    by_cases near : y ≤ 2*r
    · have h : y^2*f y/r ≤ 2*P := by
        apply (div_le_iff₀ hr).2
        nlinarith only [mul_le_mul_of_nonneg_left (fb y hy) hy.le,mul_le_mul_of_nonneg_right near pp]
      rw [show y/r*hartreeRadialLog r y*f y = (y^2*f y/r)*row r y by unfold row; field_simp]
      nlinarith only [mul_le_mul_of_nonneg_right h row0,fp y hy]
    · have h := (radialLog_far_inv_bound r y hr (le_of_not_ge near)).2
      have h₁ : y/r*hartreeRadialLog r y ≤ 4 :=
        (mul_le_mul_of_nonneg_left h (div_nonneg hy.le hr.le)).trans_eq (by field_simp)
      nlinarith only [mul_le_mul_of_nonneg_right h₁ (fp _ hy),mul_nonneg pp row0]
  have i := iB.mono' ((km r).mul mf).aestronglyMeasurable h
  refine ⟨i,(integral_mono_ae i iB (h.mono fun y hh => (le_abs_self _).trans hh)).trans ?_⟩
  dsimp only [B]
  rw [integral_const_mul,integral_add (ir.const_mul _) (fi.const_mul _),integral_const_mul,integral_const_mul,er]
  change _ ≤ α*(2*P*(∫y in Ioi (0:ℝ), row 1 y)+4*I)
  change (∫y in Ioi (0:ℝ), f y) ≤ I at ib
  nlinarith only [mul_le_mul_of_nonneg_left ib a0]

private theorem simple_rows {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) :
    Integrable (fun y => k r y*weight y) μ ∧
    (∫y, k r y*weight y ∂μ) ≤ coefficient ∧
    Integrable (fun y => k r y*cut L y) μ ∧
    (∫y, k r y*cut L y ∂μ) ≤ coefficient*L := by
  have iw : Integrable weight volume := by unfold weight; simpa only [one_div] using integrable_inv_one_add_sq
  have wb : (∫y, weight y ∂μ) ≤ Real.pi :=
    (setIntegral_le_integral iw (Eventually.of_forall w0)).trans_eq (by simpa only [weight,one_div] using integral_univ_inv_one_add_sq)
  have mw : Measurable weight := by unfold weight; fun_prop
  obtain ⟨iwk,wk⟩ := bounded_row hr (P:=1) (by norm_num) mw iw.integrableOn (fun y _ => w0 y)
    (fun y _ => by unfold weight; rw [mul_one_div,div_le_one (by positivity)]; nlinarith [sq_nonneg (y-1)]) wb
  let S := Ioc (0:ℝ) L
  have icomp : IntegrableOn (fun _ : ℝ => (1:ℝ)) S := integrableOn_const (by dsimp [S]; simp)
  have ii : Integrable (cut L) μ := ((integrable_indicator_iff measurableSet_Ioc).2 icomp).integrableOn
  have ic : (∫y, cut L y ∂μ)=L := by
    unfold cut
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
    simp [max_eq_left hL]
  obtain ⟨ick,ck⟩ := bounded_row hr hL (measurable_const.indicator measurableSet_Ioc) ii (fun y _ => c0 L y)
    (fun y _ => by by_cases h : y ∈ S
                   · simpa [cut,S,h] using h.2
                   · simp [show y ∉ Ioc 0 L from h,hL]) ic.le
  refine ⟨iwk,?_,ick,?_⟩
  · unfold coefficient
    nlinarith only [wk,a0]
  · unfold coefficient
    change (∫y, k r y*cut L y ∂μ) ≤ α*(2*L*rowMass+4*L) at ck
    nlinarith only [ck,mul_nonneg (mul_nonneg a0 Real.pi_pos.le) hL]

private theorem w2row {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => k r y*weight y^2) μ ∧
    (∫y, k r y*weight y^2 ∂μ) = 3*weight r := by
  have w (y : ℝ) : weight y=(bubble y)^2 := by rw [bubble_sq,weight,one_div]
  have hw (y : ℝ) : weight y^2=bubble y^4 := by rw [w]; ring
  constructor
  · apply ((radialHartreeBubble_four_integrable hr).const_mul (α/r)).congr
    apply Eventually.of_forall
    intro y
    dsimp only
    rw [hw]
    unfold k
    ring
  · simp_rw [hw]
    rw [← pc,radialHartreePotential_bubble_four hr,w]

/-- Both multiplier estimates, including the actual time derivative,
follow from size bounds on U and its time derivative on a common time
neighborhood. The outer term in the size bound has cutoff radius L. -/
theorem moving_potential_jet {U D : ℝ → ℝ → ℂ} {s l C L r : ℝ} {J : Set ℝ}
    (hJ : J ∈ 𝓝 s) (hs : 0 < s) (hl : 0 ≤ l) (hC : 0 ≤ C) (hL : 0 ≤ L) (hr : 0 < r)
    (mu : ∀ t ∈ J, Measurable (U t)) (md : Measurable (D s))
    (du : ∀ t ∈ J, ∀ y>0, HasDerivAt (fun τ => U τ y) (D t y) t)
    (ub : ∀ t ∈ J, ∀ y>0, ‖U t y‖^2 ≤ C*(weight y+l*cut L y))
    (db : ∀ t ∈ J, ∀ y>0, s*(‖U t y‖*‖D t y‖) ≤ C*l) :
    HasDerivAt (fun t => multiplier U t r)
      (radialHartreePotential (fun y => 4*(‖U s y‖^2*⟪U s y,D s y⟫_ℝ)) r) s ∧
    |multiplier U s r| ≤ 2*C^2*(3*weight r+coefficient*l^2*L) ∧
    s*|deriv (fun t => multiplier U t r) s| ≤ 4*C^2*coefficient*(l+l^2*L) := by
  let f := fun (t y : ℝ) => k r y*‖U t y‖^4
  let d := fun (t y : ℝ) => k r y*(4*(‖U t y‖^2*⟪U t y,D t y⟫_ℝ))
  let B := fun y => (2*C^2)*(k r y*weight y^2+l^2*(k r y*cut L y))
  let B' := fun y => (4*C^2*l/s)*(k r y*weight y+l*(k r y*cut L y))
  obtain ⟨iw,bw,ic,bc⟩ := simple_rows hr hL
  obtain ⟨iww,bww⟩ := w2row hr
  have iB : Integrable B μ := (iww.add (ic.const_mul (l^2))).const_mul _
  have iD : Integrable B' μ := (iw.add (ic.const_mul l)).const_mul _
  have inJ := mem_of_mem_nhds hJ
  have c_sq (y : ℝ) : cut L y^2=cut L y := by unfold cut; by_cases H : y ∈ Ioc 0 L <;> simp [H]
  have boundF (t : ℝ) (ht : t ∈ J) (y : ℝ) (hy : 0 < y) : ‖f t y‖ ≤ B y := by
    have h := pow_le_pow_left₀ (sq_nonneg _) (ub t ht y hy) 2
    have aux : ‖U t y‖^4 ≤ 2*C^2*(weight y^2+l^2*cut L y) := by
      have hv := mul_nonneg (sq_nonneg C) (sq_nonneg (weight y-l*cut L y))
      rw [←c_sq y]
      nlinarith only [h,hv]
    dsimp only [f,B]
    rw [Real.norm_of_nonneg (mul_nonneg (k0 hr hy) (by positivity))]
    nlinarith only [mul_le_mul_of_nonneg_left aux (k0 hr hy)]
  have boundD (t : ℝ) (ht : t ∈ J) (y : ℝ) (hy : 0 < y) : ‖d t y‖ ≤ B' y := by
    have h1 := abs_real_inner_le_norm (U t y) (D t y)
    have hi : s*|⟪U t y,D t y⟫_ℝ| ≤ C*l := (mul_le_mul_of_nonneg_left h1 hs.le).trans (db t ht y hy)
    have h := mul_le_mul (ub t ht y hy) hi (mul_nonneg hs.le (abs_nonneg _))
      (mul_nonneg hC (add_nonneg (w0 y) (mul_nonneg hl (c0 L y))))
    dsimp only [d,B']
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (k0 hr hy),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
      abs_mul,abs_of_nonneg (sq_nonneg _),div_mul_eq_mul_div,le_div_iff₀ hs]
    nlinarith only [mul_le_mul_of_nonneg_left h (k0 hr hy)]
  have pos : ∀ᵐ y : ℝ ∂μ, 0 < y := ae_restrict_mem measurableSet_Ioi
  have mf (t : ℝ) (ht : t ∈ J) : Measurable (f t) := (km _).mul ((mu t ht).norm.pow_const 4)
  have mD : Measurable (d s) := by
    dsimp only [d]; have um := mu s inJ; have km' := km r; fun_prop
  have iF := iB.mono' (mf _ inJ).aestronglyMeasurable (pos.mono (boundF _ inJ))
  obtain ⟨id,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=f) (F':=d)
    hJ (Eventually.mono hJ fun t ht => (mf t ht).aestronglyMeasurable) iF mD.aestronglyMeasurable
    (pos.mono fun y hy t ht => boundD t ht y hy) iD
    (pos.mono fun y hy t ht => (quartic_jet (du t ht y hy)).const_mul (k r y))
  have p (t : ℝ) : multiplier U t r = ∫y, f t y ∂μ := pc _ _
  have hd' : HasDerivAt (fun t => multiplier U t r) (∫y, d s y ∂μ) s :=
    hd.congr_of_eventuallyEq (Eventually.of_forall p)
  have u := (norm_integral_le_integral_norm (f s) (μ:=μ)).trans (integral_mono_ae iF.norm iB (pos.mono (boundF _ inJ)))
  have v := (norm_integral_le_integral_norm (d s) (μ:=μ)).trans (integral_mono_ae id.norm iD (pos.mono (boundD _ inJ)))
  dsimp only [B] at u
  dsimp only [B'] at v
  rw [integral_const_mul,integral_add iww (ic.const_mul _),integral_const_mul,bww,Real.norm_eq_abs] at u
  rw [integral_const_mul,integral_add iw (ic.const_mul _),integral_const_mul,Real.norm_eq_abs] at v
  refine ⟨hd'.congr_deriv (pc _ _).symm,?_,?_⟩
  · rw [p]
    exact u.trans (by nlinarith only [mul_le_mul_of_nonneg_left bc (show 0 ≤ C^2*l^2 by positivity)])
  · rw [hd'.deriv]
    have sv := mul_le_mul_of_nonneg_left v hs.le
    field_simp at sv
    nlinarith only [sv,mul_le_mul_of_nonneg_left bw (show 0 ≤ C^2*l by positivity),
      mul_le_mul_of_nonneg_left bc (show 0 ≤ C^2*l^2 by positivity)]

open HBL.TypeIIDynamicSelection.QuadraticLensDynamics
open HBL.TypeIIDynamicSelection.QuadraticTrapCoercivity
open HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticWeakLimit

/-- Local block of DN, obtained by differentiating the complex cubic
factor along h at the chirped physical field while keeping P fixed. -/
def localDN (U : ℝ → ℝ → ℂ) (s r : ℝ) (h : ℂ) :=
  let V := rotate clockB U s r
  let p := multiplier U s r
  deriv (fun x : ℝ => p • (‖V+x • h‖^2 • (V+x • h))) 0

theorem localDN_pair (U : ℝ → ℝ → ℂ) (s r : ℝ) (h : ℂ) :
    ⟪localDN U s r h,h⟫_ℝ = form U s r h := by
  let V := rotate clockB U s r
  let p := multiplier U s r
  have j : HasDerivAt (fun x : ℝ => V+x • h) h 0 := by
    apply (((hasDerivAt_id (0:ℝ)).smul_const h).const_add V).congr_deriv
    simp
  have d := (j.norm_sq.smul j).const_smul p
  change ⟪deriv (fun x : ℝ => p • (‖V+x • h‖^2 • (V+x • h))) 0,h⟫_ℝ=_
  change HasDerivAt (fun x : ℝ => p • (‖V+x • h‖^2 • (V+x • h))) _ 0 at d
  rw [d.deriv]
  simp only [zero_smul,add_zero,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  change _ = p*(‖V‖^2*‖h‖^2+2*⟪V,h⟫_ℝ^2)
  ring

private theorem measurable_deriv_slice {F : ℝ → ℝ → ℝ} {s : ℝ} {J : Set ℝ}
    (j : J ∈ 𝓝 s) (m : ∀ t ∈ J, Measurable (F t)) (hd : ∀ᵐ r ∂μ, DifferentiableAt ℝ (fun t => F t r) s) :
    AEStronglyMeasurable (fun r => deriv (fun t => F t r) s) μ := by
  classical
  let Q := fun (t r : ℝ) => if t ∈ J then (F t r-F s r)/(t-s) else 0
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] s) (f:=Q)
  · intro t
    by_cases hj : t ∈ J
    · simp only [Q,hj,ite_true]
      exact (((m t hj).sub (m s (mem_of_mem_nhds j))).div_const _).aestronglyMeasurable
    · simp only [Q,hj,ite_false]
      exact aestronglyMeasurable_const
  · filter_upwards [hd] with r hr
    apply hr.hasDerivAt.tendsto_slope.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds j] with t ht
    simp [Q,ht,slope_fun_def_field]

def driftConstant (C A : ℝ) := C+2*C^2*(3+coefficient*A)+4*C^2*coefficient*(1+A)

/-- Drift of the actual local linearized force on the trapped error.
The hypotheses contain no potential, multiplier derivative, error-norm
estimate, or measurability assumption on the resulting spatial integrand. -/
theorem localDN_trapped_drift {U D : ℝ → ℝ → ℂ} {s l C L A : ℝ} {J : Set ℝ}
    (a d : ℝ) (v : RayL2) (hJ : J ∈ 𝓝 s) (hs : 4 ≤ s) (hl : 0 ≤ l)
    (hl' : l ≤ s^(-(2/3):ℝ)) (hb : clockB s ≤ l)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : l*L ≤ A)
    (mu : ∀ t ∈ J, Measurable (U t)) (md : Measurable (D s))
    (du : ∀ t ∈ J, ∀ y>0, HasDerivAt (fun τ => U τ y) (D t y) t)
    (ub : ∀ t ∈ J, ∀ y>0, ‖U t y‖^2 ≤ C*(weight y+l*cut L y))
    (db : ∀ t ∈ J, ∀ y>0, s*(‖U t y‖*‖D t y‖) ≤ C*l)
    (hI : Integrable (trapDensity (fullField a d v)) μ) :
    let g := fullField a d v
    let F := fun r => r^2*|s*deriv (fun t => ⟪localDN U t r (g r),g r⟫_ℝ) s|
    Integrable F μ ∧ (∫r, F r ∂μ) ≤ 72*(driftConstant C A)^2*s^(-(1/6):ℝ)*
      ((2304*Real.pi+2324)*reducedEnergy (Real.sqrt s) v g) := by
  simp only [localDN_pair]
  let T := driftConstant C A
  have sp : 0 < s := by linarith
  have ir := mem_of_mem_nhds hJ
  have A0 := (mul_nonneg hl hL).trans hA
  have K0 : 0 ≤ coefficient := by unfold coefficient; exact mul_nonneg a0 (by linarith [rowMass_nonneg,Real.pi_pos])
  have c1 : C ≤ T := by dsimp [T,driftConstant]; linarith [show 0 ≤ 2*C^2*(3+coefficient*A) by positivity,show 0 ≤ 4*C^2*coefficient*(1+A) by positivity]
  have c2 : 2*C^2*(3+coefficient*A) ≤ T := by dsimp [T,driftConstant]; linarith [show 0 ≤ 4*C^2*coefficient*(1+A) by positivity]
  have c3 : 4*C^2*coefficient*(1+A) ≤ T := by dsimp [T,driftConstant]; linarith [show 0 ≤ 2*C^2*(3+coefficient*A) by positivity]
  have jet (r : ℝ) (hr : 0 < r) := moving_potential_jet hJ sp hl hC hL hr mu md du ub db
  have cg (r : ℝ) : cut L r ≤ 1 := by unfold cut; by_cases h : r ∈ Ioc (0:ℝ) L <;> simp [h]
  refine trapped_local_hessian_drift U a d v hs hl hl' hb (hC.trans c1) ?_ hI ?_
  · intro r hr
    obtain ⟨p,pu,pd⟩ := jet r hr
    have w := w0 r
    have u := ub s ir r hr
    have de := du s ir r hr
    refine ⟨de.differentiableAt,p.differentiableAt,?_,?_,?_,?_⟩
    · nlinarith only [u,mul_le_mul_of_nonneg_left (cg r) (mul_nonneg hC hl),mul_le_mul_of_nonneg_right c1 (add_nonneg w hl)]
    · rw [de.deriv]
      nlinarith only [db s ir r hr,mul_le_mul_of_nonneg_right c1 hl]
    · have h := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*C^2*coefficient*l by positivity)
      nlinarith only [pu,h,mul_le_mul_of_nonneg_right c2 (add_nonneg w hl),
        show 0 ≤ C^2*l by positivity,show 0 ≤ C^2*coefficient*A*weight r by positivity]
    · nlinarith only [pd,mul_le_mul_of_nonneg_left hA (show 0 ≤ 4*C^2*coefficient*l by positivity),
        mul_le_mul_of_nonneg_right c3 hl]
  · let g := fullField a d v
    have mg : Measurable g := by
      have mv : Measurable (rayField v) := (continuous_primitive v).measurable.div Complex.continuous_ofReal.measurable
      apply Measurable.add _ mv
      change Measurable (fun r => (⟨a*HBL.TypeIIDynamicSelection.HartreeThresholdCubic.scaleRatio r*HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity.bubble 1 r, d*HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity.bubble 1 r⟩ : ℂ))
      unfold HBL.TypeIIDynamicSelection.HartreeThresholdCubic.scaleRatio HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity.bubble
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    have mform (t : ℝ) (ht : t ∈ J) : Measurable (fun r => form U t r (g r)) := by
      have mV : Measurable (rotate clockB U t) := by
        apply Measurable.mul _ (mu t ht)
        unfold phase
        fun_prop
      have mP : Measurable (multiplier U t) := HBL.TypeIIDynamicSelection.QuadraticPhysicalForcing.potentialMeas _
        ((mu _ ht).norm.pow_const 4)
      unfold form
      fun_prop
    have dform : ∀ᵐ r ∂μ, DifferentiableAt ℝ (fun t => form U t r (g r)) s := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
      have vp : DifferentiableAt ℝ (fun t => rotate clockB U t r) s :=
        ((time_phase (clock_jet sp).1 r).mul (du s ir r hr)).differentiableAt
      have pp := (jet r hr).1.differentiableAt
      exact pp.mul (((vp.hasDerivAt.norm_sq.differentiableAt).mul_const _).add ((differentiableAt_const (2:ℝ)).mul ((vp.inner ℝ (differentiableAt_const (g r))).pow 2)))
    have m := measurable_deriv_slice hJ mform dform
    exact ((measurable_id.pow_const 2).aemeasurable.mul (continuous_abs.measurable.comp_aemeasurable (aemeasurable_const.mul m.aemeasurable))).aestronglyMeasurable

#print axioms localDN_pair
#print axioms localDN_trapped_drift

/-- The two terms are exactly the two rows of the already differentiated
Hartree interaction used by the physical energy identity. -/
theorem hessian_row_split (U : ℝ → ℝ → ℂ) (g : ℝ → ℂ) {t r : ℝ} (hr : 0 < r)
    (iV : Integrable (fun y => k r y*‖U t y‖^4) μ)
    (iX : Integrable (fun y => k r y*(‖rotate clockB U t y‖^2*⟪rotate clockB U t y,g y⟫_ℝ)) μ) :
    let V := rotate clockB U t
    let X := fun y => ‖V y‖^2*⟪V y,g y⟫_ℝ
    (∫y, HBL.TypeIIDynamicSelection.MovingHartreeWork.halfBackground V g g (r,y) ∂μ) =
      r^2*(⟪localDN U t r (g r),g r⟫_ℝ+4*X r*radialHartreePotential X r) := by
  intro V X
  let A := ‖V r‖^2*‖g r‖^2+2*⟪V r,g r⟫_ℝ^2
  have n (y : ℝ) : ‖V y‖=‖U t y‖ := by dsimp [V,rotate]; rw [norm_mul,phase_norm,one_mul]
  have row (y : ℝ) : kernel (r,y)=r^2*k r y := by dsimp [kernel,k,α]; field_simp
  have e (y : ℝ) : MovingHartreeWork.halfBackground V g g (r,y) =
      (r^2*A)*(k r y*‖U t y‖^4)+(4*r^2*X r)*(k r y*X y) := by
    unfold MovingHartreeWork.halfBackground
    simp only [real_inner_self_eq_norm_sq]
    rw [row,n y]
    dsimp only [A,X]
    rw [n y]
    ring
  simp_rw [e]
  rw [integral_add (iV.const_mul _) (iX.const_mul _),integral_const_mul,integral_const_mul,
    ←pc,←pc,localDN_pair]
  change _=r^2*(multiplier U t r*A+_)
  dsimp only [multiplier]
  ring

#print axioms hessian_row_split

#print axioms moving_potential_jet
end HBL.TypeIIDynamicSelection.QuadraticMovingPotential
