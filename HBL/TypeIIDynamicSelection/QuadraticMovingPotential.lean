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

/-- The frozen-perturbation local linearized energy is differentiated after
integrating in the physical radial variable. Finite mass and variance suffice. -/
theorem local_block_derivative {U D : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {s l C L : ℝ} {J : Set ℝ}
    (hJ : J ∈ 𝓝 s) (hs : 4 ≤ s) (hl : 0 ≤ l) (hc : 0 ≤ C) (hL : 0 ≤ L)
    (mU : ∀ t ∈ J, Measurable (U t)) (mD : ∀ t ∈ J, Measurable (D t)) (mg : Measurable g)
    (du : ∀ t ∈ J, ∀ r>0, HasDerivAt (fun τ => U τ r) (D t r) t)
    (ub : ∀ t ∈ J, ∀ r>0, ‖U t r‖^2 ≤ C*(weight r+l*cut L r))
    (db : ∀ t ∈ J, ∀ r>0, s*(‖U t r‖*‖D t r‖) ≤ C*l)
    (iM : Integrable (fun r => r^2*‖g r‖^2) μ) (iJ : Integrable (fun r => r^4*‖g r‖^2) μ) :
    HasDerivAt (fun t => ∫r, r^2*⟪localDN U t r (g r),g r⟫_ℝ ∂μ)
      (∫r, r^2*deriv (fun t => ⟪localDN U t r (g r),g r⟫_ℝ) s ∂μ) s := by
  simp only [localDN_pair]
  let I := interior J ∩ Ioo (s/2) (2*s)
  have io : IsOpen I := isOpen_interior.inter isOpen_Ioo
  have is : s ∈ I := ⟨mem_interior_iff_mem_nhds.mpr hJ,by constructor <;> linarith⟩
  have ij {t : ℝ} (ht : t ∈ I) : t ∈ J := interior_subset ht.1
  let B := C*(1+l)
  let P := 2*(2*C)^2*(3+coefficient*l^2*L)
  let Q := 4*(2*C)^2*coefficient*(l+l^2*L)
  let T := B+P+Q+2*C*l
  have ck : 0 ≤ coefficient := by unfold coefficient; exact mul_nonneg a0 (by linarith [rowMass_nonneg,Real.pi_pos])
  have bn : 0 ≤ B := by dsimp [B]; positivity
  have pn : 0 ≤ P := by dsimp [P]; positivity
  have qn : 0 ≤ Q := by dsimp [Q]; positivity
  have x0 : 0 ≤ 2*C*l := by positivity
  have tn : 0 ≤ T := by dsimp [T]; positivity
  have bT : B ≤ T := by dsimp [T]; linarith
  have pT : P ≤ T := by dsimp [T]; linarith
  have qT : Q ≤ T := by dsimp [T]; linarith
  have xT : 2*C*l ≤ T := by dsimp [T]; linarith
  have w1 (r : ℝ) : weight r ≤ 1 := by unfold weight; exact (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg r])
  have c1 (r : ℝ) : cut L r ≤ 1 := by unfold cut; by_cases h : r ∈ Ioc 0 L <;> simp [h]
  have mform {t : ℝ} (ht : t ∈ I) : Measurable (fun r => form U t r (g r)) := by
    have mV : Measurable (rotate clockB U t) := by
      apply Measurable.mul _ (mU t (ij ht))
      unfold phase; fun_prop
    have mP : Measurable (multiplier U t) := QuadraticPhysicalForcing.potentialMeas _ ((mU t (ij ht)).norm.pow_const 4)
    unfold form; fun_prop
  have facts {t r : ℝ} (ht : t ∈ I) (hr : 0 < r) :
      DifferentiableAt ℝ (fun τ => form U τ r (g r)) t ∧
      |form U t r (g r)| ≤ 3*T^2*‖g r‖^2 ∧
      |deriv (fun τ => form U τ r (g r)) t| ≤ 24*T^2*(2+r^2)*‖g r‖^2 := by
    have hti : 1 ≤ t := by have := ht.2.1; linarith
    have tp : 0 < t := zero_lt_one.trans_le hti
    have cb : clockB t ≤ 1 := by unfold clockB; apply (div_le_one (by positivity)).2; linarith
    have db' (u : ℝ) (hu : u ∈ I) (y : ℝ) (hy : 0<y) : t*(‖U u y‖*‖D u y‖) ≤ 2*C*l := by
      nlinarith only [db u (ij hu) y hy,mul_le_mul_of_nonneg_right ht.2.2.le (mul_nonneg (norm_nonneg (U u y)) (norm_nonneg (D u y)))]
    have ub' (u : ℝ) (hu : u ∈ I) (y : ℝ) (hy : 0<y) :
        ‖U u y‖^2 ≤ 2*C*(weight y+l*cut L y) :=
      (ub u (ij hu) y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (w0 y) (mul_nonneg hl (c0 L y))))
    obtain ⟨pj,ps,pd⟩ := moving_potential_jet (io.mem_nhds ht) tp hl (by positivity : 0 ≤ 2*C) hL hr
      (fun τ hτ => mU τ (ij hτ)) (mD t (ij ht)) (fun τ hτ => du τ (ij hτ)) ub' db'
    let V := rotate clockB U t r
    have vj := (time_phase (clock_jet tp).1 r).mul (du t (ij ht) r hr)
    have vp : DifferentiableAt ℝ (fun τ => rotate clockB U τ r) t := vj.differentiableAt
    have fj : DifferentiableAt ℝ (fun τ => form U τ r (g r)) t :=
      pj.differentiableAt.mul ((vp.hasDerivAt.norm_sq.differentiableAt.mul_const _).add ((differentiableAt_const (2:ℝ)).mul ((vp.inner ℝ (differentiableAt_const (g r))).pow 2)))
    have uT : ‖U t r‖^2 ≤ T := by
      apply le_trans _ bT
      dsimp only [B]
      nlinarith only [ub t (ij ht) r hr,mul_le_mul_of_nonneg_left (c1 r) (mul_nonneg hc hl),mul_le_mul_of_nonneg_left (w1 r) hc]
    have psT : |multiplier U t r| ≤ T := by
      apply le_trans _ pT
      dsimp only [P]
      nlinarith only [ps,mul_le_mul_of_nonneg_left (w1 r) (show 0 ≤ 3*(2*C)^2 by positivity)]
    have vN : ‖V‖=‖U t r‖ := by dsimp [V,rotate]; rw [norm_mul,phase_norm,one_mul]
    have inn := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm V (g r)) 2
    rw [sq_abs,mul_pow] at inn
    have val : |form U t r (g r)| ≤ 3*T^2*‖g r‖^2 := by
      change |multiplier U t r*(‖V‖^2*‖g r‖^2+2*⟪V,g r⟫_ℝ^2)| ≤ _
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖V‖^2*‖g r‖^2+2*⟪V,g r⟫_ℝ^2)]
      have hh : ‖V‖^2*‖g r‖^2+2*⟪V,g r⟫_ℝ^2 ≤ 3*T*‖g r‖^2 := by
        rw [vN] at inn ⊢
        nlinarith only [inn,mul_le_mul_of_nonneg_right uT (sq_nonneg ‖g r‖)]
      exact (mul_le_mul psT hh (by positivity) tn).trans_eq (by ring)
    have ex := physical_local_hessian_drift U (g r) (l:=1) tp (by norm_num) cb tn
      (du t (ij ht) r hr).differentiableAt pj.differentiableAt
      (uT.trans (by nlinarith only [mul_nonneg tn (w0 r)]))
      (by rw [(du t (ij ht) r hr).deriv]; nlinarith only [db' t ht r hr,xT])
      (psT.trans (by nlinarith only [mul_nonneg tn (w0 r)]))
      (by nlinarith only [pd,qT])
    rw [abs_mul,abs_of_pos tp] at ex
    refine ⟨fj,val,?_⟩
    nlinarith only [ex,mul_le_mul_of_nonneg_right hti (abs_nonneg (deriv (fun τ => form U τ r (g r)) t)),
      mul_le_mul_of_nonneg_right (w1 r) (show 0 ≤ 24*T^2*‖g r‖^2 by positivity),
      mul_le_mul_of_nonneg_right cb (show 0 ≤ 24*T^2*r^2*‖g r‖^2 by positivity)]
  let F := fun t r => r^2*form U t r (g r)
  let F' := fun t r => r^2*deriv (fun τ => form U τ r (g r)) t
  let E := fun r => 24*T^2*(2*(r^2*‖g r‖^2)+r^4*‖g r‖^2)
  have iE : Integrable E μ := ((iM.const_mul 2).add iJ).const_mul _
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have iF : Integrable (F s) μ := (iM.const_mul (3*T^2)).mono' ((measurable_id.pow_const 2).mul (mform is)).aestronglyMeasurable (by
    filter_upwards [pos] with r hr
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (facts is hr).2.1 (sq_nonneg _)).trans_eq (by ring))
  have ms := measurable_deriv_slice (io.mem_nhds is) (fun t ht => mform ht) (pos.mono fun r hr => (facts is hr).1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=F') (bound:=E)
    (io.mem_nhds is) (Eventually.mono (io.mem_nhds is) fun t ht => ((measurable_id.pow_const 2).mul (mform ht)).aestronglyMeasurable) iF
    ((measurable_id.pow_const 2).aestronglyMeasurable.mul ms) (by
      filter_upwards [pos] with r hr
      intro t ht
      dsimp only [F',E]
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (facts ht hr).2.2 (sq_nonneg _)).trans_eq (by ring)) iE
    (pos.mono fun r hr t ht => ((facts ht hr).1.hasDerivAt).const_mul (r^2))).2

#print axioms local_block_derivative

/-- The physical local block itself has the integrable s^(-7/6) drift
at the quadratic concentration scale. -/
theorem trapped_local_block_drift {U D : ℝ → ℝ → ℂ} {s l C L A : ℝ} {J : Set ℝ}
    (a d : ℝ) (v : RayL2) (hJ : J ∈ 𝓝 s) (hs : 4 ≤ s) (hl : 0 ≤ l)
    (hl' : l ≤ s^(-(2/3):ℝ)) (hb : clockB s ≤ l) (hc : 0 ≤ C) (hL : 0 ≤ L) (hA : l*L ≤ A)
    (mU : ∀ t ∈ J, Measurable (U t)) (mD : ∀ t ∈ J, Measurable (D t))
    (du : ∀ t ∈ J, ∀ r>0, HasDerivAt (fun τ => U τ r) (D t r) t)
    (ub : ∀ t ∈ J, ∀ r>0, ‖U t r‖^2 ≤ C*(weight r+l*cut L r))
    (db : ∀ t ∈ J, ∀ r>0, s*(‖U t r‖*‖D t r‖) ≤ C*l)
    (hI : Integrable (trapDensity (fullField a d v)) μ) :
    let g := fullField a d v
    |s*deriv (fun t => ∫r, r^2*⟪localDN U t r (g r),g r⟫_ℝ ∂μ) s| ≤
      72*(driftConstant C A)^2*s^(-(1/6):ℝ)*((2304*Real.pi+2324)*reducedEnergy (Real.sqrt s) v g) := by
  intro g
  have sp : 0 < s := by linarith
  have ht : 2 ≤ Real.sqrt s := (Real.le_sqrt (by norm_num) sp.le).2 (by nlinarith)
  have jf := local_block_derivative hJ hs hl hc hL mU mD (measurable_fullField a d v) du ub db
    (trapped_physical_mass a d v ht hI).1 hI
  have est := (localDN_trapped_drift a d v hJ hs hl hl' hb hc hL hA mU (mD s (mem_of_mem_nhds hJ)) du ub db hI).2
  rw [jf.deriv,←integral_const_mul,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ est
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r),abs_mul]
  ring

#print axioms trapped_local_block_drift

#print axioms moving_potential_jet
end HBL.TypeIIDynamicSelection.QuadraticMovingPotential
