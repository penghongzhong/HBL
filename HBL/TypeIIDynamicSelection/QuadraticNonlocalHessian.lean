import HBL.TypeIIDynamicSelection.QuadraticMovingPotential
import HBL.TypeIIDynamicSelection.HartreeBackgroundSchur
import HBL.TypeIIDynamicSelection.QuadraticBubbleRadiationPotential
import HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur

/-! Actual nonlinear potential block in the quadratic energy along a
moving field, with the perturbation fixed when differentiating. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticNonlocalHessian
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
open HBL.TypeIIDynamicSelection.HartreeBackgroundSchur
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity

private abbrev μ := rayMeasure
def source (V g : ℝ → ℂ) (r : ℝ) := ‖V r‖^2*⟪V r,g r⟫_ℝ
def variation (V D g : ℝ → ℂ) (r : ℝ) :=
  2*⟪V r,D r⟫_ℝ*⟪V r,g r⟫_ℝ+‖V r‖^2*⟪D r,g r⟫_ℝ
def product (a b : ℝ → ℝ) (z : ℝ × ℝ) := kernel z*a z.1*b z.2
def pair (a b : ℝ → ℝ) := ∫r, r^2*a r*radialHartreePotential b r ∂μ
def nonlocalBlock (V g : ℝ → ℂ) := 4*pair (source V g) (source V g)

private theorem symmetry (z : ℝ × ℝ) : kernel z.swap=kernel z := by
  unfold kernel hartreeRadialLog
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [add_comm z.2 z.1,abs_sub_comm z.2 z.1]
  ring

private theorem as_pair {a b : ℝ → ℝ} (h : Integrable (product a b) (μ.prod μ)) :
    (∫z, product a b z ∂μ.prod μ) = pair a b := by
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  have e (y : ℝ) : product a b (r,y)=(2*Real.pi*hartreeKappa*r*a r)*(y*hartreeRadialLog r y*b y) := by
    dsimp [product,kernel]; ring
  simp_rw [e,integral_const_mul]
  unfold radialHartreePotential
  change 0 < r at hr
  field_simp

private theorem symmetric (a b : ℝ → ℝ) : (∫z, product a b z ∂μ.prod μ) = ∫z, product b a z ∂μ.prod μ := by
  rw [←integral_prod_swap (f:=product b a)]
  apply integral_congr_ae
  filter_upwards with z
  unfold product
  rw [symmetry]
  dsimp
  ring

private theorem jet {v : ℝ → ℂ} {d : ℂ} {s : ℝ} (h : HasDerivAt v d s) (g : ℂ) :
    HasDerivAt (fun t => ‖v t‖^2*⟪v t,g⟫_ℝ) (2*⟪v s,d⟫_ℝ*⟪v s,g⟫_ℝ+‖v s‖^2*⟪d,g⟫_ℝ) s := by
  apply (h.norm_sq.mul (h.inner ℝ (hasDerivAt_const s g))).congr_deriv
  simp

private theorem Vbound (V D g : ℂ) : |variation (fun _ => V) (fun _ => D) (fun _ => g) 0| ≤
    3*‖V‖^2*‖D‖*‖g‖ := by
  unfold variation
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (sq_nonneg ‖V‖),abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [mul_le_mul (abs_real_inner_le_norm V D) (abs_real_inner_le_norm V g)
    (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_le_mul_of_nonneg_left (abs_real_inner_le_norm D g) (sq_nonneg ‖V‖)]

private theorem pm {a b : ℝ → ℝ} (ma : Measurable a) (mb : Measurable b) : Measurable (product a b) := by
  unfold product kernel hartreeRadialLog
  fun_prop

private theorem major_prod {E : ℝ → ℝ} (mE : Measurable E) (iE : Integrable (fun r => r^3*E r^2) μ)
    (e0 : ∀ r, 0 ≤ E r) : Integrable (fun z : ℝ × ℝ => |kernel z| *E z.1*E z.2) (μ.prod μ) ∧
      (∫z, |kernel z| *E z.1*E z.2 ∂μ.prod μ) ≤ schurConstant*∫r, r^3*E r^2 ∂μ := by
  let H := fun r => Real.sqrt (Real.sqrt (E r))
  have h4 (r : ℝ) : H r^4=E r := by
    rw [show H r^4=(H r^2)^2 by ring,show H r^2=Real.sqrt (E r) from Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (e0 r)]
  have h8 (r : ℝ) : H r^8=E r^2 := by rw [show H r^8=(H r^4)^2 by ring,h4]
  have i : Integrable (fun r => r^3*H r^8) μ := by simpa only [h8] using iE
  have h := schur_envelope (E:=H) (Real.continuous_sqrt.measurable.comp (Real.continuous_sqrt.measurable.comp mE)) i
  have ev : envelope H=(fun z : ℝ × ℝ => |kernel z| * E z.1*E z.2) := funext (fun z => by simp [envelope,h4])
  simpa only [ev,h8] using h

/-- The differentiated physical quadratic form is a single cross row.
The positive envelope uses only a finite one-variable weighted norm. -/
theorem nonlocal_block_derivative {V D : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {E : ℝ → ℝ} {s : ℝ} {J : Set ℝ}
    (hJ : J ∈ 𝓝 s) (mV : ∀ t ∈ J, Measurable (V t)) (mD : Measurable (D s)) (mg : Measurable g)
    (diff : ∀ t ∈ J, ∀ r>0, HasDerivAt (fun τ => V τ r) (D t r) t)
    (mE : Measurable E) (e0 : ∀ r, 0 ≤ E r) (iE : Integrable (fun r => r^3*E r^2) μ)
    (size : ∀ t ∈ J, ∀ r>0, ‖V t r‖^3*‖g r‖ ≤ E r ∧ 3*‖V t r‖^2*‖D t r‖*‖g r‖ ≤ E r) :
    HasDerivAt (fun t => nonlocalBlock (V t) g) (8*pair (variation (V s) (D s) g) (source (V s) g)) s := by
  let X := fun t => source (V t) g
  let Y := fun t => variation (V t) (D t) g
  let A := fun z : ℝ × ℝ => |kernel z| *E z.1*E z.2
  have iA := (major_prod mE iE e0).1
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have both : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, 0 < z.1 ∧ 0 < z.2 :=
    ((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae pos).and
      ((Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae pos)
  have xs (t : ℝ) (ht : t ∈ J) (r : ℝ) (hr : 0 < r) : |X t r| ≤ E r := by
    dsimp only [X,source]
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact ((mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg _)).trans_eq (by ring)).trans (size t ht r hr).1
  have ys (t : ℝ) (ht : t ∈ J) (r : ℝ) (hr : 0 < r) : |Y t r| ≤ E r :=
    (Vbound (V t r) (D t r) (g r)).trans (size t ht r hr).2
  have mb (a b : ℝ → ℝ) (ha : ∀ r>0, |a r| ≤ E r) (hb : ∀ r>0, |b r| ≤ E r) :
      ∀ᵐ z ∂μ.prod μ, ‖product a b z‖ ≤ A z := by
    filter_upwards [both] with z hz
    dsimp only [A,product]
    simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _ hz.1) (abs_nonneg _)) (hb _ hz.2) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (e0 _))
  have j0 := mem_of_mem_nhds hJ
  have mx (t : ℝ) (ht : t ∈ J) : Measurable (X t) := by change Measurable (fun r => ‖V t r‖^2*⟪V t r,g r⟫_ℝ); have := mV t ht; fun_prop
  have my : Measurable (Y s) := by change Measurable (fun r => 2*⟪V s r,D s r⟫_ℝ*⟪V s r,g r⟫_ℝ+‖V s r‖^2*⟪D s r,g r⟫_ℝ); have := mV s j0; fun_prop
  have iXX (t : ℝ) (ht : t ∈ J) : Integrable (product (X t) (X t)) (μ.prod μ) :=
    iA.mono' (pm (mx t ht) (mx t ht)).aestronglyMeasurable (mb _ _ (xs t ht) (xs t ht))
  have iXY := iA.mono' (pm (mx s j0) my).aestronglyMeasurable (mb _ _ (xs s j0) (ys s j0))
  have iYX := iA.mono' (pm my (mx s j0)).aestronglyMeasurable (mb _ _ (ys s j0) (xs s j0))
  let dP := fun t z => product (Y t) (X t) z+product (X t) (Y t) z
  have jb (t : ℝ) (ht : t ∈ J) (r : ℝ) (hr : 0 < r) : HasDerivAt (fun τ => X τ r) (Y t r) t := jet (diff t ht r hr) (g r)
  obtain ⟨_,jt⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ.prod μ) (F:=fun t => product (X t) (X t))
    (F':=dP) (bound:=fun z => 2*A z) hJ (Eventually.mono hJ fun t ht => (iXX t ht).aestronglyMeasurable)
    (iXX s j0) (iYX.add iXY).aestronglyMeasurable (by
      filter_upwards [both] with z hz
      intro t ht
      apply (norm_add_le _ _).trans
      have h (u v : ℝ) (hu : |u| ≤ E z.1) (hv : |v| ≤ E z.2) : ‖kernel z*u*v‖ ≤ A z := by
        simp only [A,Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hv (abs_nonneg _) (mul_nonneg (abs_nonneg _) (e0 _))
      unfold product
      linarith [h _ _ (xs t ht _ hz.1) (ys t ht _ hz.2),h _ _ (ys t ht _ hz.1) (xs t ht _ hz.2)])
    (iA.const_mul 2) (by
      filter_upwards [both] with z hz
      intro t ht
      exact (((jb t ht _ hz.1).const_mul (kernel z)).mul (jb t ht _ hz.2)).congr_deriv (by dsimp [dP,product]))
  apply ((jt.const_mul 4).congr_of_eventuallyEq (Eventually.mono hJ fun t ht =>
    congrArg (fun x : ℝ => 4*x) (as_pair (iXX t ht)).symm)).congr_deriv
  dsimp only [dP]
  rw [integral_add iYX iXY,symmetric (X s) (Y s),as_pair iYX]
  ring

open HBL.TypeIIDynamicSelection.QuadraticBubbleRadiationPotential
namespace Far
abbrev window := HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur.window
abbrev integrand := HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur.integrand
end Far
private def α := 2*Real.pi*hartreeKappa
private def K (r y : ℝ) := α*(y/r*hartreeRadialLog r y)
private theorem kn {r y : ℝ} (hr : 0 < r) (hy : 0 < y) : 0 ≤ K r y :=
  mul_nonneg (by unfold α hartreeKappa; positivity) (mul_nonneg (div_nonneg hy.le hr.le) (hartreeRadialLog_nonneg _ _ hr hy))
private theorem kmeas (r : ℝ) : Measurable (K r) := by unfold K hartreeRadialLog; fun_prop
private theorem project (f : ℝ → ℝ) (r : ℝ) : radialHartreePotential f r = ∫y, K r y*f y ∂μ := by
  have e (y : ℝ) : K r y*f y=(α/r)*(y*hartreeRadialLog r y*f y) := by unfold K; ring
  simp_rw [e,integral_const_mul]
  rfl

private def core (g : ℝ → ℂ) := HBL.TypeIIDynamicSelection.QuadraticBubbleRadiationPotential.source g
private def ext (g : ℝ → ℂ) (L : ℝ) := (Ioo (0:ℝ) L).indicator (fun y => ‖g y‖)
private def pExt (g : ℝ → ℂ) (L r : ℝ) := radialHartreePotential (ext g L) r

private theorem ext_row {g : ℝ → ℂ} {X L r : ℝ} (mg : Measurable g) (hx : 0 ≤ X) (hL : 0 < L) (hr : 0 < r)
    (hg : ∀ y>0, ‖g y‖ ≤ X/Real.sqrt y) : Integrable (fun y => K r y*ext g L y) μ := by
  have ir := (row_integrable_mass hr).1
  have me : Measurable (ext g L) := mg.norm.indicator measurableSet_Ioo
  apply (ir.const_mul (α/r*(L*Real.sqrt L*X))).mono' ((kmeas r).mul me).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
  have y0 : 0 < y := hy
  have row0 : 0 ≤ row r y := div_nonneg (hartreeRadialLog_nonneg _ _ hr hy) hy.out.le
  have alp : 0 ≤ α := by unfold α hartreeKappa; positivity
  change ‖K r y*ext g L y‖ ≤ (α/r*(L*Real.sqrt L*X))*row r y
  by_cases hw : y ∈ Ioo 0 L
  · rw [ext,indicator_of_mem hw,Real.norm_of_nonneg (mul_nonneg (kn hr hy) (norm_nonneg _))]
    have e : K r y*‖g y‖ = (α/r)*(y^2*‖g y‖)*row r y := by dsimp [K,row]; field_simp
    rw [e]
    have s0 := Real.sqrt_pos.mpr y0
    have hh := (le_div_iff₀ s0).mp (hg y y0)
    have h := mul_le_mul (mul_le_mul hw.2.le (Real.sqrt_le_sqrt hw.2.le) (Real.sqrt_nonneg _) hL.le)
      hh (mul_nonneg (norm_nonneg _) s0.le) (mul_nonneg hL.le (Real.sqrt_nonneg _))
    have h' : y^2*‖g y‖ ≤ L*Real.sqrt L*X := by
      calc
        _ = (y*Real.sqrt y)*(‖g y‖*Real.sqrt y) := by nlinarith only [mul_le_mul_of_nonneg_left (Real.sq_sqrt y0.le).le (mul_nonneg y0.le (norm_nonneg (g y))),mul_le_mul_of_nonneg_left (Real.sq_sqrt y0.le).ge (mul_nonneg y0.le (norm_nonneg (g y)))]
        _ ≤ _ := h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (div_nonneg alp hr.le)) row0
  · rw [ext,indicator_of_notMem hw,mul_zero,norm_zero]
    exact mul_nonneg (by positivity) row0

private theorem ext_eval (g : ℝ → ℂ) (L r : ℝ) : pExt g L r=∫y, K r y*‖g y‖ ∂Far.window L := by
  rw [pExt,project]
  unfold ext
  simp_rw [←Set.indicator_mul_right]
  rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self]

private theorem proj_bound {g : ℝ → ℂ} {X L d C : ℝ} (mg : Measurable g) (hx : 0 ≤ X) (hl : 0 < L)
    (_hd : 0 ≤ d) (_hc : 0 ≤ C) (hg : ∀ y>0, ‖g y‖ ≤ X/Real.sqrt y)
    {Z : ℝ → ℝ} (mz : Measurable Z) (zb : ∀ y>0, |Z y| ≤ C*(core g y+d*ext g L y))
    {r : ℝ} (hr : 0 < r) :
    |radialHartreePotential Z r| ≤ C*(potential g r+d*pExt g L r) := by
  have cr := cross_potential_decay g hr hx mg hg
  have ic : Integrable (fun y => K r y*core g y) μ := by
    exact ((cr.1).const_mul α).congr (Eventually.of_forall (fun y => by dsimp [K,core,rowTerm]; ring))
  have ie := ext_row mg hx hl hr hg
  let B := fun y => C*(K r y*core g y+d*(K r y*ext g L y))
  have iB : Integrable B μ := (ic.add (ie.const_mul d)).const_mul C
  have b : ∀ᵐ y ∂μ, ‖K r y*Z y‖ ≤ B y := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (kn hr hy)]
    dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_left (zb y hy) (kn hr hy)]
  have i := iB.mono' ((kmeas _).mul mz).aestronglyMeasurable b
  have h := (norm_integral_le_integral_norm (fun y => K r y*Z y) (μ:=μ)).trans (integral_mono_ae i.norm iB b)
  dsimp only [B] at h
  rw [Real.norm_eq_abs,integral_const_mul,integral_add ic (ie.const_mul d),integral_const_mul,←project,←project,←project] at h
  exact h

private theorem far_dens (g : ℝ → ℂ) (L r : ℝ) :
    r^4*‖g r‖*pExt g L r = α*∫y, Far.integrand g (r,y) ∂Far.window L := by
  rw [ext_eval,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=L))] with y hy
  by_cases hr : r=0
  · simp [hr,Far.integrand,HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur.integrand,
      HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur.kernel,HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur.amplitude]
  · have ny : y ≠ 0 := hy.1.ne'
    dsimp [Far.integrand,HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur.integrand,
      HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur.kernel,HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur.amplitude,K]
    field_simp

private theorem moment_L1 {g : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (mg : Measurable g)
    (iJ : Integrable (fun r => r^4*‖g r‖^2) (Far.window L)) :
    Integrable (fun r => r^2*‖g r‖) (Far.window L) ∧
      (∫r, r^2*‖g r‖ ∂Far.window L) ≤ Real.sqrt L*Real.sqrt (∫r, r^4*‖g r‖^2 ∂Far.window L) := by
  let m := Far.window L
  have hm : m univ=ENNReal.ofReal L := by simp [m,Far.window,HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur.window]
  have : IsFiniteMeasure m := ⟨hm ▸ ENNReal.ofReal_lt_top⟩
  let f := fun r : ℝ => r^2*‖g r‖
  have f2 (r : ℝ) : f r^2=r^4*‖g r‖^2 := by dsimp [f]; ring
  have mf : Measurable f := (measurable_id.pow_const 2).mul mg.norm
  have h2 : MemLp f 2 m := (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).2 (by simpa only [f2] using iJ)
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=m) (f:=fun _ : ℝ => (1:ℝ)) (g:=f) Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ => zero_le_one)) (Eventually.of_forall (fun r => by dsimp [f]; positivity))
    (memLp_const _) (by simpa using h2)
  refine ⟨h2.integrable (by norm_num),?_⟩
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  simpa [Real.rpow_two,f2,measureReal_def,hm,hL.le,smul_eq_mul,m] using ht

private theorem field_base_size (V g : ℝ → ℂ) {L d C : ℝ}
    (vsize : ∀ y>0, ‖V y‖^3 ≤ C*(w y^3+(if y<L then d else 0))) (y : ℝ) (hy : 0 < y) :
    |source V g y| ≤ C*(core g y+d*ext g L y) := by
  have hh := mul_le_mul_of_nonneg_right (vsize y hy) (norm_nonneg (g y))
  have hi : |source V g y| ≤ ‖V y‖^3*‖g y‖ := by
    dsimp only [source]
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (V y) (g y)) (sq_nonneg ‖V y‖)]
  apply hi.trans (hh.trans_eq ?_)
  by_cases ht : y<L
  · simp [ht,core,QuadraticBubbleRadiationPotential.source,ext,show y ∈ Ioo 0 L from ⟨hy,ht⟩]; ring
  · simp [ht,core,QuadraticBubbleRadiationPotential.source,ext,show y ∉ Ioo 0 L from fun h => ht h.2,mul_assoc]

/-- Far chirp contribution in the actual nonlocal DN block. Its source is
the cubic pairing of this field V with this perturbation g. The two estimates
used here are the bubble-potential decay and the far-window Schur bound. -/
theorem outer_chirp_work (V g : ℝ → ℂ) {X L d b C : ℝ}
    (mg : Measurable g) (mV : Measurable V) (hx : 0 ≤ X) (hL : 0 < L) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hc : 0 ≤ C) (hg : ∀ y>0, ‖g y‖ ≤ X/Real.sqrt y)
    (vsize : ∀ y>0, ‖V y‖^3 ≤ C*(w y^3+(if y<L then d else 0)))
    (iJ : Integrable (fun r => r^4*‖g r‖^2) (Far.window L)) :
    let J := ∫r, r^4*‖g r‖^2 ∂Far.window L
    let Z := source V g
    let F := fun r => r^4*‖g r‖*|radialHartreePotential Z r|
    Integrable F (Far.window L) ∧ (b*d)*(∫r, F r ∂Far.window L) ≤
      (b*d)*C*(crossConstant*X*Real.sqrt L*Real.sqrt J+d*α*(5*rowMass+4)*L*J) := by
  intro J Z F
  have mz : Measurable Z := by change Measurable (fun r => ‖V r‖^2*⟪V r,g r⟫_ℝ); fun_prop
  have hz := field_base_size V g vsize
  have p (r : ℝ) (hr : 0 < r) := proj_bound mg hx hL hd hc hg mz hz hr
  let f := fun r => r^2*‖g r‖
  let T := fun r => r^4*‖g r‖*pExt g L r
  obtain ⟨if',bf⟩ := moment_L1 hL mg iJ
  obtain ⟨ih,bh⟩ := QuadraticFarRadiationSchur.far_radiation_schur g hL mg.aemeasurable iJ
  have iT : Integrable T (Far.window L) := (ih.integral_prod_left.const_mul α).congr
    (Eventually.of_forall fun r => (far_dens g L r).symm)
  have bT : (∫r, T r ∂Far.window L) ≤ α*(5*rowMass+4)*L*J := by
    dsimp [T]
    simp_rw [far_dens,integral_const_mul]
    rw [←integral_prod _ ih]
    nlinarith only [mul_le_mul_of_nonneg_left bh (show 0 ≤ α by unfold α hartreeKappa; positivity)]
  let B := fun r => C*((crossConstant*X)*f r+d*T r)
  have iB : Integrable B (Far.window L) := ((if'.const_mul (crossConstant*X)).add (iT.const_mul d)).const_mul C
  have bd : ∀ᵐ r ∂Far.window L, F r ≤ B r := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=L))] with r hr
    have h := (cross_potential_decay g hr.1 hx mg hg).2
    have h1 : r^2*potential g r ≤ crossConstant*X := by
      have ha := (le_div_iff₀ (by positivity)).mp h
      nlinarith only [ha,abs_nonneg (potential g r),mul_le_mul_of_nonneg_left (le_abs_self (potential g r)) (sq_nonneg r)]
    dsimp only [B,f,T,F]
    nlinarith only [mul_le_mul_of_nonneg_left (p r hr.1) (mul_nonneg (pow_nonneg hr.1.le 4) (norm_nonneg (g r))),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ C*r^2*‖g r‖ by positivity)]
  have mP := QuadraticPhysicalForcing.potentialMeas Z mz
  have mf : Measurable F := ((measurable_id.pow_const 4).mul mg.norm).mul (continuous_abs.measurable.comp mP)
  have fnn (r : ℝ) : 0 ≤ F r := by dsimp [F]; positivity
  have iF := iB.mono' mf.aestronglyMeasurable (bd.mono fun r h => (Real.norm_of_nonneg (fnn r)).symm ▸ h)
  refine ⟨iF,?_⟩
  obtain hb' := integral_mono_ae iF iB bd
  dsimp only [B] at hb'
  rw [integral_const_mul,integral_add (if'.const_mul _) (iT.const_mul _),integral_const_mul,integral_const_mul] at hb'
  have cc : 0 ≤ crossConstant := by unfold crossConstant; exact mul_nonneg (by positivity) (by linarith [rowMass_nonneg])
  have pf := mul_le_mul_of_nonneg_left bf (show 0 ≤ C*(crossConstant*X) by positivity)
  have pt := mul_le_mul_of_nonneg_left bT (mul_nonneg hc hd)
  have h : (∫r, F r ∂Far.window L) ≤ C*(crossConstant*X*Real.sqrt L*Real.sqrt J+d*α*(5*rowMass+4)*L*J) := by
    change (∫r, F r ∂Far.window L) ≤ C*((crossConstant*X)*(∫r, r^2*‖g r‖ ∂Far.window L)+d*(∫r,T r ∂Far.window L)) at hb'
    change C*(crossConstant*X)*(∫r, r^2*‖g r‖ ∂Far.window L) ≤ C*(crossConstant*X)*(Real.sqrt L*Real.sqrt J) at pf
    nlinarith only [hb',pf,pt]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hb hd)).trans_eq (by ring)

private theorem core_projection_L1 {g : ℝ → ℂ} {L : ℝ} (mg : Measurable g)
    (iH : Integrable (fun r => r^2*‖g r‖^2) (Far.window L)) :
    Integrable (fun r => r^2/(1+r^2)*‖g r‖) (Far.window L) ∧
    (∫r, r^2/(1+r^2)*‖g r‖ ∂Far.window L) ≤ Real.sqrt Real.pi*
      Real.sqrt (∫r, r^2*‖g r‖^2 ∂Far.window L) := by
  let m := Far.window L
  let f := fun r : ℝ => |r|/(1+r^2)
  let h := fun r : ℝ => |r| * ‖g r‖
  let W := fun r : ℝ => (1+r^2)⁻¹
  have wI : Integrable W volume := integrable_inv_one_add_sq
  have fbd (r : ℝ) : f r^2 ≤ W r := by dsimp [f,W]; rw [div_pow,sq_abs]; field_simp; nlinarith [sq_nonneg r]
  have fi := wI.integrableOn.mono' (μ:=volume.restrict (Ioo (0:ℝ) L))
    (show AEStronglyMeasurable (fun r => f r^2) m by apply Measurable.aestronglyMeasurable; dsimp [f]; fun_prop)
    (Eventually.of_forall fun r => (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ fbd r)
  have h2 (r : ℝ) : h r^2 = r^2*‖g r‖^2 := by dsimp [h]; rw [mul_pow,sq_abs]
  have f2 : MemLp f 2 m := (memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable; dsimp [f]; fun_prop)).2 fi
  have hlp : MemLp h 2 m := (memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable; dsimp [h]; fun_prop)).2 (by simpa only [h2] using iH)
  have ir := f2.integrable_mul hlp
  have hfg (r : ℝ) : f r*h r=r^2/(1+r^2)*‖g r‖ := by dsimp [f,h]; rw [←sq_abs r]; ring
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=m) (f:=f) (g:=h) Real.HolderConjugate.two_two
    (Eventually.of_forall fun r => by dsimp [f]; positivity) (Eventually.of_forall fun r => by dsimp [h]; positivity)
    (by simpa using f2) (by simpa using hlp)
  have fpi : (∫r, f r^2 ∂m) ≤ Real.pi :=
    (integral_mono fi wI.integrableOn fbd).trans ((setIntegral_le_integral wI (Eventually.of_forall fun r => by dsimp [W]; positivity)).trans_eq integral_univ_inv_one_add_sq)
  refine ⟨ir.congr (Eventually.of_forall hfg),?_⟩
  simp only [hfg,h2,Real.rpow_two,←Real.sqrt_eq_rpow] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt fpi) (Real.sqrt_nonneg _))

private theorem ext_energy {g : ℝ → ℂ} {L : ℝ} (_hL : 0 < L) (mg : Measurable g)
    (iH : Integrable (fun r => r^2*‖g r‖^2) (Far.window L)) :
    Integrable (fun r => r^2*‖g r‖*pExt g L r) (Far.window L) ∧
    (∫r, r^2*‖g r‖*pExt g L r ∂Far.window L) ≤ schurConstant*L*(∫r, r^2*‖g r‖^2 ∂Far.window L) := by
  let E := ext g L
  let W := Ioo (0:ℝ) L
  have me : Measurable E := mg.norm.indicator measurableSet_Ioo
  have en (r : ℝ) : 0 ≤ E r := by by_cases h : r ∈ W <;> simp [E,ext,h,W] at *
  have ch : (fun r : ℝ => r^3*E r^2) = W.indicator (fun r => r^3*‖g r‖^2) := by
    funext r; by_cases h : r ∈ W
    · simp [E,ext,show r ∈ Ioo 0 L from h,h]
    · simp [E,ext,show r ∉ Ioo 0 L from h,h]
  have bd : ∀ᵐ r ∂Far.window L, r^3*‖g r‖^2 ≤ L*(r^2*‖g r‖^2) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=L))] with r hr
    nlinarith only [mul_le_mul_of_nonneg_right hr.2.le (show 0 ≤ r^2*‖g r‖^2 by positivity)]
  have i3 : Integrable (fun r => r^3*‖g r‖^2) (Far.window L) := (iH.const_mul L).mono' (((measurable_id.pow_const 3).mul (mg.norm.pow_const 2)).aestronglyMeasurable) (by
    filter_upwards [bd,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=L))] with r h hr
    change ‖r^3*‖g r‖^2‖ ≤ L*(r^2*‖g r‖^2)
    simpa only [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le 3) (sq_nonneg _))] using h)
  have i8 : Integrable (fun r => r^3*E r^2) μ := ch ▸ ((integrable_indicator_iff measurableSet_Ioo).2 i3).integrableOn
  obtain ⟨ip,bp⟩ := major_prod me i8 en
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have nn : (fun z : ℝ × ℝ => |kernel z| * E z.1*E z.2) =ᵐ[μ.prod μ] product E E := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae pos,(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae pos] with z hx hy
    have hlog := hartreeRadialLog_nonneg _ _ hx hy
    have hk : 0 ≤ kernel z := by unfold kernel hartreeKappa; positivity
    simp [product,abs_of_nonneg hk]
  have jp := ip.congr nn
  let F := fun r => r^2*‖g r‖*pExt g L r
  have row (r : ℝ) (hr : 0 < r) : (∫y, product E E (r,y) ∂μ) = W.indicator F r := by
    have eq (y : ℝ) : product E E (r,y)=r^2*E r*(K r y*E y) := by dsimp [product,kernel,K,α]; field_simp
    simp_rw [eq,integral_const_mul,←project]
    by_cases h : r ∈ W
    · simp [E,ext,show r ∈ Ioo 0 L from h,h,F,pExt]
    · simp [E,ext,show r ∉ Ioo 0 L from h,h]
  have rr := pos.mono row
  have iw := jp.integral_prod_left.congr rr
  have intersect : W ∩ Ioi 0=W := inter_eq_left.mpr Ioo_subset_Ioi_self
  have fr : ∫r, W.indicator F r ∂μ = ∫r, F r ∂Far.window L := by
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,intersect]
  have iw' := (integrable_indicator_iff measurableSet_Ioo).mp iw
  rw [IntegrableOn,Measure.restrict_restrict measurableSet_Ioo,intersect] at iw'
  refine ⟨iw',?_⟩
  rw [integral_congr_ae nn,integral_prod _ jp,integral_congr_ae rr,fr] at bp
  rw [ch,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,intersect] at bp
  have hh := integral_mono_ae i3 (iH.const_mul L) bd
  rw [integral_const_mul] at hh
  exact bp.trans ((mul_le_mul_of_nonneg_left hh (show 0 ≤ schurConstant from mul_nonneg (abs_nonneg _) rowMass_nonneg)).trans_eq (by ring))

theorem outer_amplitude_work (V g : ℝ → ℂ) {X L d C : ℝ}
    (mg : Measurable g) (mV : Measurable V) (hx : 0 ≤ X) (hL : 0 < L) (hd : 0 ≤ d)
    (hc : 0 ≤ C) (hg : ∀ y>0, ‖g y‖ ≤ X/Real.sqrt y)
    (vsize : ∀ y>0, ‖V y‖^3 ≤ C*(w y^3+(if y<L then d else 0)))
    (iH : Integrable (fun r => r^2*‖g r‖^2) (Far.window L)) :
    let M := ∫r, r^2*‖g r‖^2 ∂Far.window L
    let Z := source V g
    let F := fun r => r^2*‖g r‖*|radialHartreePotential Z r|
    Integrable F (Far.window L) ∧ d*(∫r, F r ∂Far.window L) ≤
      d*C*(crossConstant*X*Real.sqrt Real.pi*Real.sqrt M+d*schurConstant*L*M) := by
  intro M Z F
  have mz : Measurable Z := by change Measurable (fun r => ‖V r‖^2*⟪V r,g r⟫_ℝ); fun_prop
  have p (r : ℝ) (hr : 0 < r) := proj_bound mg hx hL hd hc hg mz (field_base_size V g vsize) hr
  let f := fun r => r^2/(1+r^2)*‖g r‖
  let T := fun r => r^2*‖g r‖*pExt g L r
  obtain ⟨if',bf⟩ := core_projection_L1 mg iH
  obtain ⟨iT,bT⟩ := ext_energy hL mg iH
  let B := fun r => C*((crossConstant*X)*f r+d*T r)
  have iB : Integrable B (Far.window L) := ((if'.const_mul (crossConstant*X)).add (iT.const_mul d)).const_mul C
  have bd : ∀ᵐ r ∂Far.window L, F r ≤ B r := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=L))] with r hr
    have h := (le_abs_self _).trans (cross_potential_decay g hr.1 hx mg hg).2
    dsimp only [B,f,T,F]
    have hh := mul_le_mul_of_nonneg_left (p r hr.1) (show 0 ≤ r^2*‖g r‖ by positivity)
    have hhh := mul_le_mul_of_nonneg_left h (show 0 ≤ C*r^2*‖g r‖ by positivity)
    simp only [div_eq_mul_inv] at hhh ⊢
    nlinarith only [hh,hhh]
  have mP := QuadraticPhysicalForcing.potentialMeas Z mz
  have mf : Measurable F := ((measurable_id.pow_const 2).mul mg.norm).mul (continuous_abs.measurable.comp mP)
  have fnn (r : ℝ) : 0 ≤ F r := by dsimp [F]; positivity
  have iF := iB.mono' mf.aestronglyMeasurable (bd.mono fun r h => (Real.norm_of_nonneg (fnn r)).symm ▸ h)
  refine ⟨iF,?_⟩
  have h := integral_mono_ae iF iB bd
  dsimp only [B] at h
  rw [integral_const_mul,integral_add (if'.const_mul _) (iT.const_mul _),integral_const_mul,integral_const_mul] at h
  have cc : 0 ≤ crossConstant := by unfold crossConstant; exact mul_nonneg (by positivity) (by linarith [rowMass_nonneg])
  have pf := mul_le_mul_of_nonneg_left bf (show 0 ≤ C*(crossConstant*X) by positivity)
  have pt := mul_le_mul_of_nonneg_left bT (mul_nonneg hc hd)
  have main : (∫r, F r ∂Far.window L) ≤ C*(crossConstant*X*Real.sqrt Real.pi*Real.sqrt M+d*schurConstant*L*M) := by
    dsimp only [M,f,T] at *
    nlinarith only [h,pf,pt]
  exact (mul_le_mul_of_nonneg_left main hd).trans_eq (by ring)

private def soft (g : ℝ → ℂ) (t r : ℝ) := (w r^2+t*r^2*w r^3)*‖g r‖
private def combined (g : ℝ → ℂ) (L d t r : ℝ) := core g r+d*ext g L r+soft g t r
private theorem wpos (r : ℝ) : 0 ≤ w r := by unfold w; positivity

private theorem combined_moment (g : ℝ → ℂ) (mg : Measurable g) {L d t : ℝ} (hL : 0 < L)
    (iH : Integrable (fun r => ‖g r‖^2) μ) (iM : Integrable (fun r => r^2*‖g r‖^2) μ) :
    let E := combined g L d t
    Integrable (fun r => r^3*E r^2) μ ∧
      (∫r, r^3*E r^2 ∂μ) ≤ 8*(∫r, ‖g r‖^2 ∂μ)+4*(d^2*L+t^2)*(∫r, r^2*‖g r‖^2 ∂μ) := by
  let E := combined g L d t
  let B := fun r : ℝ => 8*‖g r‖^2+4*(d^2*L+t^2)*(r^2*‖g r‖^2)
  have iB : Integrable B μ := (iH.const_mul 8).add (iM.const_mul _)
  have me : Measurable E := by unfold E combined core QuadraticBubbleRadiationPotential.source soft ext w; fun_prop (disch := exact measurableSet_Ioo)
  have b : ∀ᵐ r ∂μ, r^3*E r^2 ≤ B r := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
    change 0 < r at hr
    have w2 : w r^2=(1+r^2)⁻¹ := by unfold w; rw [inv_pow,Real.sq_sqrt (by positivity)]
    have w4 : r^3*(w r^2)^2 ≤ 1 := by rw [w2,inv_pow,←div_eq_mul_inv]; apply (div_le_one (by positivity)).2; nlinarith [sq_nonneg (r*(r-1)),sq_nonneg r,sq_nonneg (r^2)]
    have w6 : r^3*(w r^3)^2 ≤ 1 := by
      rw [show (w r^3)^2=(w r^2)^3 by ring,w2,inv_pow,←div_eq_mul_inv]
      apply (div_le_one (by positivity)).2
      exact (pow_le_pow_left₀ hr.le (show r ≤ 1+r^2 by nlinarith [sq_nonneg (r-1)]) 3)
    have w7 : r^3*(r^2*w r^3)^2 ≤ r^2 := by
      rw [mul_pow,show (w r^3)^2=(w r^2)^3 by ring,w2,inv_pow]
      rw [show r^3*((r^2)^2*((1+r^2)^3)⁻¹)=r^7/(1+r^2)^3 by ring]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [sq_nonneg (r^3*(r-1)),sq_nonneg r,sq_nonneg (r^2),sq_nonneg (r^3),sq_nonneg (r^4)]
    have rad : r^3*(ext g L r)^2 ≤ L*(r^2*‖g r‖^2) := by
      by_cases h : r ∈ Ioo 0 L
      · rw [ext,indicator_of_mem h]
        nlinarith only [mul_le_mul_of_nonneg_right h.2.le (show 0 ≤ r^2*‖g r‖^2 by positivity)]
      · simp [ext,h]; positivity
    let a := w r^3*‖g r‖
    let b₁ := w r^2*‖g r‖
    let c := t*(r^2*w r^3)*‖g r‖
    let e := d*ext g L r
    have ds : E r=a+b₁+c+e := by dsimp [E,combined,core,QuadraticBubbleRadiationPotential.source,soft,a,b₁,c,e]; ring
    have four : (a+b₁+c+e)^2 ≤ 4*(a^2+b₁^2+c^2+e^2) := by
      nlinarith only [sq_nonneg (a-b₁),sq_nonneg (a-c),sq_nonneg (a-e),sq_nonneg (b₁-c),sq_nonneg (b₁-e),sq_nonneg (c-e)]
    rw [ds]
    dsimp only [a,b₁,c,e,B] at four ⊢
    nlinarith only [mul_le_mul_of_nonneg_left four (pow_nonneg hr.le 3),
      mul_le_mul_of_nonneg_right w6 (sq_nonneg ‖g r‖),mul_le_mul_of_nonneg_right w4 (sq_nonneg ‖g r‖),
      mul_le_mul_of_nonneg_right w7 (show 0 ≤ t^2*‖g r‖^2 by positivity),mul_le_mul_of_nonneg_left rad (sq_nonneg d)]
  have iE : Integrable (fun r => r^3*E r^2) μ := iB.mono' ((measurable_id.pow_const 3).mul (me.pow_const 2)).aestronglyMeasurable (by
    filter_upwards [b,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r h hr
    change ‖r^3*E r^2‖ ≤ B r
    rwa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.out.le 3) (sq_nonneg _))])
  refine ⟨iE,(integral_mono_ae iE iB b).trans_eq ?_⟩
  dsimp only [B]
  rw [integral_add (iH.const_mul _) (iM.const_mul _),integral_const_mul,integral_const_mul]

private theorem abs_pair_bound {a z E : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (ma : Measurable a) (mz : Measurable z) (me : Measurable E) (en : ∀ r, 0 ≤ E r)
    (iE : Integrable (fun r => r^3*E r^2) μ)
    (ha : ∀ r>0, |a r| ≤ E r) (hz : ∀ r>0, |z r| ≤ C*E r) :
    Integrable (fun r => |r^2*a r*radialHartreePotential z r|) μ ∧
    (∫r, |r^2*a r*radialHartreePotential z r| ∂μ) ≤ C*schurConstant*∫r, r^3*E r^2 ∂μ := by
  let Z := product a z
  let B := fun p : ℝ × ℝ => |kernel p| * E p.1*E p.2
  obtain ⟨iB,bB⟩ := major_prod me iE en
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have bd : ∀ᵐ p ∂μ.prod μ, ‖Z p‖ ≤ C*B p := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae pos,(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae pos] with p h1 h2
    dsimp only [Z,product,B]
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (ha _ h1) (abs_nonneg _)) (hz _ h2)
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (en _))).trans_eq (by ring)
  have i := (iB.const_mul C).mono' (pm ma mz).aestronglyMeasurable bd
  have e (r : ℝ) (hr : 0 < r) : (∫y, Z (r,y) ∂μ)=r^2*a r*radialHartreePotential z r := by
    have ee (y : ℝ) : Z (r,y)=r^2*a r*(K r y*z y) := by dsimp [Z,product,kernel,K,α]; field_simp
    simp_rw [ee,integral_const_mul,project]
  have i' := i.integral_prod_left.congr (pos.mono e)
  refine ⟨i'.abs,?_⟩
  have q : (∫r, |r^2*a r*radialHartreePotential z r| ∂μ) ≤ ∫p, ‖Z p‖ ∂μ.prod μ := by
    rw [integral_prod _ i.norm]
    apply integral_mono_ae i'.abs i.norm.integral_prod_left
    filter_upwards [pos] with r hr
    rw [←e _ hr,←Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  apply q.trans ((integral_mono_ae i.norm (iB.const_mul _) bd).trans ?_)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left bB hc).trans_eq (by ring)

theorem core_variation_work (V g : ℝ → ℂ) {L d l b C : ℝ}
    (mg : Measurable g) (mV : Measurable V) (hL : 0 < L) (hd : 0 ≤ d)
    (hl : 0 < l) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (vsize : ∀ y>0, ‖V y‖^3 ≤ C*(w y^3+(if y<L then d else 0)))
    (iH : Integrable (fun r => ‖g r‖^2) μ) (iM : Integrable (fun r => r^2*‖g r‖^2) μ) :
    let F := fun r => r^2*soft g (b/l) r*|radialHartreePotential (source V g) r|
    Integrable F μ ∧ l*(∫r, F r ∂μ) ≤ l*C*schurConstant*
      (8*(∫r, ‖g r‖^2 ∂μ)+4*(d^2*L+(b/l)^2)*(∫r, r^2*‖g r‖^2 ∂μ)) := by
  intro F
  let E := combined g L d (b/l)
  have ep (r : ℝ) : 0 ≤ ext g L r := by unfold ext; by_cases h : r ∈ Ioo 0 L <;> simp [h]
  have cp (r : ℝ) : 0 ≤ core g r := mul_nonneg (pow_nonneg (wpos r) 3) (norm_nonneg _)
  have sp (r : ℝ) : 0 ≤ soft g (b/l) r := by unfold soft; have := wpos r; positivity
  have en (r : ℝ) : 0 ≤ E r := by dsimp only [E,combined]; linarith [cp r,mul_nonneg hd (ep r),sp r]
  have des : ∀ y>0, |source V g y| ≤ C*E y := by
    intro y hy
    exact (field_base_size V g vsize y hy).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sp y)) hc)
  have bsoft (r : ℝ) (_ : 0 < r) : |soft g (b/l) r| ≤ E r := by
    rw [abs_of_nonneg (sp _)]
    dsimp only [E,combined]
    linarith [cp r,mul_nonneg hd (ep r)]
  have mz : Measurable (source V g) := by unfold source; fun_prop
  have me : Measurable E := by unfold E combined core QuadraticBubbleRadiationPotential.source soft ext w; fun_prop (disch := exact measurableSet_Ioo)
  obtain ⟨ie,be⟩ := combined_moment g mg hL (d:=d) (t:=b/l) iH iM
  obtain ⟨ii,bb⟩ := abs_pair_bound hc (show Measurable (soft g (b/l)) by unfold soft w; fun_prop) mz me en ie bsoft des
  have sr : (fun r => |r^2*soft g (b/l) r*radialHartreePotential (source V g) r|)=F := by
    funext r
    simp only [F,abs_mul,abs_of_nonneg (sq_nonneg r),abs_of_nonneg (sp r)]
  rw [sr] at ii bb
  refine ⟨ii,?_⟩
  have sc : 0 ≤ schurConstant := mul_nonneg (abs_nonneg _) rowMass_nonneg
  exact (mul_le_mul_of_nonneg_left (bb.trans (mul_le_mul_of_nonneg_left be (mul_nonneg hc sc))) hl.le).trans_eq (by ring)

private theorem window_to_ray (F : ℝ → ℝ) {L : ℝ} (i : Integrable F (Far.window L)) :
    Integrable ((Ioo (0:ℝ) L).indicator F) μ ∧
      (∫r, (Ioo (0:ℝ) L).indicator F r ∂μ)=∫r, F r ∂Far.window L := by
  have h : Ioo (0:ℝ) L ∩ Ioi 0=Ioo 0 L := inter_eq_left.mpr Ioo_subset_Ioi_self
  exact ⟨((integrable_indicator_iff measurableSet_Ioo).2 i).integrableOn,by
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,h]⟩

/-- Integrated positive envelope shared by the coefficient difference and
the slow-time derivative of the nonlocal energy. -/
def workBound (g : ℝ → ℂ) (X L l b d : ℝ) :=
    let H := ∫r, ‖g r‖^2 ∂μ
    let M := ∫r, r^2*‖g r‖^2 ∂μ
    let ML := ∫r, r^2*‖g r‖^2 ∂Far.window L
    let JL := ∫r, r^4*‖g r‖^2 ∂Far.window L
    l*schurConstant*(8*H+4*(d^2*L+(b/l)^2)*M)+
    d*(crossConstant*X*Real.sqrt Real.pi*Real.sqrt ML+d*schurConstant*L*ML)+
    b*d*(crossConstant*X*Real.sqrt L*Real.sqrt JL+d*α*(5*rowMass+4)*L*JL)

private theorem signed_work (V g : ℝ → ℂ) (Y : ℝ → ℝ) {X L l b d C : ℝ}
    (hL : 0 < L) (hl : 0 < l) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ C) (hx : 0 ≤ X)
    (mg : Measurable g) (mV : Measurable V) (mY : Measurable Y)
    (base : ∀ r>0, ‖V r‖^3 ≤ C*(w r^3+(if r<L then d else 0)))
    (changeBound : ∀ r>0, |Y r| ≤ C*(l*soft g (b/l) r+d*ext g L r+b*d*r^2*ext g L r))
    (hg : ∀ y>0, ‖g y‖ ≤ X/Real.sqrt y)
    (iH : Integrable (fun r => ‖g r‖^2) μ) (iM : Integrable (fun r => r^2*‖g r‖^2) μ)
    (iJ : Integrable (fun r => r^4*‖g r‖^2) μ) :
    |pair Y (source V g)| ≤ C^2*workBound g X L l b d := by
  let S := Ioo (0:ℝ) L
  let P := radialHartreePotential (source V g)
  let F₀ := fun r => r^2*soft g (b/l) r*|P r|
  let F₁ := fun r => r^2*‖g r‖*|P r|
  let F₂ := fun r => r^4*‖g r‖*|P r|
  have iMW := (show IntegrableOn (fun r : ℝ => r^2*‖g r‖^2) (Ioi 0) volume from iM).mono_set (show S⊆Ioi 0 from Ioo_subset_Ioi_self)
  have iJW := (show IntegrableOn (fun r : ℝ => r^4*‖g r‖^2) (Ioi 0) volume from iJ).mono_set (show S⊆Ioi 0 from Ioo_subset_Ioi_self)
  obtain ⟨i0,b0⟩ := core_variation_work V g mg mV hL hd hl hb hc base iH iM
  obtain ⟨i1,b1⟩ := outer_amplitude_work V g mg mV hx hL hd hc hg base iMW
  obtain ⟨i2,b2⟩ := outer_chirp_work V g mg mV hx hL hd hb hc hg base iJW
  obtain ⟨i1',e1⟩ := window_to_ray F₁ i1
  obtain ⟨i2',e2⟩ := window_to_ray F₂ i2
  let B := fun r => C*((l*F₀ r+d*S.indicator F₁ r)+(b*d)*S.indicator F₂ r)
  have iB : Integrable B μ := (((i0.const_mul l).add (i1'.const_mul d)).add (i2'.const_mul (b*d))).const_mul C
  let R := fun r => r^2*Y r*P r
  have mR : Measurable R := by
    have mp := QuadraticPhysicalForcing.potentialMeas (source V g) (by unfold source; fun_prop)
    dsimp only [R,P]; fun_prop
  have bd : ∀ᵐ r ∂μ, ‖R r‖ ≤ B r := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
    have yy := mul_le_mul_of_nonneg_right (changeBound r hr) (show 0 ≤ r^2*|P r| by positivity)
    dsimp only [R,B,F₀,F₁,F₂]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)]
    by_cases hw : r ∈ S
    · rw [indicator_of_mem hw,indicator_of_mem hw]
      simp only [ext,indicator_of_mem (show r ∈ Ioo 0 L from hw)] at yy
      nlinarith only [yy]
    · rw [indicator_of_notMem hw,indicator_of_notMem hw]
      simp only [ext,indicator_of_notMem (show r ∉ Ioo 0 L from hw)] at yy
      nlinarith only [yy]
  have iR := iB.mono' mR.aestronglyMeasurable bd
  have int := (norm_integral_le_integral_norm R (μ:=μ)).trans (integral_mono_ae iR.norm iB bd)
  dsimp only [R,B] at int
  have i01 : Integrable (fun r => l*F₀ r+d*S.indicator F₁ r) μ := (i0.const_mul l).add (i1'.const_mul d)
  rw [integral_const_mul,integral_add i01 (i2'.const_mul _),
    integral_add (i0.const_mul _) (i1'.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,e1,e2,Real.norm_eq_abs] at int
  dsimp only [pair,workBound]
  nlinarith only [int,mul_le_mul_of_nonneg_left b0 hc,mul_le_mul_of_nonneg_left b1 hc,mul_le_mul_of_nonneg_left b2 hc]

/-- Complete modulation-size estimate for the derivative of 4⟨X,PX⟩.
The unrotated and chirped parts of the cubic coefficient are measured
on the actual varying field, and every spatial norm is taken on g. -/
theorem full_nonlocal_drift {V D : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {J : Set ℝ} {s L l b d C X : ℝ}
    (hJ : J ∈ 𝓝 s) (hs : 0 < s) (hL : 0 < L) (hl : 0 < l) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ C) (hx : 0 ≤ X)
    (mg : Measurable g) (mV : ∀ t ∈ J, Measurable (V t)) (mD : Measurable (D s))
    (diff : ∀ t ∈ J, ∀ r>0, HasDerivAt (fun τ => V τ r) (D t r) t)
    (base : ∀ t ∈ J, ∀ r>0, ‖V t r‖^3 ≤ C*(w r^3+(if r<L then d else 0)))
    (speed : ∀ t ∈ J, ∀ r>0, s*(3*‖V t r‖^2*‖D t r‖) ≤
      C*(l*w r^2+b*r^2*w r^3+(if r<L then d*(1+b*r^2) else 0)))
    (hg : ∀ y>0, ‖g y‖ ≤ X/Real.sqrt y)
    (iH : Integrable (fun r => ‖g r‖^2) μ) (iM : Integrable (fun r => r^2*‖g r‖^2) μ)
    (iJ : Integrable (fun r => r^4*‖g r‖^2) μ) :
    let H := ∫r, ‖g r‖^2 ∂μ
    let M := ∫r, r^2*‖g r‖^2 ∂μ
    let ML := ∫r, r^2*‖g r‖^2 ∂Far.window L
    let JL := ∫r, r^4*‖g r‖^2 ∂Far.window L
    |s*deriv (fun t => nonlocalBlock (V t) g) s| ≤ 8*C^2*(
      l*schurConstant*(8*H+4*(d^2*L+(b/l)^2)*M)+
      d*(crossConstant*X*Real.sqrt Real.pi*Real.sqrt ML+d*schurConstant*L*ML)+
      b*d*(crossConstant*X*Real.sqrt L*Real.sqrt JL+d*α*(5*rowMass+4)*L*JL)) := by
  intro H M ML JL
  let S := Ioo (0:ℝ) L
  let Q := combined g L d (b/l)
  let A := C+C/s*(l+1+b*L^2)
  have sp (r : ℝ) : 0 ≤ soft g (b/l) r := by unfold soft; have := wpos r; positivity
  have ep (r : ℝ) : 0 ≤ ext g L r := by unfold ext; by_cases h : r ∈ S <;> simp [h,S] at *
  have cp (r : ℝ) : 0 ≤ core g r := mul_nonneg (pow_nonneg (wpos _) 3) (norm_nonneg _)
  have sq (r : ℝ) : soft g (b/l) r ≤ Q r := by dsimp only [Q,combined]; linarith [cp r,mul_nonneg hd (ep r)]
  have eq (r : ℝ) : d*ext g L r ≤ Q r := by dsimp only [Q,combined]; linarith [cp r,sp r]
  have q0 (r : ℝ) := (sp r).trans (sq r)
  have mQ : Measurable Q := by unfold Q combined core QuadraticBubbleRadiationPotential.source soft ext w; fun_prop (disch := exact measurableSet_Ioo)
  obtain ⟨iQ,_⟩ := combined_moment g mg hL (d:=d) (t:=b/l) iH iM
  have a0 : 0 ≤ A := by dsimp [A]; positivity
  have iA : Integrable (fun r => r^3*(A*Q r)^2) μ := (iQ.const_mul (A^2)).congr (Eventually.of_forall fun r => by dsimp; ring)
  have hbase (t : ℝ) (ht : t ∈ J) (r : ℝ) (hr : 0 < r) : ‖V t r‖^3*‖g r‖ ≤ A*Q r := by
    have hh := mul_le_mul_of_nonneg_right (base t ht r hr) (norm_nonneg (g r))
    have base' : (w r^3+(if r<L then d else 0))*‖g r‖=core g r+d*ext g L r := by
      by_cases h : r<L
      · simp [h,core,QuadraticBubbleRadiationPotential.source,ext,show r ∈ S from ⟨hr,h⟩,S]; ring
      · simp [h,core,QuadraticBubbleRadiationPotential.source,ext,hr]
    rw [mul_assoc,base'] at hh
    have hA : C ≤ A := by dsimp [A]; linarith [show 0 ≤ C/s*(l+1+b*L^2) by positivity]
    exact hh.trans (mul_le_mul (show C ≤ A from hA) (le_add_of_nonneg_right (sp r)) (add_nonneg (cp r) (mul_nonneg hd (ep r))) a0)
  have speed' (t : ℝ) (ht : t ∈ J) (r : ℝ) (hr : 0 < r) :
      s*(3*‖V t r‖^2*‖D t r‖*‖g r‖) ≤ C*(l*soft g (b/l) r+d*ext g L r+b*d*r^2*ext g L r) := by
    have h := mul_le_mul_of_nonneg_right (speed t ht r hr) (norm_nonneg (g r))
    rw [←mul_assoc s (3*‖V t r‖^2*‖D t r‖) ‖g r‖]
    apply h.trans_eq
    by_cases hi : r<L
    · simp only [hi,ite_true,soft,ext,indicator_of_mem (show r ∈ Ioo 0 L from ⟨hr,hi⟩)]
      field_simp; ring
    · simp only [hi,ite_false,soft,ext,indicator_of_notMem (show r ∉ Ioo 0 L from fun hj => hi hj.2)]
      field_simp; ring
  have hs' (t : ℝ) (ht : t ∈ J) (r : ℝ) (hr : 0 < r) : 3*‖V t r‖^2*‖D t r‖*‖g r‖ ≤ A*Q r := by
    have h0 := speed' t ht r hr
    have ht' : r^2*ext g L r ≤ L^2*ext g L r := by
      by_cases hw : r ∈ S
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hw.2.le 2) (ep r)
      · simp [ext,show r ∉ Ioo (0:ℝ) L from hw]
    apply le_of_mul_le_mul_left _ hs
    have hh : s*(A*Q r)=s*C*Q r+C*(l+1+b*L^2)*Q r := by dsimp [A]; field_simp
    rw [hh]
    nlinarith only [h0,mul_le_mul_of_nonneg_left (sq r) (mul_nonneg hc hl.le),
      mul_le_mul_of_nonneg_left (eq r) hc,mul_le_mul_of_nonneg_left ht' (show 0 ≤ C*b*d by positivity),
      mul_le_mul_of_nonneg_left (eq r) (show 0 ≤ C*b*L^2 by positivity),show 0 ≤ s*C*Q r from mul_nonneg (mul_nonneg hs.le hc) (q0 r)]
  have der := nonlocal_block_derivative hJ mV mD mg diff (measurable_const.mul mQ)
    (fun r => mul_nonneg a0 (q0 r)) iA (fun t ht r hr => ⟨hbase t ht r hr,hs' t ht r hr⟩)
  have js := mem_of_mem_nhds hJ
  let Y := fun r => s*variation (V s) (D s) g r
  have mY : Measurable Y := by dsimp only [Y,variation]; have := mV s js; fun_prop
  have dy (r : ℝ) (hr : 0 < r) : |Y r| ≤ C*(l*soft g (b/l) r+d*ext g L r+b*d*r^2*ext g L r) := by
    dsimp only [Y]
    rw [abs_mul,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (Vbound (V s r) (D s r) (g r)) hs.le).trans (speed' s js r hr)
  have row := signed_work (V s) g Y hL hl hb hd hc hx mg (mV _ js) mY (base _ js) dy hg iH iM iJ
  have mult : pair Y (source (V s) g)=s*pair (variation (V s) (D s) g) (source (V s) g) := by
    unfold pair
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    dsimp only [Y]
    ring
  rw [der.deriv,show s*(8*pair (variation (V s) (D s) g) (source (V s) g))=8*pair Y (source (V s) g) by rw [mult]; ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
  dsimp only [workBound] at row
  dsimp only [H,M,ML,JL]
  nlinarith only [row]

private theorem mutual_sources (U V g : ℝ → ℂ) {L d C : ℝ}
    (hL : 0 < L) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (mg : Measurable g) (mU : Measurable U) (mV : Measurable V)
    (u : ∀ r>0, ‖U r‖^3 ≤ C*(w r^3+(if r<L then d else 0)))
    (v : ∀ r>0, ‖V r‖^3 ≤ C*(w r^3+(if r<L then d else 0)))
    (iH : Integrable (fun r => ‖g r‖^2) μ) (iM : Integrable (fun r => r^2*‖g r‖^2) μ) :
    Integrable (product (source U g) (source V g)) (μ.prod μ) := by
  let E := combined g L d 0
  have ep (r : ℝ) : 0 ≤ ext g L r := by unfold ext; by_cases h : r ∈ Ioo 0 L <;> simp [h]
  have cp (r : ℝ) : 0 ≤ core g r := mul_nonneg (pow_nonneg (wpos r) 3) (norm_nonneg _)
  have sp (r : ℝ) : 0 ≤ soft g 0 r := by unfold soft; have := wpos r; positivity
  have en (r : ℝ) : 0 ≤ E r := by dsimp only [E,combined]; linarith [cp r,mul_nonneg hd (ep r),sp r]
  have me : Measurable E := by unfold E combined core QuadraticBubbleRadiationPotential.source soft ext w; fun_prop (disch := exact measurableSet_Ioo)
  have ie := (combined_moment g mg (d:=d) (t:=0) hL iH iM).1
  have pi := (major_prod me ie en).1.const_mul (C^2)
  have bd (W : ℝ → ℂ) (hh : ∀ r>0, ‖W r‖^3 ≤ C*(w r^3+(if r<L then d else 0))) (r : ℝ) (hr : 0 < r) :
      |source W g r| ≤ C*E r := (field_base_size W g hh r hr).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sp r)) hc)
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  apply pi.mono' (pm (by unfold source; fun_prop) (by unfold source; fun_prop)).aestronglyMeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae pos,(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae pos] with z hx hy
  dsimp only [product]
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  have h := mul_le_mul (bd U u _ hx) (bd V v _ hy) (abs_nonneg _) (mul_nonneg hc (en _))
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (kernel z))]

private theorem pair_sub (X Z : ℝ → ℝ)
    (iXX : Integrable (product X X) (μ.prod μ)) (iXZ : Integrable (product X Z) (μ.prod μ))
    (iZX : Integrable (product Z X) (μ.prod μ)) (iZZ : Integrable (product Z Z) (μ.prod μ)) :
    pair X X-pair Z Z=pair (X-Z) X+pair (X-Z) Z := by
  have e (B : ℝ → ℝ) : product (X-Z) B=product X B-product Z B := by
    funext z; dsimp [product]; ring
  have hX : Integrable (product (X-Z) X) (μ.prod μ) := e X ▸ iXX.sub iZX
  have hZ : Integrable (product (X-Z) Z) (μ.prod μ) := e Z ▸ iXZ.sub iZZ
  rw [←as_pair iXX,←as_pair iZZ,←as_pair hX,←as_pair hZ,e X,e Z]
  simp only [Pi.sub_apply]
  rw [integral_sub iXX iZX,integral_sub iXZ iZZ,symmetric Z X]
  ring

/-- Difference of the true quadratic Hartree blocks. Its hypotheses use the
vector cubic coefficients of the two backgrounds and the same test direction g. -/
theorem full_nonlocal_difference (V W g : ℝ → ℂ) {X L l b d C : ℝ}
    (hL : 0 < L) (hl : 0 < l) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ C) (hx : 0 ≤ X)
    (mg : Measurable g) (mV : Measurable V) (mW : Measurable W)
    (baseV : ∀ r>0, ‖V r‖^3 ≤ C*(w r^3+(if r<L then d else 0)))
    (baseW : ∀ r>0, ‖W r‖^3 ≤ C*(w r^3+(if r<L then d else 0)))
    (delta : ∀ r>0, ‖(‖V r‖^2 : ℝ) • V r-(‖W r‖^2 : ℝ) • W r‖ ≤
      C*(l*w r^2+b*r^2*w r^3+(if r<L then d*(1+b*r^2) else 0)))
    (hg : ∀ y>0, ‖g y‖ ≤ X/Real.sqrt y)
    (iH : Integrable (fun r => ‖g r‖^2) μ) (iM : Integrable (fun r => r^2*‖g r‖^2) μ)
    (iJ : Integrable (fun r => r^4*‖g r‖^2) μ) :
    |nonlocalBlock V g-nonlocalBlock W g| ≤ 8*C^2*workBound g X L l b d := by
  let Y := source V g-source W g
  have mY : Measurable Y := by unfold Y source; fun_prop
  have dy (r : ℝ) (hr : 0 < r) : |Y r| ≤ C*(l*soft g (b/l) r+d*ext g L r+b*d*r^2*ext g L r) := by
    have de : Y r=⟪(‖V r‖^2 : ℝ) • V r-(‖W r‖^2 : ℝ) • W r,g r⟫_ℝ := by
      simp only [Y,Pi.sub_apply,source,inner_sub_left,real_inner_smul_left]
    rw [de]
    apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_mul_of_nonneg_right (delta r hr) (norm_nonneg (g r))).trans_eq
    by_cases hi : r<L
    · simp only [hi,ite_true,soft,ext,indicator_of_mem (show r ∈ Ioo 0 L from ⟨hr,hi⟩)]
      field_simp; ring
    · simp only [hi,ite_false,soft,ext,indicator_of_notMem (show r ∉ Ioo 0 L from fun hj => hi hj.2)]
      field_simp; ring
  have q := pair_sub (source V g) (source W g)
    (mutual_sources V V g hL hd hc mg mV mV baseV baseV iH iM)
    (mutual_sources V W g hL hd hc mg mV mW baseV baseW iH iM)
    (mutual_sources W V g hL hd hc mg mW mV baseW baseV iH iM)
    (mutual_sources W W g hL hd hc mg mW mW baseW baseW iH iM)
  have bV := signed_work V g Y hL hl hb hd hc hx mg mV mY baseV dy hg iH iM iJ
  have bW := signed_work W g Y hL hl hb hd hc hx mg mW mY baseW dy hg iH iM iJ
  unfold nonlocalBlock
  rw [←mul_sub, q,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  change 4*|pair Y (source V g)+pair Y (source W g)| ≤ _
  nlinarith only [abs_add_le (pair Y (source V g)) (pair Y (source W g)),bV,bW]

#print axioms full_nonlocal_difference

#print axioms full_nonlocal_drift

#print axioms core_variation_work

#print axioms outer_amplitude_work

#print axioms outer_chirp_work

#print axioms nonlocal_block_derivative
end HBL.TypeIIDynamicSelection.QuadraticNonlocalHessian
