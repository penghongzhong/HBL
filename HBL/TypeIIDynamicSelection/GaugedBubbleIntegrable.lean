import HBL.TypeIIDynamicSelection.GaugedBubbleGlobalForcing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
namespace HBL.TypeIIDynamicSelection.GaugedBubbleIntegrable
open HBL.Modulation HBL.Modulation.Monopole GaugePhysical GaugedBubbleCore
open ParabolicShellCalculus GaugedBubbleShell GaugedBubbleGlobalForcing
open QuadraticPhaseProfile (k B)
open ConformalRadialPairing (W)

private theorem smooth_k : ContDiff ℝ (⊤:ℕ∞) k := by
  have hw : ContDiff ℝ (⊤:ℕ∞) W := by unfold W; fun_prop (disch := intro r; positivity)
  have hn (r : ℝ) : W r≠0 := by unfold W; positivity
  have eq : k = fun r => B r/W r := by
    funext r
    exact (eq_div_iff (hn r)).2 (mul_comm (k r) (W r))
  rw [eq]
  exact QuadraticPhaseProfile.phase_profile_smooth.div hw hn

private theorem equal_phase {r : ℝ} (hr : 0<r) : corePhase r=k r := by
  change (if r=0 then 0 else
    r^2/4-r*Real.arctan r+Real.log (1+r^2)+Real.arctan r/r-1) = _
  simp [k,hr.ne',dslope_of_ne _ hr.ne',slope_def_module,div_eq_mul_inv,mul_comm]

private abbrev Plane := ℝ × ℝ
private def U (p : Plane) : ℂ :=
  unitPhase (((2/3)/X p.1)*cut (a (X p.1)*p.2)*k p.2)*(bubble p.2:ℝ)
private def jet (e : Plane) (v : Plane → ℂ) (p : Plane) := fderiv ℝ v p e
private def er : Plane := (0,1)
private def et : Plane := (1,0)

private theorem U_smooth : ContDiff ℝ ∞ U := by
  have hk := smooth_k
  have hx := smooth_X
  have hw := bubble_contDiff_infty
  have ht := Real.smoothTransition.contDiff (n:=(⊤:ℕ∞))
  have has : ContDiff ℝ ∞ (fun t : ℝ => a (X t)) := by
    unfold a
    exact (hx.sqrt (fun t => (X_pos t).ne')).inv (fun t => (Real.sqrt_pos.mpr (X_pos t)).ne')
  have hβ : ContDiff ℝ ∞ (fun t : ℝ => (2/3)/X t) :=
    contDiff_const.div hx fun t => (X_pos t).ne'
  have hc : ContDiff ℝ ∞ cut := by unfold cut; fun_prop
  have hoc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have fp : ContDiff ℝ ∞ (fun p : Plane =>
      ((2/3)/X p.1)*cut (a (X p.1)*p.2)*k p.2) :=
    ((hβ.comp contDiff_fst).mul (hc.comp ((has.comp contDiff_fst).mul contDiff_snd))).mul
      (hk.comp contDiff_snd)
  exact (((hoc.comp fp).mul contDiff_const).cexp).mul (hoc.comp (hw.comp contDiff_snd))

private theorem js (e : Plane) {v : Plane → ℂ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (jet e v) :=
  (hv.fderiv_right (m:=(⊤:ℕ∞)) (by simp)).clm_apply contDiff_const

private theorem jr {v : Plane → ℂ} (hv : ContDiff ℝ ∞ v) (s r : ℝ) :
    HasDerivAt (fun y => v (s,y)) (jet er v (s,r)) r := by
  exact (hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r s).prodMk (hasDerivAt_id' r))

private theorem jt {v : Plane → ℂ} (hv : ContDiff ℝ ∞ v) (s r : ℝ) :
    HasDerivAt (fun t => v (t,r)) (jet et v (s,r)) s := by
  exact (hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s r))

/-- Multiplication of the radial operator by r clears its sole spatial
coordinate singularity. -/
private def H (p : Plane) : ℂ :=
  Complex.I*p.2*jet et U p+p.2*jet er (jet er U) p+2*jet er U p+
    ((3*p.2/(1+p.2^2)^2:ℝ):ℂ)*U p+
    Complex.I*(((2/3)/X p.1:ℝ):ℂ)*((p.2:ℂ)*U p/2+(p.2:ℂ)^2*jet er U p)

private theorem H_smooth : ContDiff ℝ ∞ H := by
  have hu := U_smooth
  have ht := js et hu
  have hr := js er hu
  have hrr := js er hr
  have ru : ContDiff ℝ ∞ (fun x : ℝ => 3*x/(1+x^2)^2) := by
    fun_prop (disch := intro x; positivity)
  have htβ : ContDiff ℝ ∞ (fun s : ℝ => (2/3)/X s) :=
    contDiff_const.div smooth_X fun t => (X_pos t).ne'
  have hoc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have y : ContDiff ℝ ∞ (fun p : Plane => (p.2:ℂ)) := hoc.comp contDiff_snd
  have cp : ContDiff ℝ ∞ (fun p : Plane => ((3*p.2/(1+p.2^2)^2:ℝ):ℂ)) :=
    hoc.comp (ru.comp contDiff_snd)
  have cb : ContDiff ℝ ∞ (fun p : Plane => (((2/3)/X p.1:ℝ):ℂ)) :=
    hoc.comp (htβ.comp contDiff_fst)
  exact (((((contDiff_const.mul y).mul ht).add (y.mul hrr)).add
    (contDiff_const.mul hr)).add (cp.mul hu)).add
      ((contDiff_const.mul cb).mul (((y.mul hu).div_const 2).add ((y.pow 2).mul hr)))

private theorem agree {s r : ℝ} (hs : 1/2≤s) (hr : 0<r) : field s r=U (s,r) := by
  simp only [field,phase,U,X_shell hs,equal_phase hr]

private theorem regularized {s r : ℝ} (hs : 1<s) (hr : 0<r) :
    residual s r = H (s,r)/(r:ℂ) := by
  have ht : (fun t => field t r)=ᶠ[𝓝 s] (fun t => U (t,r)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : 1/2<s)] with t h using agree h.le hr
  have hx : field s=ᶠ[𝓝 r] (fun x => U (s,x)) := by
    filter_upwards [Ioi_mem_nhds hr] with x h using agree (by linarith) h
  have v : deriv (fun x => U (s,x))=fun x => jet er U (s,x) := funext fun x => (jr U_smooth s x).deriv
  rw [true_local_operator s hr,op_germ (w:=fun t x => U (t,x)) ht hx,op,(jt U_smooth s r).deriv,
    v,(jr (js er U_smooth) s r).deriv,H,X_shell (by linarith : 1/2≤s)]
  have rp : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have sp : (s:ℂ)≠0 := by exact_mod_cast (zero_lt_one.trans hs).ne'
  have dn : 1+(r:ℂ)^2≠0 := by exact_mod_cast (show 1+r^2≠0 by positivity)
  push_cast
  field_simp

private def D (p : Plane) : ℝ := ‖jet er H p-H p/(p.2:ℂ)‖^2

private theorem density_eq {s r : ℝ} (hs : 1<s) (hr : 0<r) : density s r=D (s,r) := by
  have eq : residual s=ᶠ[𝓝 r] (fun x => H (s,x)/(x:ℂ)) := by
    filter_upwards [Ioi_mem_nhds hr] with x h using regularized hs h
  have rn : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hj := (jr H_smooth s r).div ((hasDerivAt_id' r).ofReal_comp) rn
  change HasDerivAt (fun y : ℝ => H (s,y)/(y:ℂ)) _ r at hj
  have h : (r:ℂ)*deriv (residual s) r=jet er H (s,r)-H (s,r)/(r:ℂ) := by
    rw [eq.deriv_eq,hj.deriv]
    dsimp
    field_simp
  have hn := congrArg norm h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hn
  unfold density D
  rw [hn]

private theorem measurable_energy : AEStronglyMeasurable energy (volume.restrict (Ioi (1:ℝ))) := by
  have dh := (js er H_smooth).continuous.measurable
  have mh := H_smooth.continuous.measurable
  have md : Measurable D := by unfold D; fun_prop
  have me := Real.continuous_sqrt.measurable.comp
    (md.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))).measurable
  apply me.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change Real.sqrt (∫ r in Ioi (0:ℝ), D (s,r))=Real.sqrt (∫ r in Ioi (0:ℝ), density s r)
  apply congrArg Real.sqrt
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun r hr => (density_eq hs hr).symm

/-- The entire genuine energy forcing of the explicit moving cutoff
belongs to ordinary L¹ in renormalized time. -/
theorem full_forcing_integrable : IntegrableOn energy (Ioi (1:ℝ)) := by
  obtain ⟨K,kp,bound⟩ := global_bound
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/4:ℝ)< -1) zero_lt_one).const_mul K).mono'
    measurable_energy
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤energy s from Real.sqrt_nonneg _)]
  exact (bound s hs.le).2

#print axioms full_forcing_integrable
end HBL.TypeIIDynamicSelection.GaugedBubbleIntegrable
