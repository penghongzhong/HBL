import HBL.TypeIIDynamicSelection.ParabolicShellCalculus
import HBL.TypeIIDynamicSelection.GaugedBubbleCoreEnergy
import Mathlib.Tactic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
namespace HBL.TypeIIDynamicSelection.GaugedBubbleShell
open HBL.Modulation HBL.Modulation.Monopole GaugePhysical GaugedBubbleCore GaugedBubbleFarField
open ParabolicShellCalculus

def cut (x : ℝ) := 1-Real.smoothTransition (x-1)
def phase (s r : ℝ) := ((2/3)/s)*cut (a s*r)*corePhase r
def field (s r : ℝ) : ℂ := unitPhase (phase s r)*(bubble r:ℂ)
def residual (s r : ℝ) := phasedResidual phase (2/3) s r

theorem cut_inner {x : ℝ} (hx : x≤1) : cut x=1 := by
  simp [cut,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

theorem cut_outer {x : ℝ} (hx : 2≤x) : cut x=0 := by
  simp [cut,Real.smoothTransition.one_of_one_le (by linarith : 1≤x-1)]

private def angle (p : Box) := Real.pi/2-Real.arctan (p.1/X p.2.2)
private def radiusSq (p : Box) := p.1^2+(X p.2.2)^2
private def scaledK (p : Box) :=
  (X p.2.2)^2/4-p.1*(X p.2.2)*angle p+p.1^2*Real.log (radiusSq p)+p.2.1+
    p.1^3*angle p/(X p.2.2)-p.1^2
def profile (p : Box) : ℂ :=
  unitPhase ((2/3)*cut p.2.2*scaledK p) * ((Real.sqrt (radiusSq p))⁻¹ : ℝ)

private theorem profile_smooth : ContDiff ℝ ∞ profile := by
  have hx := smooth_X
  have hn (p : Box) : X p.2.2≠0 := (X_pos _).ne'
  have hp (p : Box) : 0<radiusSq p :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (X_pos _))
  have hc : ContDiff ℝ ∞ cut := by
    have h := Real.smoothTransition.contDiff (n:=(⊤:ℕ∞))
    unfold cut
    fun_prop
  have hr : ContDiff ℝ ∞ radiusSq := by unfold radiusSq; fun_prop
  have ha : ContDiff ℝ ∞ angle := by
    have hat := Real.contDiff_arctan (n:=(⊤:ℕ∞))
    unfold angle
    fun_prop (disch := exact hn)
  have hk : ContDiff ℝ ∞ scaledK := by
    unfold scaledK
    fun_prop (disch := first | exact hn | exact fun p => (hp p).ne')
  have hoc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold profile unitPhase
  fun_prop (disch := first | exact fun p => (hp p).ne' |
    exact fun p => (Real.sqrt_pos.mpr (hp p)).ne')

private theorem shell_values {s r : ℝ} (hs : 0<s) (h : 1/2≤a s*r) :
    scaledK (coords s r)=(a s)^2*corePhase r ∧
    (Real.sqrt (radiusSq (coords s r)))⁻¹ * a s=bubble r := by
  have ap : 0<a s := by unfold a; positivity
  have rp : 0<r := by by_contra! hr; nlinarith [mul_nonpos_of_nonneg_of_nonpos ap.le hr]
  have kform : corePhase r=r^2/4-r*Real.arctan r+Real.log (1+r^2)+Real.arctan r/r-1 := by
    change (if r=0 then 0 else r^2/4-r*Real.arctan r+Real.log (1+r^2)+Real.arctan r/r-1) = _
    simp [rp.ne']
  have rad : radiusSq (coords s r)=(a s)^2*(1+r^2) := by
    simp only [radiusSq,coords,X_shell h]
    ring
  have ang : angle (coords s r)=Real.arctan r := by
    simp only [angle,coords,X_shell h]
    rw [show a s/(a s*r)=r⁻¹ by field_simp,Real.arctan_inv_of_pos rp]
    ring
  have lg : Real.log (radiusSq (coords s r))=Real.log (1+r^2)-Real.log s := by
    rw [rad,a_sq hs,show 1/s*(1+r^2)=(1+r^2)/s by ring, Real.log_div (by positivity) hs.ne']
  constructor
  · rw [scaledK,ang,lg,kform]
    simp only [coords,X_shell h,m]
    have hlog : Real.log s/s=(a s)^2*Real.log s := by rw [a_sq hs]; ring
    rw [hlog]
    field_simp
    ring
  · rw [rad,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ap.le,bubble]
    field_simp

theorem field_eq_model {s r : ℝ} (hs : 0<s) (hx : 1/2≤a s*r) :
    field s r=lift profile s r := by
  obtain ⟨hk,hw⟩ := shell_values hs hx
  unfold field lift profile
  rw [hk,← hw]
  have hp : phase s r= (2/3)*cut (coords s r).2.2*((a s)^2*corePhase r) := by
    rw [a_sq hs]
    dsimp [phase,coords]
    ring
  rw [hp]
  push_cast
  ring

private theorem unit_norm (z : ℝ) : ‖unitPhase z‖=1 := by simp [unitPhase,Complex.norm_exp]

theorem true_local_operator (s : ℝ) {r : ℝ} (hr : 0<r) : residual s r=op field s r := by
  have hn (x : ℝ) : ‖field s x‖=bubble x := by
    simp only [field,norm_mul,unit_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg (by unfold bubble; positivity)
  have nl : complexRadialHartreeNonlinearity (field s) r =
      (3/(1+(r:ℂ)^2)^2)*field s r := by
    simp only [complexRadialHartreeNonlinearity,hn,radialHartreePotential_bubble_four hr,
      Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
    have hq : ((bubble r:ℂ)^2)=(1+(r:ℂ)^2)⁻¹ := by
      exact_mod_cast (show bubble r^2=(1+r^2)⁻¹ by rw [bubble,inv_pow,Real.sq_sqrt (by positivity)])
    rw [hq]
    field_simp [show 1+(r:ℂ)^2≠0 by exact_mod_cast (show 1+r^2≠0 by positivity)]
  change complexRadialRenormalizedResidual field ((2/3)/s) 0 s r=_
  rw [complexRadialRenormalizedResidual,nl,complexRadialLaplacian,complexRadialDilation,op]
  push_cast
  ring

theorem op_germ {v w : ℝ → ℝ → ℂ} {s r : ℝ}
    (ht : (fun t => v t r)=ᶠ[𝓝 s] (fun t => w t r)) (hx : v s=ᶠ[𝓝 r] w s) :
    op v s r=op w s r := by
  unfold op
  rw [ht.deriv_eq,hx.deriv_eq,hx.deriv.deriv_eq,hx.eq_of_nhds]

theorem a_cont {s : ℝ} (hs : 0<s) : ContinuousAt a s := by
  unfold a
  fun_prop (disch := positivity)

theorem shell_agrees {s r : ℝ} (hs : 0<s) (hx : 1/2<a s*r) :
    residual s r=op (lift profile) s r := by
  have ap : 0<a s := by unfold a; positivity
  have rp : 0<r := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos ap.le h]
  rw [true_local_operator s rp]
  apply op_germ
  · filter_upwards [Ioi_mem_nhds hs,((a_cont hs).mul continuousAt_const).eventually
      (lt_mem_nhds hx)] with t ht hx'
    exact field_eq_model ht hx'.le
  · filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
      (lt_mem_nhds hx)] with y hy using field_eq_model hs hy.le

/-- The actual Hartree residual of one concrete moving-cutoff reference
has the critical matching-shell gradient bound uniformly in time. -/
theorem shell_gradient :
    ∃ C : ℝ, 0≤C ∧ ∀ {s r : ℝ}, 1≤s → 1≤a s*r → a s*r≤2 →
      ‖deriv (residual s) r‖≤C/s^2 := by
  obtain ⟨C,hC,bound⟩ := uniform_gradient profile profile_smooth
  refine ⟨C,hC,?_⟩
  intro s r hs hr hhi
  have sp := zero_lt_one.trans_le hs
  have hn : ∀ᶠ y in 𝓝 r, 1/2<a s*y :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds (by linarith : (1/2:ℝ)<a s*r))
  have eq : residual s=ᶠ[𝓝 r] op (lift profile) s := by
    filter_upwards [hn] with y hy using shell_agrees sp hy
  rw [eq.deriv_eq]
  calc
    _ ≤ C*(a s)^4 := bound hs hr hhi
    _ = _ := by rw [show a s^4=(a s^2)^2 by ring,a_sq sp]; ring

#print axioms field_eq_model
#print axioms true_local_operator
#print axioms shell_gradient
end HBL.TypeIIDynamicSelection.GaugedBubbleShell
