import HBL.TypeIIDynamicSelection.QuadraticCenteredGradient
import HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The fixed terminal radiation supplies the required weighted density jets.
Its actual rescaled potential consequently has a gradient O(ℓ³r) at the axis. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticRadiationGradient
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticCentralPotential (centralMoment c)
open HBL.TypeIIDynamicSelection.QuadraticCenteredGradient
open HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation (cutoff radiation)

set_option maxHeartbeats 1200000 in
theorem quartic_density_gradient {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (sp : HasCompactSupport p) :
    let f := fun y => y^4*p y
    ∃ C : ℝ, ∀ r, 0<r → DifferentiableAt ℝ (radialHartreePotential f) r ∧
      |deriv (radialHartreePotential f) r| ≤ C*r ∧
      r*deriv (radialHartreePotential f) r=radialHartreePotential (eulerDensity f) r-centralMoment (eulerDensity f) := by
  let f := fun y : ℝ => y^4*p y
  have cf : ContDiff ℝ 1 f := (contDiff_id.pow 4).mul hp
  have sf : HasCompactSupport f := sp.mul_left (f:=fun y : ℝ => y^4)
  have df : Differentiable ℝ f := cf.differentiable (by decide)
  have idf : IntegrableOn f (Ioi 0) := (cf.continuous.integrable_of_hasCompactSupport sf).integrableOn
  let j := fun y : ℝ => |f y|+|y*deriv f y|
  have cj : Continuous j := cf.continuous.abs.add (continuous_id.mul cf.continuous_deriv_one).abs
  have sj : HasCompactSupport j := sf.norm.add (sf.deriv.mul_left (f:=id)).norm
  obtain ⟨B,hB⟩ := sj.exists_bound_of_continuous cj
  have b (y : ℝ) (_ : 0<y) : |f y|+|y*deriv f y| ≤ B :=
    (le_abs_self (j y)).trans (hB y)
  let P := fun y => 5*p y+y*deriv p y
  have cp : Continuous P := (continuous_const.mul hp.continuous).add (continuous_id.mul hp.continuous_deriv_one)
  have sP : HasCompactSupport P := (sp.mul_left (f:=fun _ => 5)).add (sp.deriv.mul_left (f:=id))
  have ep : eulerDensity f=fun y => y^4*P y := by
    funext y
    have h := (((hasDerivAt_id y).pow 4).mul ((hp.differentiable (by decide) y).hasDerivAt)).deriv
    change y^4*p y+y*deriv (fun x : ℝ => x^4*p x) y=_
    rw [show deriv (fun x : ℝ => x^4*p x) y=4*y^3*1*p y+y^4*deriv p y from h]
    dsimp [P]; ring
  have ig : IntegrableOn (eulerDensity f) (Ioi 0) := by
    rw [ep]
    have sc4 : HasCompactSupport (fun y : ℝ => y^4*P y) := sP.mul_left (f:=fun y : ℝ => y^4)
    have cc4 : Continuous (fun y : ℝ => y^4*P y) := (continuous_id.pow 4).mul cp
    exact (cc4.integrable_of_hasCompactSupport sc4).integrableOn
  obtain ⟨A,ha⟩ := (sP.mul_left (f:=fun y : ℝ => y^3)).exists_bound_of_continuous ((continuous_id.pow 3).mul cp)
  have a0 : 0≤A := (norm_nonneg _).trans (ha 0)
  have ag (y : ℝ) (hy : 0<y) : |eulerDensity f y| ≤ A*y := by
    rw [ep]; change |y^4*P y| ≤ _
    rw [show y^4*P y = (y^3*P y)*y by ring,abs_mul,abs_of_pos hy]
    exact mul_le_mul_of_nonneg_right (ha y) hy.le
  have iw : IntegrableOn (fun y => |eulerDensity f y|/y^2) (Ioi 0) := by
    have sc2 : HasCompactSupport (fun y : ℝ => y^2*P y) := sP.mul_left (f:=fun y : ℝ => y^2)
    have cc2 : Continuous (fun y : ℝ => y^2*P y) := (continuous_id.pow 2).mul cp
    have it := (cc2.integrable_of_hasCompactSupport (μ:=volume) sc2).abs.integrableOn (s:=Ioi 0)
    apply it.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    rw [ep,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos hy]
    field_simp
  refine ⟨_,fun r hr => ⟨(true_centered_gradient hr cf.continuous.measurable idf (fun y _ => df y) b).1,
    true_weighted_gradient hr a0 cf.continuous.measurable idf (fun y _ => df y) b ig ag iw,?_⟩⟩
  have mE : Measurable (eulerDensity f) := cf.continuous.measurable.add (measurable_id.mul (measurable_deriv f))
  have bE (y : ℝ) (hy : 0<y) : |eulerDensity f y| ≤ B := (abs_add_le _ _).trans (b y hy)
  have e := (true_gradient_with_identity hr cf.continuous.measurable idf (fun y _ => df y) b).2.2.2
  rw [e,center_repr hr mE ig bE]
  unfold eulerDensity
  ring

theorem rescale_potential (f : ℝ → ℝ) {l r : ℝ} (hl : 0<l) (hr : 0<r) :
    radialHartreePotential (fun y => l^2*f (l*y)) r = l*radialHartreePotential f (l*r) := by
  have h := integral_comp_mul_left_Ioi' (fun y => y*hartreeRadialLog (l*r) y*f y) 0 hl
  have e (z : ℝ) : l*z*hartreeRadialLog (l*r) (l*z)*f (l*z) = (1/l)*(z*hartreeRadialLog r z*(l^2*f (l*z))) := by
    unfold hartreeRadialLog
    rw [← mul_add,← mul_sub,abs_mul,abs_of_pos hl,mul_div_mul_left _ _ hl.ne']
    field_simp
  simp only [e,smul_eq_mul,mul_zero,integral_const_mul] at h
  let I := ∫ z in Ioi (0:ℝ), z*hartreeRadialLog r z*(l^2*f (l*z))
  unfold radialHartreePotential
  rw [← h]
  change 2*Real.pi*hartreeKappa/r*I=l*(2*Real.pi*hartreeKappa/(l*r)*(l*(1/l*I)))
  field_simp

theorem radiation_quartic_factor {δ : ℝ} (hδ : 0<δ) (d : ℝ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) p ∧ HasCompactSupport p ∧
      (fun y => radiation δ d y^4) = fun y => y^4*p y := by
  have cut : ContDiff ℝ (⊤ : ℕ∞) (QuadraticTerminalRadiation.cutoff δ) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x=0
    · subst x
      apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (show -δ<0 by linarith) hδ] with y hy
      have hh : |y| ≤ δ := (abs_lt.mpr hy).le
      simp [QuadraticTerminalRadiation.cutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hδ).2 hh))]
    · exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp x
        (((contDiffAt_abs hx).div_const δ).sub contDiffAt_const))
  have sc : HasCompactSupport (QuadraticTerminalRadiation.cutoff δ) := by
    apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (-(2*δ)) (2*δ)) isCompact_Icc
    intro y hy
    by_contra no
    have u : 2*δ≤|y| := by
      by_contra! n
      exact no ⟨(abs_lt.mp n).1.le,(abs_lt.mp n).2.le⟩
    have hu : 1≤|y|/δ-1 := by linarith [(le_div_iff₀ hδ).2 (show 2*δ≤|y| from u)]
    exact hy (by simp [QuadraticTerminalRadiation.cutoff,Real.smoothTransition.one_of_one_le hu])
  let q := fun y => QuadraticTerminalRadiation.cutoff δ y*(1/2+d*y)
  have cq : ContDiff ℝ (⊤ : ℕ∞) q := cut.mul (contDiff_const.add (contDiff_const.mul contDiff_id))
  have sq : HasCompactSupport q := sc.mul_right (f':=fun y => 1/2+d*y)
  have sq4 : HasCompactSupport (fun y => q y^4) := by
    have eq4 : (fun y => q y^4) = (fun y => q y^3)*q := by funext y; exact pow_succ (q y) 3
    rw [eq4]; exact sq.mul_left
  exact ⟨fun y => q y^4,cq.pow 4,sq4,by funext y; dsimp [radiation,q]; ring⟩

set_option maxHeartbeats 900000 in
theorem radiative_gradient {δ : ℝ} (hδ : 0<δ) (d : ℝ) :
    ∃ C : ℝ, ∀ l, 0<l → ∀ r, 0<r →
      |deriv (radialHartreePotential (fun y => l^2*radiation δ d (l*y)^4)) r| ≤ C*l^3*r := by
  obtain ⟨p,hp,sp,eq⟩ := radiation_quartic_factor hδ d
  obtain ⟨C,H⟩ := quartic_density_gradient (hp.of_le (by simp)) sp
  let f := fun y => radiation δ d y^4
  have all (x : ℝ) (hx : 0<x) : DifferentiableAt ℝ (radialHartreePotential f) x ∧
      |deriv (radialHartreePotential f) x| ≤ C*x := by
    change DifferentiableAt ℝ (radialHartreePotential (fun y => radiation δ d y^4)) x ∧ _
    change DifferentiableAt ℝ (radialHartreePotential (fun y => radiation δ d y^4)) x ∧
      |deriv (radialHartreePotential (fun y => radiation δ d y^4)) x| ≤ C*x
    rw [eq]; exact ⟨(H x hx).1,(H x hx).2.1⟩
  refine ⟨C,fun l hl r hr => ?_⟩
  have germ : radialHartreePotential (fun y => l^2*f (l*y)) =ᶠ[𝓝 r] fun y => l*radialHartreePotential f (l*y) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using rescale_potential f hl hy
  have hh := (((all _ (mul_pos hl hr)).1.hasDerivAt.comp r ((hasDerivAt_id r).const_mul l)).const_mul l).congr_of_eventuallyEq germ
  change |deriv (radialHartreePotential (fun y => l^2*f (l*y))) r| ≤ _
  rw [hh.deriv,abs_mul,abs_mul,abs_of_pos hl,abs_mul,abs_one,mul_one]
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (all _ (mul_pos hl hr)).2 hl.le) hl.le
  rw [abs_of_pos hl]
  nlinarith only [b]

#print axioms radiative_gradient
end HBL.TypeIIDynamicSelection.QuadraticRadiationGradient
