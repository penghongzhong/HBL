import HBL.TypeIIDynamicSelection.AnnularPhaseDetector
import HBL.TypeIIDynamicSelection.AnnularTerminalEnergy
import HBL.TypeIIDynamicSelection.MassShellObstruction
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The frozen zero-radiation test for the manuscript's residual and
radiation-only slow-Hessian split, permitting a fixed nonzero terminal tail. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace HBL.TypeIIDynamicSelection.FrozenProfileIncompatibility
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open AnnularPhaseDetector PhaseHessianTest
open AnnularTerminalEnergy

private def realProbe (r : ℝ) : ℝ := bubble r * thresholdBump r

private theorem probeMem : MemLp (deriv (radialU realProbe)) 2 halfLineMeasure := by
  have hc : ContDiff ℝ 1 realProbe := bubble_contDiff.mul thresholdBump.contDiff
  have hs : HasCompactSupport realProbe := thresholdBump.hasCompactSupport.mul_left
  have hq : HasCompactSupport (radialU realProbe) := hs.mul_left
  exact (radialU_contDiff_one realProbe hc).continuous_deriv_one.memLp_of_hasCompactSupport hq.deriv

/-- Canonical energy coordinate of the same real test used in the original
complex Hartree Hessian gap. -/
def energyProbe : ComplexRadialDotH1 := (smoothToRadialDotH1 realProbe probeMem, 0)

private theorem uniform_envelope (P : ℝ → ℝ → ℝ)
    (hn : ∀ s r, 0 ≤ P s r)
    (hu : ∀ δ : ℝ, 0 < δ → ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2, P s r ≤ δ) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2, P s r ≤ e s := by
  let val (s : ℝ) : Set ℝ := (P s) '' Icc 1 2
  let e (s : ℝ) := sSup (val s)
  have hr : (1:ℝ) ∈ Icc (1:ℝ) 2 := by norm_num
  have h1 (s : ℝ) : P s 1 ∈ val s := ⟨1,hr,rfl⟩
  have hb {s D : ℝ} (hd : ∀ r ∈ Icc (1:ℝ) 2, P s r ≤ D) : D ∈ upperBounds (val s) := by
    rintro _ ⟨r,hr',rfl⟩
    exact hd r hr'
  refine ⟨e, Metric.tendsto_nhds.mpr (fun ε hε => ?_), ?_⟩
  · filter_upwards [hu (ε/2) (by positivity)] with s hs
    have hbd : BddAbove (val s) := ⟨ε/2,hb hs⟩
    have he0 : 0 ≤ e s := (hn s 1).trans (le_csSup hbd (h1 s))
    have hes : e s ≤ ε/2 := csSup_le ⟨_,h1 s⟩ (hb hs)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg he0]
    linarith
  · filter_upwards [hu 1 one_pos] with s hs
    intro r hr'
    exact le_csSup ⟨1,hb hs⟩ ⟨r,hr',rfl⟩

private theorem below_inverse_time (f : ℝ → ℝ) (C p : ℝ) (hp : 1 < p)
    (hn : ∀ s, 0 ≤ f s) (hb : ∀ᶠ s in atTop, f s ≤ C*s^(-p)) :
    Tendsto (fun s => s*f s) atTop (𝓝 0) := by
  have hu := (tendsto_rpow_neg_atTop (show 0 < p-1 by linarith)).const_mul C
  rw [mul_zero] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs using mul_nonneg hs (hn s)
  · filter_upwards [eventually_gt_atTop (0:ℝ), hb] with s hs h
    calc
      _ ≤ s*(C*s^(-p)) := mul_le_mul_of_nonneg_left h hs.le
      _ = C*(s^(1:ℝ)*s^(-p)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hs]; congr 2; ring

private theorem uniform_residual
    (F : ℝ → ℝ → ℂ) (E : ℝ → ComplexRadialDotH1)
    (hrep : ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2, Represents (E s) (F s) r)
    (hE : Tendsto (fun s => s*‖E s‖) atTop (𝓝 0)) :
    ∃ z : ℝ → ℝ, Tendsto z atTop (𝓝 0) ∧
      ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2, s*‖F s r‖ ≤ z s := by
  refine ⟨fun s => 4*(s*‖E s‖),by simpa using hE.const_mul 4,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),hrep] with s hs h
  intro r hr
  exact (mul_le_mul_of_nonneg_left (representation_bound _ _ hr (h r hr)) hs).trans_eq (by ring)

/-- The complex inner-annulus integral is bounded by the physical weighted
component energies on the larger annulus. Local C¹ regularity on the shell
suffices for every integral comparison. -/
theorem complex_gradient_subannulus (U : ℝ → ℂ)
    (hd : ∀ r ∈ Icc (1:ℝ) 2, DifferentiableAt ℝ U r)
    (hc : ContinuousOn (deriv U) (Icc (1:ℝ) 2)) :
    (∫ r in (5/4:ℝ)..(7/4), ‖deriv U r‖^2) ≤
      (∫ r in Ioc (1:ℝ) 2, r^2*(deriv (fun x => (U x).re) r)^2) +
      (∫ r in Ioc (1:ℝ) 2, r^2*(deriv (fun x => (U x).im) r)^2) := by
  let J := Ioc (5/4:ℝ) (7/4)
  let K := Ioc (1:ℝ) 2
  have sub : J ⊆ K := by intro r hr; exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have cc : K ⊆ Icc (1:ℝ) 2 := Ioc_subset_Icc_self
  have hRe (r : ℝ) (hr : r ∈ Icc (1:ℝ) 2) :
      deriv (fun x => (U x).re) r = (deriv U r).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hd r hr).hasDerivAt).deriv
  have hIm (r : ℝ) (hr : r ∈ Icc (1:ℝ) 2) :
      deriv (fun x => (U x).im) r = (deriv U r).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hd r hr).hasDerivAt).deriv
  let a := fun r : ℝ => r^2*(deriv (fun x => (U x).re) r)^2
  let b := fun r : ℝ => r^2*(deriv (fun x => (U x).im) r)^2
  have ha : ContinuousOn a (Icc (1:ℝ) 2) := by
    apply ((continuousOn_id.pow 2).mul ((Complex.continuous_re.comp_continuousOn hc).pow 2)).congr
    intro r hr; dsimp [a]; rw [hRe r hr]
  have hb : ContinuousOn b (Icc (1:ℝ) 2) := by
    apply ((continuousOn_id.pow 2).mul ((Complex.continuous_im.comp_continuousOn hc).pow 2)).congr
    intro r hr; dsimp [b]; rw [hIm r hr]
  have hAi : IntegrableOn a K := ha.integrableOn_Icc.mono_set cc
  have hBi : IntegrableOn b K := hb.integrableOn_Icc.mono_set cc
  have hUi : IntegrableOn (fun r => ‖deriv U r‖^2) J :=
    (hc.norm.pow 2).integrableOn_Icc.mono_set (sub.trans cc)
  rw [intervalIntegral.integral_of_le (by norm_num)]
  calc
    _ ≤ ∫ r in J, a r + b r := by
      apply integral_mono_ae hUi ((hAi.mono_set sub).add (hBi.mono_set sub))
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (5/4:ℝ)) (b := 7/4))] with r hr
      have hK := sub hr
      have h1 : 1 ≤ r^2 := by nlinarith [hK.1, sq_nonneg (r-1)]
      have hN : ‖deriv U r‖^2 = ((deriv U r).re)^2 + ((deriv U r).im)^2 := by
        rw [Complex.sq_norm,Complex.normSq_apply]; ring
      dsimp [a,b]
      rw [hRe r (cc hK),hIm r (cc hK),← mul_add,← hN]
      exact le_mul_of_one_le_left (sq_nonneg _) h1
    _ ≤ ∫ r in K, a r + b r := setIntegral_mono_set (hAi.add hBi)
      (.of_forall fun r => by dsimp [a,b]; positivity) (ae_of_all _ sub)
    _ = _ := integral_add hAi hBi

/-- On the frozen zero-radiation clock, terminal energy matching to W with
any fixed tail and a high-order residual exclude the raw high-order
Hessian bound. The energy identities below identify the canonical field,
its residual, and the actual Hessian on one fixed physical test. -/
theorem frozen_profile_incompatible
    (U : ℝ → ℝ → ℂ) (V : ℝ → ComplexRadialDotH1) (eta : ComplexRadialDotH1)
    (ell : ℝ → ℝ) (he : ∀ s, 0 < ell s) (hlim : Tendsto ell atTop (𝓝 0))
    (henergy : Tendsto (fun s => V s - (fullBubbleRadialEnergyL2,0) -
        (spread (ell s) (he s) eta.1,spread (ell s) (he s) eta.2)) atTop (𝓝 0))
    (hu : ∀ s r, r ∈ Icc (1:ℝ) 2 → (U s r).re = trace (V s).1 r)
    (hv : ∀ s r, r ∈ Icc (1:ℝ) 2 → (U s r).im = trace (V s).2 r)
    (hdu : ∀ s, ∀ᵐ r ∂volume.restrict (Ioc (1:ℝ) 2),
      (V s).1 r = (U s r).re + r*deriv (fun x => (U s x).re) r)
    (hdv : ∀ s, ∀ᵐ r ∂volume.restrict (Ioc (1:ℝ) 2),
      (V s).2 r = (U s r).im + r*deriv (fun x => (U s x).im) r)
    (hc : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (univ ×ˢ Icc (1:ℝ) 2))
    (ht : ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => U t p.2) p.1) (univ ×ˢ Icc (1:ℝ) 2))
    (hd : ∀ t x, x ∈ Icc (1:ℝ) 2 → DifferentiableAt ℝ (fun u => U u x) t)
    (hr : ∀ᶠ s : ℝ in atTop, (∀ x ∈ Icc (1:ℝ) 2, DifferentiableAt ℝ (U s) x ∧
      DifferentiableAt ℝ (deriv (U s)) x) ∧ ContinuousOn (deriv (deriv (U s))) (Icc (1:ℝ) 2))
    (E : ℝ → ComplexRadialDotH1)
    (hrep : ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2,
      Represents (E s) (complexRadialRenormalizedResidual U ((2/3:ℝ)/s) 0 s) r)
    (C p : ℝ) (hp : 1 < p) (hE : ∀ᶠ s in atTop, ‖E s‖ ≤ C*s^(-p))
    (H : ℝ → (ComplexRadialDotH1 →L[ℝ] ComplexRadialDotH1))
    (hact : ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2, Represents (H s energyProbe) (fieldGap (U s)) r) :
    ¬ ∃ D q : ℝ, 1 < q ∧ ∀ᶠ s in atTop, ‖H s‖ ≤ D*s^(-q) := by
  rintro ⟨D,q,hq,hH⟩
  have hterm := terminal_bubble_annulus V eta ell he hlim henergy
    (fun s x => (U s x).re) (fun s x => (U s x).im) hu hv hdu hdv
  obtain ⟨e,het,heu⟩ := uniform_envelope (fun s r => ‖U s r - (bubble r : ℂ)‖)
    (fun _ _ => norm_nonneg _) (by
      intro δ hδ
      filter_upwards [hterm.1 (δ/2) (by positivity)] with s hs
      intro r hrr
      have ⟨ha,hb⟩ := hs r hrr
      have hsum := Complex.norm_le_abs_re_add_abs_im (U s r - (bubble r : ℂ))
      simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hsum
      linarith)
  obtain ⟨K,hK⟩ := hterm.2
  have hgrad : ∀ᶠ s : ℝ in atTop, (∫ x in (5/4:ℝ)..(7/4:ℝ), ‖deriv (U s) x‖^2) ≤ K := by
    filter_upwards [hr,hK] with s hs hks
    exact (complex_gradient_subannulus (U s) (fun r hr' => (hs.1 r hr').1)
      (fun r hr' => (hs.1 r hr').2.continuousAt.continuousWithinAt)).trans hks
  have hbnd : ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2, ‖U s r‖ ≤ (2:ℝ) := by
    filter_upwards [heu,het.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hs he1
    intro r hrr
    have hnorm := norm_sub_norm_le (U s r) (bubble r : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bubble_nonneg r)] at hnorm
    linarith [hs r hrr,bubble_le_one r]
  obtain ⟨z,hzt,hzu⟩ := uniform_residual _ E hrep (below_inverse_time _ C p hp (fun _ => norm_nonneg _) hE)
  exact MassShellObstruction.frozen_mass_obstruction U hc ht hd hr K hgrad e het heu z hzt hzu
    (phase_uniform_fast U H energyProbe 2 (by norm_num) hbnd hact
      (below_inverse_time _ D q hq (fun _ => norm_nonneg _) hH))

#print axioms complex_gradient_subannulus
#print axioms frozen_profile_incompatible
end HBL.TypeIIDynamicSelection.FrozenProfileIncompatibility
