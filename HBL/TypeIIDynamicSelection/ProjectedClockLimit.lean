import HBL.TypeIIDynamicSelection.SelectedModulationProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-! Recover the actual clock coordinate's limit and exact C/delta error
from a signed projected source budget. No limiting exponent is input. -/

noncomputable section
open Filter Set
open scoped Topology
namespace HBL.TypeIIDynamicSelection
open HBL.Modulation.Monopole

/-- A derivative budget from one time onward gives the sharp terminal
tail, including its exact coefficient. A limit does not need to be assumed. -/
theorem clock_limit_with_sharp_tail (m : ℝ → ℝ) (S C δ : ℝ)
    (hS : 0 < S) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hm : ∀ s, S ≤ s → DifferentiableAt ℝ m s)
    (hbound : ∀ s, S ≤ s → |deriv m s| ≤ C * s ^ (-δ-1)) :
    ∃ L : ℝ, Tendsto m atTop (𝓝 L) ∧
      ∀ s, S ≤ s → |m s - L| ≤ C / δ * s ^ (-δ) := by
  let F := fun s : ℝ => C/δ * s ^ (-δ)
  have hF (s : ℝ) (hs : S ≤ s) : HasDerivAt F (-(C * s^(-δ-1))) s := by
    have hz := Real.hasDerivAt_rpow_const (p := -δ) (Or.inl (hS.trans_le hs).ne')
    convert hz.const_mul (C/δ) using 1
    field_simp
    ring
  have hpos (s : ℝ) (hs : S ≤ s) : 0 ≤ F s := by
    exact mul_nonneg (div_nonneg hC hδ.le) (Real.rpow_nonneg (hS.le.trans hs) _)
  have hmd (s : ℝ) (hs : S ≤ s) := (hm s hs).hasDerivAt
  have hmono : MonotoneOn (fun s => m s - F s) (Ici S) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici S)
      (fun s hs => ((hmd s hs).sub (hF s hs)).continuousAt.continuousWithinAt)
      (fun s hs => ((hmd s (interior_subset hs)).sub (hF s (interior_subset hs))).hasDerivWithinAt)
    intro s hs
    have hb := (abs_le.mp (hbound s (interior_subset hs))).1
    linarith
  have hanti : AntitoneOn (fun s => m s + F s) (Ici S) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici S)
      (fun s hs => ((hmd s hs).add (hF s hs)).continuousAt.continuousWithinAt)
      (fun s hs => ((hmd s (interior_subset hs)).add (hF s (interior_subset hs))).hasDerivWithinAt)
    intro s hs
    have hb := (abs_le.mp (hbound s (interior_subset hs))).2
    linarith
  let g := fun t : ℝ => m (max S t) - F (max S t)
  have hg : Monotone g := by
    intro x y h
    exact hmono (show max S x ∈ Ici S from le_max_left S x)
      (show max S y ∈ Ici S from le_max_left S y) (max_le_max_left S h)
  have hbdd : BddAbove (range g) := by
    refine ⟨m S + F S, ?_⟩
    rintro x ⟨t, rfl⟩
    dsimp [g]
    have ha := hanti (show S ∈ Ici S from le_refl S)
      (show max S t ∈ Ici S from le_max_left S t) (le_max_left S t)
    have hp := hpos (max S t) (le_max_left _ _)
    dsimp at ha
    linarith
  let L := ⨆ t, g t
  have hl : Tendsto (fun t => m t - F t) atTop (𝓝 L) := by
    apply (tendsto_atTop_ciSup hg hbdd).congr'
    filter_upwards [eventually_ge_atTop S] with t ht
    simp [g, max_eq_right ht]
  have hFl : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_const_nhds (x := C/δ)).mul (tendsto_rpow_neg_atTop hδ)
  have hml : Tendsto m atTop (𝓝 L) := by
    simpa using hl.add hFl
  refine ⟨L, hml, ?_⟩
  intro s hs
  have hlow : m s - F s ≤ L := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop s] with t ht using hmono hs (hs.trans ht) ht
  have hupp : L ≤ m s + F s := by
    have hplus : Tendsto (fun t => m t + F t) atTop (𝓝 L) := by simpa using hml.add hFl
    apply le_of_tendsto hplus
    filter_upwards [eventually_ge_atTop s] with t ht using hanti hs (hs.trans ht) ht
  change |m s - L| ≤ F s
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The actual two compact threshold rows and a power-decaying signed
Hartree defect give an output limit, the requested strict 9/16 threshold,
and the sharp error. The initial margin pays the whole remaining drift. -/
theorem hartree_projected_budget_yields_selected_limit
    (U : ℝ → ℝ → ℂ) (q b ω : ℝ → ℝ) (S C δ d : ℝ)
    (hS : 0 < S) (hC : 0 ≤ C) (hδ : 0 < δ) (hd : 0 < d)
    (hmargin : (9:ℝ)/16 < (2 * b S * q S - 1)/4 - C/δ * S^(-δ))
    (hPDE : ∀ s, S ≤ s → ∀ᶠ t in 𝓝 s, ∀ r, 0 < r →
      complexRadialRenormalizedResidual U (b t) (ω t) t r = 0)
    (hI : ∀ s, S ≤ s → ∀ᶠ t in 𝓝 s,
      ModulationMomentIntegrable (U t) (fun r => deriv (fun x => U x r) t))
    (hOrth : ∀ s, S ≤ s → ∀ᶠ t in 𝓝 s, modulationRow (fun r => (deriv (fun x => U x r) t).re)
      (fun r => (deriv (fun x => U x r) t).im) = (0, 0))
    (hgap : ∀ s, S ≤ s → d ≤ |selectedJacobian (U s)|)
    (hjet : ∀ s, S ≤ s → ∃ N' D' : ℝ,
      HasDerivAt (fun t => q t * selectedNumerator (U t)) N' s ∧
      HasDerivAt (fun t => selectedJacobian (U t)) D' s ∧
      |N' - q s * b s * D'| ≤ (2*d) * (C*s^(-δ-1))) :
    let m := fun s => (2 * b s * q s - 1)/4
    ∃ L : ℝ, 9/16 < L ∧ Tendsto m atTop (𝓝 L) ∧
      ∀ s, S ≤ s → |deriv m s| ≤ C*s^(-δ-1) ∧ |m s - L| ≤ (C/δ)*s^(-δ) := by
  let m := fun s => (2 * b s * q s - 1)/4
  have h (s : ℝ) (hs : S ≤ s) : DifferentiableAt ℝ m s ∧ |deriv m s| ≤ C*s^(-δ-1) := by
    obtain ⟨N', D', hN, hD, hdefect⟩ := hjet s hs
    have hpr : ∀ᶠ t in 𝓝 s, selectedNumerator (U t) = b t * selectedJacobian (U t) := by
      filter_upwards [hPDE s hs, hI s hs, hOrth s hs] with t hp hi ho
      exact physical_hartree_scale_projection U (b t) (ω t) t hp hi ho
    have hne := abs_pos.mp (hd.trans_le (hgap s hs))
    refine ⟨(projected_clock_mu_derivative U q b s N' D' hpr hne hN hD).differentiableAt, ?_⟩
    have est := hartree_projected_defect_controls_clock_drift U q b ω s N' D' _ d
      (hPDE s hs) (hI s hs) (hOrth s hs) hd (hgap s hs) hN hD hdefect
    have hd2 : 2*d ≠ 0 := by positivity
    simpa only [mul_div_cancel_left₀ _ hd2] using est
  obtain ⟨L,hL,herr⟩ := clock_limit_with_sharp_tail m S C δ hS hC hδ
    (fun s hs => (h s hs).1) (fun s hs => (h s hs).2)
  refine ⟨L, ?_, hL, fun s hs => ⟨(h s hs).2, herr s hs⟩⟩
  have hs := (abs_le.mp (herr S le_rfl)).2
  dsimp [m] at hs
  linarith

#print axioms clock_limit_with_sharp_tail
#print axioms hartree_projected_budget_yields_selected_limit
end HBL.TypeIIDynamicSelection
