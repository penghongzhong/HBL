import HBL.AffineTailCutoff
import HBL.TypeIIDynamicSelection.ActualRadiationScaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Self-consistent quadratic radial jet for the physical terminal radiation.
The terminal datum and the central quartic moment in the equation are the
same function. The radius is explicit. -/
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.RadiationCurvature
open HBL.Modulation.AffineTail

def terminalJet (δ d r : ℝ) : ℝ := (1-cutoff (r/δ))*(r/2+d*r^2)

def terminalDatum (δ d r : ℝ) : ℂ := Complex.I*(terminalJet δ d r : ℂ)

private def K (δ d : ℝ) := ∫ r in (0:ℝ)..(2*δ), (terminalJet δ d r)^4

private theorem contJet (δ : ℝ) :
    Continuous (fun p : ℝ × ℝ => terminalJet δ p.1 p.2) := by
  have h := cutoff_contDiff_infty.continuous
  unfold terminalJet
  fun_prop

private theorem contK (δ : ℝ) : Continuous (K δ) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (contJet δ).pow 4

private theorem core_eq {δ d r : ℝ} (hδ : 0 < δ) (hr : r ≤ δ) :
    terminalJet δ d r = r/2+d*r^2 := by
  simp [terminalJet,cutoff_zero_of_le_one _ ((div_le_one hδ).mpr hr)]

private theorem off_eq {δ d r : ℝ} (hδ : 0 < δ) (hr : 2*δ ≤ r) :
    terminalJet δ d r = 0 := by
  simp [terminalJet,cutoff_one_of_two_le _ ((le_div_iff₀ hδ).mpr hr)]

theorem moment_exact (δ d : ℝ) (hδ : 0 < δ) :
    hartreeKappa * radialPhysicalQuarticMoment (terminalDatum δ d) =
      hartreeKappa*(4*Real.pi)*K δ d := by
  have hi : (∫ r in Ioi (0:ℝ), (terminalJet δ d r)^4) = K δ d := by
    rw [K,intervalIntegral.integral_of_le (by positivity)]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro r hr
    have hh : 2*δ ≤ r := le_of_lt (lt_of_not_ge (fun hh => hr.2 ⟨hr.1,hh⟩))
    simp [off_eq hδ hh]
  have hn (r : ℝ) : ‖terminalDatum δ d r‖^4 = (terminalJet δ d r)^4 := by
    simp only [terminalDatum,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [← abs_pow,abs_of_nonneg (by positivity)]
  simp only [radialPhysicalQuarticMoment,hn,hi,mul_assoc]

private theorem nonneg_base {δ d r : ℝ} (hδ : δ ≤ 1/8)
    (hd : -1 ≤ d) (hr : r ∈ Icc (0:ℝ) (2*δ)) : 0 ≤ r/2+d*r^2 := by
  have hr1 : r ≤ 1/4 := by linarith [hr.2]
  nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr1),mul_le_mul_of_nonneg_right hd (sq_nonneg r)]

private theorem weight_nonneg (δ r : ℝ) : 0 ≤ 1-cutoff (r/δ) :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private theorem fixed_cont (δ d : ℝ) : Continuous (fun r => (terminalJet δ d r)^4) :=
  ((contJet δ).comp (continuous_const.prodMk continuous_id)).pow 4

private theorem monoK {δ : ℝ} (hδ : 0 < δ) (hS : δ ≤ 1/8) {d e : ℝ}
    (hd : -1 ≤ d) (hde : d ≤ e) : K δ d ≤ K δ e := by
  apply intervalIntegral.integral_mono_on (by positivity) ((fixed_cont δ d).intervalIntegrable ..)
    ((fixed_cont δ e).intervalIntegrable ..)
  intro r hr
  apply pow_le_pow_left₀ (mul_nonneg (weight_nonneg δ r) (nonneg_base hS hd hr))
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg δ r)
  linarith [mul_le_mul_of_nonneg_right hde (sq_nonneg r)]

private theorem posK {δ : ℝ} (hδ : 0 < δ) (hS : δ ≤ 1/8) {d : ℝ} (hd : -1 ≤ d) :
    0 < K δ d := by
  apply intervalIntegral.integral_pos (by positivity) (fixed_cont δ d).continuousOn (fun _ _ => by positivity)
  refine ⟨δ/2,⟨by linarith,by linarith⟩,?_⟩
  rw [core_eq hδ (by linarith : δ/2 ≤ δ)]
  have hb : 0 < δ/2/2+d*(δ/2)^2 := by
    have hl : δ/2 < 1/4 := by linarith
    nlinarith [mul_pos (half_pos hδ) (sub_pos.mpr hl), mul_le_mul_of_nonneg_right hd (sq_nonneg (δ/2))]
  positivity

private theorem smallK {δ : ℝ} (hδ : 0 < δ) (hS : δ ≤ 1/8) : K δ (-1) ≤ 2*δ := by
  have h : K δ (-1) ≤ ∫ _r in (0:ℝ)..(2*δ), (1:ℝ) := by
    apply intervalIntegral.integral_mono_on (by positivity) ((fixed_cont δ (-1)).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..)
    intro r hr
    apply pow_le_one₀ (mul_nonneg (weight_nonneg δ r) (nonneg_base hS le_rfl hr))
    apply (mul_le_of_le_one_left (nonneg_base hS le_rfl hr)
      (show 1-cutoff (r/δ) ≤ 1 by linarith [show 0 ≤ cutoff (r/δ) from Real.smoothTransition.nonneg _])).trans
    nlinarith [hr.2,sq_nonneg r]
  simpa using h

/-- The quadratic correction is unique throughout [-1,1], is strictly
negative, and produces a strictly positive actual terminal quartic moment. -/
theorem exists_unique_calibrated_curvature (δ : ℝ) (hδ : 0 < δ) (hS : δ ≤ 1/8) :
    ∃ d ∈ Ioo (-1:ℝ) 0,
      0 < hartreeKappa * radialPhysicalQuarticMoment (terminalDatum δ d) ∧
      6*d = (-Real.pi/8)*(hartreeKappa * radialPhysicalQuarticMoment (terminalDatum δ d)) ∧
      ∀ e ∈ Icc (-1:ℝ) 1,
        6*e = (-Real.pi/8)*(hartreeKappa * radialPhysicalQuarticMoment (terminalDatum δ e)) → e = d := by
  let F := fun d : ℝ => 4*d + K δ d
  have hf : Continuous F := (continuous_const.mul continuous_id).add (contK δ)
  have eq (d : ℝ) : 6*d = (-Real.pi/8)*(hartreeKappa * radialPhysicalQuarticMoment (terminalDatum δ d)) ↔ F d = 0 := by
    rw [moment_exact δ d hδ]
    have c : (-Real.pi/8) * (hartreeKappa*(4*Real.pi)*K δ d) = (-3/2 : ℝ)*K δ d := by
      unfold hartreeKappa
      field_simp [Real.pi_ne_zero]
      ring
    rw [c]
    dsimp [F]
    constructor <;> intro h <;> linarith
  have ha : F (-1) < 0 := by dsimp [F]; linarith [smallK hδ hS]
  have hb : 0 < F 0 := by simpa [F] using posK hδ hS (by norm_num : (-1:ℝ) ≤ 0)
  obtain ⟨d,hd,hroot⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 0)
    hf.continuousOn (show (0:ℝ) ∈ Icc (F (-1)) (F 0) from ⟨ha.le,hb.le⟩)
  have hdl : -1 < d := lt_of_le_of_ne hd.1 (fun h => by simp only [h,hroot,lt_self_iff_false] at ha)
  have hdu : d < 0 := lt_of_le_of_ne hd.2 (fun h => by subst d; linarith)
  refine ⟨d,⟨hdl,hdu⟩,?_,(eq d).mpr hroot,?_⟩
  · rw [moment_exact δ d hδ]
    have hp := posK hδ hS hd.1
    unfold hartreeKappa
    positivity
  · intro e he heq
    have he0 := (eq e).mp heq
    change 4*e + K δ e = 0 at he0
    change 4*d + K δ d = 0 at hroot
    rcases lt_trichotomy e d with h|h|h
    · linarith [monoK hδ hS he.1 h.le]
    · exact h
    · linarith [monoK hδ hS hd.1 h.le]

#print axioms moment_exact
#print axioms exists_unique_calibrated_curvature
end HBL.TypeIIDynamicSelection.RadiationCurvature
