import HBL.TypeIIDynamicSelection.QuadraticCentralPotential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Existence of the actual compact terminal radiation with its central
matching condition, using the true positive-radius Riesz potential. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticCentralPotential

def cutoff (δ r : ℝ) := 1-Real.smoothTransition (|r|/δ-1)
def radiation (δ d r : ℝ) := cutoff δ r * (r/2+d*r^2)

private theorem hc (δ : ℝ) : Continuous (cutoff δ) := by
  unfold cutoff
  exact continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_abs.div_const δ).sub continuous_const))
private theorem hv (δ d : ℝ) : Continuous (radiation δ d) := by
  unfold radiation
  exact (hc δ).mul ((continuous_id.div_const 2).add (continuous_const.mul (continuous_id.pow 2)))

private theorem unit {δ r : ℝ} (hd : 0 < δ) (hr : |r| ≤ δ) : cutoff δ r = 1 := by
  simp [cutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hd).mpr hr))]
private theorem off {δ r : ℝ} (hd : 0 < δ) (hr : 2*δ ≤ |r|) : cutoff δ r = 0 := by
  have hx : 1 ≤ |r|/δ-1 := by linarith [(le_div_iff₀ hd).mpr (show 2*δ ≤ |r| from hr)]
  simp [cutoff,Real.smoothTransition.one_of_one_le hx]
private theorem compact_cutoff {δ : ℝ} (hd : 0 < δ) : HasCompactSupport (cutoff δ) := by
  apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (-(2*δ)) (2*δ)) isCompact_Icc
  intro r hr
  by_contra hh
  have h : 2*δ ≤ |r| := by
    by_contra! hh'
    exact hh ⟨(abs_lt.mp hh').1.le,(abs_lt.mp hh').2.le⟩
  exact hr (off hd h)

private def mass (δ d : ℝ) := ∫ r in (0:ℝ)..(2*δ), radiation δ d r^4
private theorem mass_cont (δ : ℝ) : Continuous (mass δ) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : ℝ × ℝ => (cutoff δ p.2 * (p.2/2+p.1*p.2^2))^4)
  exact (((hc δ).comp continuous_snd).mul ((continuous_snd.div_const 2).add
    (continuous_fst.mul (continuous_snd.pow 2)))).pow 4

private theorem mass_eq {δ : ℝ} (hd : 0 < δ) (d : ℝ) :
    (∫ y in Ioi (0:ℝ), radiation δ d y^4) = mass δ d := by
  unfold mass
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*δ)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ h => h.1)
  intro r hr
  have hpos : 0 < r := hr.1
  have ht : 2*δ ≤ r := le_of_not_ge (fun hh => hr.2 ⟨hpos,hh⟩)
  simp [radiation,off hd ((abs_of_pos hpos).symm ▸ ht)]

private theorem amp {δ d r : ℝ} (_hd : 0 < δ) (hs : δ ≤ 1/4) (hD : d ∈ Icc (-1:ℝ) 0)
    (hr : 0 ≤ r) (hr' : r ≤ 2*δ) : |radiation δ d r| ≤ r/2 := by
  have hR : r ≤ 1/2 := by linarith
  have hu : 0 ≤ cutoff δ r := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have h1 : cutoff δ r ≤ 1 := by unfold cutoff; linarith [Real.smoothTransition.nonneg (|r|/δ-1)]
  have hbase : 0 ≤ r/2+d*r^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hD.1 (sq_nonneg r),mul_nonneg hr (sub_nonneg.mpr hR)]
  have hv' : r/2+d*r^2 ≤ r/2 := by linarith [mul_nonpos_of_nonpos_of_nonneg hD.2 (sq_nonneg r)]
  unfold radiation
  rw [abs_of_nonneg (mul_nonneg hu hbase)]
  exact (mul_le_of_le_one_left hbase h1).trans hv'

private theorem mass_le {δ d : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/4) (hD : d ∈ Icc (-1:ℝ) 0) :
    mass δ d ≤ 2*δ^5 := by
  have he : (∫ _ in (0:ℝ)..(2*δ), δ^4) = 2*δ^5 := by simp; ring
  rw [← he]
  unfold mass
  apply intervalIntegral.integral_mono_on (by positivity) (((hv δ d).pow 4).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
  intro r hr
  have ha := amp hd hs hD hr.1 hr.2
  have h4 := pow_le_pow_left₀ (abs_nonneg (radiation δ d r)) (ha.trans (by linarith [hr.2] : r/2 ≤ δ)) 4
  change radiation δ d r^4 ≤ δ^4
  simpa only [pow_abs,abs_of_nonneg (by positivity : 0 ≤ radiation δ d r^4)] using h4

private theorem mass_zero_pos {δ : ℝ} (hd : 0 < δ) : 0 < mass δ 0 := by
  unfold mass
  apply intervalIntegral.integral_pos (f:=fun r : ℝ => radiation δ 0 r^4) (by positivity) (((hv δ 0).pow 4).continuousOn) (fun _ _ => by positivity)
  refine ⟨δ,⟨hd.le,by linarith⟩,?_⟩
  simp only [radiation,unit hd (abs_of_pos hd).le,one_mul,zero_mul,add_zero]
  positivity

/-- For every sufficiently small support radius the quadratic Taylor
coefficient can be chosen so that the constant core mismatch vanishes.
The positive-radius Riesz convolution then has an O(r²) remainder. -/
theorem exists_matched_terminal_radiation {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/4) :
    ∃ d : ℝ, -(δ^5/2) ≤ d ∧ d < 0 ∧ HasCompactSupport (radiation δ d) ∧
      (∀ r, |r| ≤ δ → radiation δ d r = r/2+d*r^2) ∧
      (6*d = -(Real.pi/8)*centralMoment (fun y => radiation δ d y^4)) ∧
      ∃ C : ℝ, ∀ r, 0 < r →
        |radialHartreePotential (fun y => radiation δ d y^4) r + 48*d/Real.pi| ≤ C*r^2 := by
  let G := fun d : ℝ => 4*d+mass δ d
  have hG : Continuous G := (continuous_const.mul continuous_id).add (mass_cont δ)
  have h0 : 0 < G 0 := by simpa [G] using mass_zero_pos hd
  have hmin : G (-1) ≤ 0 := by
    have hm := mass_le hd hs (show (-1:ℝ) ∈ Icc (-1:ℝ) 0 by constructor <;> norm_num)
    have hh := pow_le_pow_left₀ hd.le hs 5
    dsimp [G]
    nlinarith
  obtain ⟨d,hD,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 0) hG.continuousOn
    (show (0:ℝ) ∈ Icc (G (-1)) (G 0) from ⟨hmin,h0.le⟩)
  have hneg : d < 0 := lt_of_le_of_ne hD.2 (fun heq => (ne_of_gt h0) (heq ▸ he))
  have hmass : 4*d+mass δ d = 0 := he
  have hcpt := (compact_cutoff hd).mul_right (f' := fun r : ℝ => r/2+d*r^2)
  have hcpt' : HasCompactSupport (radiation δ d) := hcpt
  have hm := mass_le hd hs hD
  have moment : centralMoment (fun y => radiation δ d y^4) = -(48*d/Real.pi) := by
    unfold centralMoment c hartreeKappa
    rw [mass_eq hd]
    field_simp [Real.pi_ne_zero]
    nlinarith [mul_eq_zero_of_left hmass (12*Real.pi)]
  refine ⟨d,by linarith,hneg,hcpt',fun r hr => by simp [radiation,unit hd hr],?_,?_⟩
  · rw [moment]
    field_simp
    ring
  · let f := fun y : ℝ => radiation δ d y^4
    have hf : Continuous f := (hv δ d).pow 4
    have hfint : IntegrableOn f (Ioi 0) := (hf.integrable_of_hasCompactSupport (hcpt'.comp_left (g:=fun y : ℝ => y^4) (by norm_num))).integrableOn
    have hb (y : ℝ) (hy : 0 < y) : |f y| ≤ 1*y := by
      by_cases h : y ≤ 2*δ
      · have h1 : |radiation δ d y| ≤ 1 := (amp hd hs hD hy.le h).trans (by linarith)
        have b : |radiation δ d y|^3 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h1 3
        dsimp [f]
        rw [abs_pow,pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right b (abs_nonneg (radiation δ d y)),amp hd hs hD hy.le h]
      · simp [f,radiation,off hd ((abs_of_pos hy).symm ▸ (lt_of_not_ge h).le),hy.le]
    let W := fun y : ℝ => cutoff δ y^4 * (y^2*(1/2+d*y)^4)
    have eq (y : ℝ) : |f y|/y^2 = W y := by
      by_cases h : y = 0
      · simp [h,W,f,radiation]
      · dsimp [W,f,radiation]
        rw [abs_of_nonneg (by positivity)]
        field_simp
    have hW : Continuous W := ((hc δ).pow 4).mul ((continuous_id.pow 2).mul
      ((continuous_const.add (continuous_const.mul continuous_id)).pow 4))
    have hWI : IntegrableOn (fun y => |f y|/y^2) (Ioi 0) := by
      simp_rw [eq]
      exact (hW.integrable_of_hasCompactSupport (((compact_cutoff hd).comp_left (g:=fun y : ℝ => y^4) (by norm_num)).mul_right)).integrableOn
    refine ⟨c*(1*(∫ z in Ioi (0:ℝ), nearWeight z)+4*∫ y in Ioi (0:ℝ), |f y|/y^2),fun r hr => ?_⟩
    have est := physical_center_second_order f hf.measurable (by norm_num : (0:ℝ) ≤ 1) hr hfint hb hWI
    rw [show centralMoment f = -(48*d/Real.pi) from moment,sub_neg_eq_add] at est
    exact est

#print axioms exists_matched_terminal_radiation
end HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation
