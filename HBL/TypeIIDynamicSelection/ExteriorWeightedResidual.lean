import HBL.MonopoleComplexResidual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Polar energy, mass, and variance of the complete Hartree source outside
the moving core. In all three integrals the angular factor is 4π. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.ExteriorWeightedResidual

/-- The original unforced equation evaluated on the full physical field, with τ=T−t. -/
def residual (v : ℝ → ℝ → ℂ) (τ r : ℝ) : ℂ :=
  -Complex.I * deriv (fun σ => v σ r) τ +
    HBL.Modulation.Monopole.complexRadialLaplacian (v τ) r +
    HBL.Modulation.Monopole.complexRadialHartreeNonlinearity (v τ) r

private theorem inverse_square_integral (a B : ℝ) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => B/r^2) (Ioi a) ∧
    (∫ r : ℝ in Ioi a, B/r^2) = B/a := by
  have he : (fun r : ℝ => B/r^2) =ᵐ[volume.restrict (Ioi a)]
      (fun r : ℝ => B * r^(-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    rw [Real.rpow_neg (ha.trans hr).le, Real.rpow_two, div_eq_mul_inv]
  have hg := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).const_mul B
  constructor
  · exact hg.congr he.symm
  · rw [integral_congr_ae he,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
    norm_num [div_eq_mul_inv, Real.rpow_neg_one]

private theorem bound_integral {f g : ℝ → ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    (hf : ContinuousOn f J) (h0 : ∀ r ∈ J, 0 ≤ f r) (hg : IntegrableOn g J)
    (hb : ∀ r ∈ J, f r ≤ g r) :
    IntegrableOn f J ∧ (∫ r in J, f r) ≤ ∫ r in J, g r := by
  have hi : IntegrableOn f J := hg.mono' (hf.aestronglyMeasurable hJ) (by
    filter_upwards [ae_restrict_mem (μ:=volume) hJ] with r hr
    simpa only [Real.norm_eq_abs,abs_of_nonneg (h0 r hr)] using hb r hr)
  exact ⟨hi,setIntegral_mono_on hi hg hJ hb⟩

private theorem shell_and_tail {L R A B : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hLR : L ≤ R) (hf : ContinuousOn f (Ioi L))
    (h0 : ∀ r ∈ Ioi L, 0 ≤ f r) (hnear : ∀ r ∈ Ioc L R, f r ≤ A)
    (hfar : ∀ r ∈ Ioi R, f r ≤ B/r^2) :
    IntegrableOn f (Ioi L) ∧ (∫ r in Ioi L, f r) ≤ A*(R-L)+B/R := by
  have hsub : Ioc L R ⊆ Ioi L := fun _ h => h.1
  have hsub' := Ioi_subset_Ioi hLR
  have hconst : IntegrableOn (fun _ : ℝ => A) (Ioc L R) :=
    (continuous_const.integrableOn_Icc (a:=L) (b:=R)).mono_set Ioc_subset_Icc_self
  have h1 := bound_integral measurableSet_Ioc (hf.mono hsub)
    (fun r h => h0 r (hsub h)) hconst hnear
  have hp := inverse_square_integral R B (hL.trans_le hLR)
  have h2 := bound_integral measurableSet_Ioi (hf.mono hsub')
    (fun r h => h0 r (hsub' h)) hp.1 hfar
  have hu : Ioc L R ∪ Ioi R = Ioi L := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (hh|hh)
      · exact hh.1
      · exact hLR.trans_lt hh
    · intro hh
      rcases le_or_gt x R with hz|hz
      · exact Or.inl ⟨hh,hz⟩
      · exact Or.inr hz
  have hd : Disjoint (Ioc L R) (Ioi R) := disjoint_left.mpr fun _ h g => (not_lt_of_ge h.2) g
  rw [← hu,setIntegral_union hd measurableSet_Ioi h1.1 h2.1]
  constructor
  · exact h1.1.union h2.1
  · have he : (∫ _ : ℝ in Ioc L R, A) = A*(R-L) := by
      simp [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hLR),mul_comm]
    linarith [h1.2,h2.2,hp.2]

private theorem weighted_square {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    x^2 ≤ y^2 := pow_le_pow_left₀ hx h 2

/-- Pointwise shell and infinite-tail bounds imply the three polar squared norms
are finite. The formula tracks all dependence on the two physical radii. -/
theorem exterior_polar_bounds (v : ℝ → ℝ → ℂ) {τ L R A : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hL : 0 < L) (hLR : L ≤ R) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hreg : ContinuousOn (residual v τ) (Ioi L))
    (hreg' : ContinuousOn (deriv (residual v τ)) (Ioi L))
    (hnear : ∀ r ∈ Ioc L R, ‖residual v τ r‖ ≤ A*τ^2/r ∧
      ‖deriv (residual v τ) r‖ ≤ A*τ^2/r^2)
    (hfar : ∀ r ∈ Ioi R, ‖residual v τ r‖ ≤ A*τ^4/r^3 ∧
      ‖deriv (residual v τ) r‖ ≤ A*τ^4/r^4) :
    let E := residual v τ
    (IntegrableOn (fun r => r^2 * ‖E r‖^2) (Ioi L) ∧
      (∫ r in Ioi L, r^2 * ‖E r‖^2) ≤ (A*τ^2)^2*(R-L)+(A*τ^4)^2/R) ∧
    (IntegrableOn (fun r => r^4 * ‖E r‖^2) (Ioi L) ∧
      (∫ r in Ioi L, r^4 * ‖E r‖^2) ≤ (A*τ^2)^2*R^2*(R-L)+(A*τ^4)^2/R) ∧
    (IntegrableOn (fun r => r^2 * ‖deriv E r‖^2) (Ioi L) ∧
      (∫ r in Ioi L, r^2 * ‖deriv E r‖^2) ≤ (A*τ^2)^2/L) := by
  let E := residual v τ
  change ContinuousOn E (Ioi L) at hreg
  change ContinuousOn (deriv E) (Ioi L) at hreg'
  change ∀ r ∈ Ioc L R, ‖E r‖ ≤ _ ∧ ‖deriv E r‖ ≤ _ at hnear
  change ∀ r ∈ Ioi R, ‖E r‖ ≤ _ ∧ ‖deriv E r‖ ≤ _ at hfar
  let a := A*τ^2
  let b := A*τ^4
  have hba : b ≤ a := by
    dsimp [a,b]
    apply mul_le_mul_of_nonneg_left _ hA
    calc
      τ^4 = τ^2 * τ^2 := by ring
      _ ≤ τ^2 * 1 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hτ (sub_nonneg.mpr hτ1)]) (sq_nonneg _)
      _ = τ^2 := by ring
  have near_sq (r : ℝ) (hr : r ∈ Ioc L R) : r^2*‖E r‖^2 ≤ a^2 := by
    have h := (le_div_iff₀ (hL.trans hr.1)).mp (hnear r hr).1
    simpa [a,mul_pow,mul_comm] using weighted_square (mul_nonneg (norm_nonneg _) (hL.trans hr.1).le) h
  have far_sq (r : ℝ) (hr : r ∈ Ioi R) :
      r^4 * ‖E r‖^2 ≤ b^2/r^2 := by
    have hp := zero_lt_one.trans_le (hR.trans (le_of_lt hr))
    apply (le_div_iff₀ (sq_pos_of_pos hp)).2
    have h := (le_div_iff₀ (pow_pos hp 3)).mp (hfar r hr).1
    calc
      _ = (‖E r‖*r^3)^2 := by ring
      _ ≤ b^2 := weighted_square (by positivity) h
  have mass := shell_and_tail (f:=fun r => r^2*‖E r‖^2) hL hLR ((continuousOn_id.pow 2).mul (hreg.norm.pow 2))
    (fun r _ => by positivity) near_sq (fun r hr => by
      have hh : 1 ≤ r := hR.trans (le_of_lt hr)
      have hq : r^2 ≤ r^4 := by
        calc
          r^2 = r^2*1 := by ring
          _ ≤ r^2*r^2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r-1)]) (sq_nonneg r)
          _ = r^4 := by ring
      exact (mul_le_mul_of_nonneg_right hq (sq_nonneg _)).trans (far_sq r hr))
  have weighted := shell_and_tail (f:=fun r => r^4*‖E r‖^2) hL hLR ((continuousOn_id.pow 4).mul (hreg.norm.pow 2))
    (fun r _ => by positivity) (fun r hr => by
      have hp := hL.trans hr.1
      calc
        _ = (r^2*‖E r‖^2)*r^2 := by ring
        _ ≤ a^2*R^2 := mul_le_mul (near_sq r hr) (weighted_square hp.le hr.2)
          (sq_nonneg _) (sq_nonneg _)) far_sq
  have hgrad (r : ℝ) (hr : r ∈ Ioi L) : r^2*‖deriv E r‖^2 ≤ a^2/r^2 := by
    have hp := hL.trans hr
    have hb : ‖deriv E r‖*r^2 ≤ a := by
      rcases le_or_gt r R with hh|hh
      · exact (le_div_iff₀ (sq_pos_of_pos hp)).mp (hnear r ⟨hr,hh⟩).2
      · have h4 := (le_div_iff₀ (pow_pos hp 4)).mp (hfar r hh).2
        have hh1 : 1 ≤ r := hR.trans hh.le
        have h24 : r^2 ≤ r^4 := by
          nlinarith [mul_nonneg (sq_nonneg r) (by nlinarith [sq_nonneg (r-1)] : 0 ≤ r^2-1)]
        exact (mul_le_mul_of_nonneg_left h24 (norm_nonneg _)).trans (h4.trans hba)
    apply (le_div_iff₀ (sq_pos_of_pos hp)).2
    calc
      _ = (‖deriv E r‖*r^2)^2 := by ring
      _ ≤ a^2 := weighted_square (by positivity) hb
  have hi := inverse_square_integral L (a^2) hL
  have hg := bound_integral (f:=fun r => r^2*‖deriv E r‖^2) measurableSet_Ioi ((continuousOn_id.pow 2).mul (hreg'.norm.pow 2))
    (fun r _ => by positivity) hi.1 hgrad
  exact ⟨mass,weighted,hg.1,hg.2.trans_eq hi.2⟩


/-- At the actual matching length, L=c√τ (c=8/√3 for the manuscript),
the bounded shell and the infinite tail give the physical powers 4,4,7/2
in the squared mass, squared variance and squared homogeneous energy. -/
theorem moving_exterior_rates (v : ℝ → ℝ → ℂ) {τ c R A : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hc : 0 < c)
    (hLR : c*Real.sqrt τ ≤ R) (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hreg : ContinuousOn (residual v τ) (Ioi (c*Real.sqrt τ)))
    (hreg' : ContinuousOn (deriv (residual v τ)) (Ioi (c*Real.sqrt τ)))
    (hnear : ∀ r ∈ Ioc (c*Real.sqrt τ) R, ‖residual v τ r‖ ≤ A*τ^2/r ∧
      ‖deriv (residual v τ) r‖ ≤ A*τ^2/r^2)
    (hfar : ∀ r ∈ Ioi R, ‖residual v τ r‖ ≤ A*τ^4/r^3 ∧
      ‖deriv (residual v τ) r‖ ≤ A*τ^4/r^4) :
    let J := Ioi (c*Real.sqrt τ)
    let E := residual v τ
    (∫ r in J, r^2*‖E r‖^2) ≤ A^2*(R+1)*τ^4 ∧
    (∫ r in J, r^4*‖E r‖^2) ≤ A^2*(R^3+1)*τ^4 ∧
    (∫ r in J, r^2*‖deriv E r‖^2) ≤ A^2/c*τ^3*Real.sqrt τ := by
  have hs := Real.sqrt_pos.mpr hτ
  have hp := mul_pos hc hs
  have h := exterior_polar_bounds v hτ.le hτ1 hp hLR hR hA hreg hreg' hnear hfar
  have hrp := zero_lt_one.trans_le hR
  have htsq : τ^2 ≤ 1 := by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ1)]
  have ht4 : τ^4 ≤ τ^2 := by nlinarith [mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr htsq)]
  have hterm : (A*τ^4)^2/R ≤ (A*τ^2)^2 := by
    apply (div_le_iff₀ hrp).2
    exact (weighted_square (by positivity) (mul_le_mul_of_nonneg_left ht4 hA)).trans
      (by nlinarith [mul_nonneg (sq_nonneg (A*τ^2)) (sub_nonneg.mpr hR)])
  constructor
  · calc
      _ ≤ _ := h.1.2
      _ ≤ A^2*(R+1)*τ^4 := by nlinarith [mul_nonneg (sq_nonneg (A*τ^2)) hp.le]
  constructor
  · calc
      _ ≤ _ := h.2.1.2
      _ ≤ A^2*(R^3+1)*τ^4 := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (A*τ^2)) (sq_nonneg R)) hp.le]
  · calc
      _ ≤ _ := h.2.2.2
      _ = _ := by field_simp; nlinarith [Real.sq_sqrt hτ.le]

#print axioms moving_exterior_rates
#print axioms exterior_polar_bounds
end HBL.TypeIIDynamicSelection.ExteriorWeightedResidual
