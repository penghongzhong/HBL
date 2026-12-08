import HBL.CompactPerturbationCharge
import HBL.WeightedFredholmGeneralInverse

/-! The uncut physical constant is a valid charge adjustment after the
free radial Poisson solve at second order. Its pairing with the scaling
resonance is 2π with the three-dimensional radial volume factor. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticSecondCharge
open HBL.L2Kernel HBL.Modulation.AffineTail HBL.Modulation.Monopole

private theorem constant_mem :
    MemLp (fun r : ℝ => weightedGreenDecay r*r) 2 halfLineMeasure := by
  apply (memLp_congr_ae _).1 weightedGreenOutputMajorant_memLp_two
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  change |r| *weightedGreenDecay r = weightedGreenDecay r*r
  rw [abs_of_pos hr,mul_comm]

private theorem resonance_mem :
    MemLp (fun r => weightedGreenDecay r*resonancePlus r) 2 halfLineMeasure := by
  apply (memLp_congr_ae _).1 weightedScaleResonance_memLp_two
  filter_upwards with r
  exact weightedScaleResonance_closed r

def affineVector : RealL2 halfLineMeasure :=
  constant_mem.toLp (fun r : ℝ => weightedGreenDecay r*r)

theorem affineVector_ae : (affineVector : ℝ → ℝ) =ᵐ[halfLineMeasure]
    fun r : ℝ => weightedGreenDecay r*r := constant_mem.coeFn_toLp

private theorem local_int :
    Integrable (fun r : ℝ => weightedGreenDecay r^2*r*resonancePlus r) halfLineMeasure := by
  apply (constant_mem.integrable_mul resonance_mem).congr
  filter_upwards with r
  simp only [Pi.mul_apply]; ring

private theorem resonance_moment :
    (∫ r in Ioi (0:ℝ), r*weightedScaleGreenSource r) = -(1/2:ℝ) := by
  have hi : IntegrableOn (fun r : ℝ => r*weightedScaleGreenSource r) (Ioi 0) := by
    apply (local_int.const_mul 15).congr
    filter_upwards with r
    unfold weightedScaleGreenSource weightedGreenDecay
    ring
  have hl := resonancePlus_tendsto_neg_half.sub radius_resonancePlus_deriv_tendsto_zero
  have he : Tendsto (fun r : ℝ => ∫ u in (0:ℝ)..r, u*weightedScaleGreenSource u)
      atTop (𝓝 (-(1/2:ℝ))) := by
    simpa only [weightedScaleGreenSource_left,sub_zero] using hl
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi (0:ℝ) hi tendsto_id) he

/-- Exact nonzero charge of the uncut radial constant: conjugation by r
turns it into the identity function in the Dirichlet half-line equation. -/
theorem physical_constant_charge :
    IntegrableOn (fun r => resonancePlus r*hPlusApply id r) (Ioi 0) ∧
      4*Real.pi*(∫ r in Ioi (0:ℝ), resonancePlus r*hPlusApply id r) = 2*Real.pi := by
  let a := fun r : ℝ => weightedGreenDecay r^2*r*resonancePlus r
  have inl := hartree_pairing_integrable_of_weighted_memLp resonancePlus id resonance_mem constant_mem
  have hs := hartree_pairing_eq_of_weighted_memLp resonancePlus id resonance_mem constant_mem
  have hv : (fun r : ℝ => resonancePlus r*hPlusApply id r) =
      fun r => (-9)*a r-resonancePlus r*nonlocalApply id r := by
    funext r
    simp only [hPlusApply,deriv_id',deriv_const,neg_zero,zero_sub,id_eq,potential,weightedGreenDecay,a]
    rw [div_eq_mul_inv,← inv_pow]
    ring
  have hnl : (∫ r in Ioi (0:ℝ), resonancePlus r*nonlocalApply id r) =
      6*(∫ r in Ioi (0:ℝ), a r) := by
    rw [hs,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    rw [nonlocalApply_resonancePlus_eq_six_weight r hr]
    dsimp [a,weightedGreenDecay]
    ring
  have ha : (15:ℝ)*(∫ r in Ioi (0:ℝ), a r) = -(1/2:ℝ) := by
    rw [← resonance_moment,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    dsimp [a,weightedGreenDecay,weightedScaleGreenSource]
    ring
  rw [hv]
  refine ⟨(local_int.const_mul (-9)).sub inl,?_⟩
  rw [integral_sub (local_int.const_mul (-9)) inl,integral_const_mul,hnl]
  linarith only [congrArg (fun x : ℝ => 4*Real.pi*x) ha]

private theorem affine_pairing :
    inner ℝ weightedScaleResonanceL2 (weightedPotentialOperator affineVector) = -(1/2:ℝ) := by
  have sym : inner ℝ weightedScaleResonanceL2 (weightedPotentialOperator affineVector) =
      inner ℝ (weightedPotentialOperator weightedScaleResonanceL2) affineVector :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      weightedPotentialOperator_selfAdjoint weightedScaleResonanceL2 affineVector).symm
  rw [sym,
    weightedPotentialOperator_scale_eigen,real_inner_smul_left,L2.inner_def,← integral_const_mul,
    ← resonance_moment]
  apply integral_congr_ae
  filter_upwards [weightedScaleResonanceL2_ae,constant_mem.coeFn_toLp] with r hr hc
  change 15*inner ℝ (weightedScaleResonanceL2 r)
    ((constant_mem.toLp (fun y : ℝ => weightedGreenDecay y*y)) r) = _
  rw [hr,hc,Real.inner_apply,weightedScaleResonance_closed]
  unfold weightedGreenDecay weightedScaleGreenSource
  ring

/-- For every weighted free Poisson profile, compute the unique physical
constant that removes its obstruction and realize the remaining correction
in the fixed, normalized Birman-Schwinger inverse. -/
theorem corrected_seed_fredholm (seed : RealL2 halfLineMeasure) :
    let k := 2*inner ℝ weightedScaleResonanceL2 (weightedPotentialOperator seed)
    (∀ d : ℝ, inner ℝ weightedScaleResonanceL2
      (weightedPotentialOperator (seed+d • affineVector)) = 0 ↔ d=k) ∧
    ∃! x : (1-weightedBirmanSchwingerOperator).kerᗮ,
      (1-weightedBirmanSchwingerOperator) (x : RealL2 halfLineMeasure) =
        weightedFreeGreenOperator (weightedPotentialOperator (seed+k • affineVector)) := by
  dsimp only
  have he (d : ℝ) : inner ℝ weightedScaleResonanceL2 (weightedPotentialOperator (seed+d • affineVector)) =
      inner ℝ weightedScaleResonanceL2 (weightedPotentialOperator seed)-d/2 := by
    rw [map_add,map_smul,inner_add_right,real_inner_smul_right,affine_pairing]
    ring
  refine ⟨fun d => by rw [he]; constructor <;> intro h <;> linarith,?_⟩
  apply weightedFredholmGeneralInverse_certified
  rw [he]
  ring

#print axioms physical_constant_charge
#print axioms corrected_seed_fredholm
end HBL.TypeIIDynamicSelection.QuadraticSecondCharge
