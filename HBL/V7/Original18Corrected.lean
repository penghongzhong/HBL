import HBL.V7.DotItem19.Item19PhysicalPotential
import HBL.V7.DotItem19.Item19PhasePhysicalLift
import HBL.V7.DotItem19.Item19ExactWeightedGreen
import HBL.V7.DirichletWeakAllTests

/-!
Corrected original v7 environment 18.

The full lower-order potential is bounded between the manuscript weighted
spaces. Its multiplication part is not claimed to be compact. The actual
nonlocal term is compact, and the actual Green-potential composite is compact
for 1 < sigma < 2, which includes the Fredholm range 3/2 < sigma < 2.
All operators below are identified with the physical half-line expressions
on arbitrary weighted-L2 input representatives.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped RealInnerProductSpace

namespace HBL.V7.Original18Corrected

open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Item19 HBL.V7.DirichletWeakSecondDerivative

abbrev E := RealL2 halfLineMeasure

/-- The exact weighted Lebesgue norm from the manuscript. -/
def weightedNorm (sigma : ℝ) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm (fun r => affineJapaneseWeight sigma r * f r) 2 halfLineMeasure).toReal

theorem weightedNorm_eq_coordinate (sigma : ℝ) (f : ℝ → ℝ)
    (hf : InWeightedL2 sigma f) :
    weightedNorm sigma f = ‖weightedSourceDataL2 sigma f hf‖ :=
  (Lp.norm_toLp _ hf).symm

/-- The weight-change multiplier is at most one for every sigma <= 2. -/
def weightChange (sigma r : ℝ) : ℝ :=
  affineJapaneseWeight sigma r * (1 + r ^ 2)⁻¹

theorem weightChange_continuous (sigma : ℝ) : Continuous (weightChange sigma) := by
  have hc : Continuous (fun r : ℝ => 1 + r ^ 2) := by fun_prop
  exact (affineJapaneseWeight_continuous sigma).mul (hc.inv₀ (by intro r; positivity))

theorem weightChange_nonneg (sigma r : ℝ) : 0 ≤ weightChange sigma r := by
  unfold weightChange affineJapaneseWeight
  positivity

theorem weightChange_le_one (sigma : ℝ) (hsigma : sigma ≤ 2) (r : ℝ) :
    weightChange sigma r ≤ 1 := by
  unfold weightChange
  rw [← div_eq_mul_inv, div_le_one (by positivity : 0 < 1 + r ^ 2)]
  exact affineJapaneseWeight_le_one_add_sq sigma r hsigma

private theorem weightChange_memLp (sigma : ℝ) (hsigma : sigma ≤ 2) (x : E) :
    MemLp (fun r => weightChange sigma r * x r) 2 halfLineMeasure := by
  refine (Lp.memLp x).mono
    ((weightChange_continuous sigma).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable x)) ?_
  filter_upwards with r
  rw [norm_mul, Real.norm_of_nonneg (weightChange_nonneg sigma r)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weightChange_le_one sigma hsigma r)

private def weightChangeLinear (sigma : ℝ) (hsigma : sigma ≤ 2) : E →ₗ[ℝ] E where
  toFun x := (weightChange_memLp sigma hsigma x).toLp (fun r => weightChange sigma r * x r)
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(weightChange_memLp sigma hsigma (x+y)).coeFn_toLp,
      (weightChange_memLp sigma hsigma x).coeFn_toLp,
      (weightChange_memLp sigma hsigma y).coeFn_toLp,
      Lp.coeFn_add x y,
      Lp.coeFn_add
        ((weightChange_memLp sigma hsigma x).toLp (fun r => weightChange sigma r * x r))
        ((weightChange_memLp sigma hsigma y).toLp (fun r => weightChange sigma r * y r))]
      with r hxy hx hy ha hb
    rw [hxy, hb, Pi.add_apply, ha, Pi.add_apply, hx, hy, mul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(weightChange_memLp sigma hsigma (c • x)).coeFn_toLp,
      (weightChange_memLp sigma hsigma x).coeFn_toLp,
      Lp.coeFn_smul c x,
      Lp.coeFn_smul c
        ((weightChange_memLp sigma hsigma x).toLp (fun r => weightChange sigma r * x r))]
      with r hcx hx ha hb
    rw [RingHom.id_apply, hcx, hb, Pi.smul_apply, ha, Pi.smul_apply, hx]
    simp only [smul_eq_mul]
    ring

private theorem weightChangeLinear_norm_le (sigma : ℝ) (hsigma : sigma ≤ 2) (x : E) :
    ‖weightChangeLinear sigma hsigma x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(weightChange_memLp sigma hsigma x).coeFn_toLp] with r hr
  change ‖((weightChange_memLp sigma hsigma x).toLp
    (fun r => weightChange sigma r * x r)) r‖ ≤ ‖x r‖
  rw [hr, norm_mul, Real.norm_of_nonneg (weightChange_nonneg sigma r)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weightChange_le_one sigma hsigma r)

/-- Multiplication by <r>^(sigma-2), on ordinary half-line L2. -/
def weightChangeOperator (sigma : ℝ) (hsigma : sigma ≤ 2) : E →L[ℝ] E :=
  (weightChangeLinear sigma hsigma).mkContinuous 1 (by
    intro x
    simpa only [one_mul] using weightChangeLinear_norm_le sigma hsigma x)

theorem weightChangeOperator_ae (sigma : ℝ) (hsigma : sigma ≤ 2) (x : E) :
    (weightChangeOperator sigma hsigma x : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun r => weightChange sigma r * x r :=
  (weightChange_memLp sigma hsigma x).coeFn_toLp

theorem weightChangeOperator_norm_le (sigma : ℝ) (hsigma : sigma ≤ 2) (x : E) :
    ‖weightChangeOperator sigma hsigma x‖ ≤ ‖x‖ :=
  weightChangeLinear_norm_le sigma hsigma x

/-- The true lower-order potential in each manuscript channel. -/
def physicalPotential (ch : HartreeChannel) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  match ch with
  | .minus => potential r * f r
  | .plus => 3 * potential r * f r + nonlocalApply f r

theorem channelApply_eq_free_sub_potential (ch : HartreeChannel) (f : ℝ → ℝ) (r : ℝ) :
    channelApply ch f r = -deriv (deriv f) r - physicalPotential ch f r := by
  cases ch
  · rfl
  · change hPlusApply f r = _
    rw [hPlusApply_eq_local_sub_nonlocal]
    unfold hPlusLocalApply physicalPotential
    ring

theorem channelPoissonSource_eq (ch : HartreeChannel) (f F : ℝ → ℝ) (r : ℝ) :
    channelPoissonSource ch f F r = F r + physicalPotential ch f r := by
  cases ch
  · rfl
  · simp only [channelPoissonSource, physicalPotential, add_assoc]

/-- The already constructed endpoint-conjugated physical potentials. -/
def endpointPotential (ch : HartreeChannel) : E →L[ℝ] E :=
  match ch with
  | .minus => (3 : ℝ) • ContinuousLinearMap.id ℝ E
  | .plus => weightedPotentialOperator

/-- The exact weighted realization of the physical potential. -/
def weightedPotential (ch : HartreeChannel) (sigma : ℝ) (hsigma : sigma ≤ 2) : E →L[ℝ] E :=
  weightChangeOperator sigma hsigma ∘L endpointPotential ch ∘L weightChangeOperator sigma hsigma

/-- The exact weighted realization of the nonlocal Hartree term. -/
def weightedNonlocal (sigma : ℝ) (hsigma : sigma ≤ 2) : E →L[ℝ] E :=
  weightChangeOperator sigma hsigma ∘L weightedHartreeOperator ∘L weightChangeOperator sigma hsigma

theorem weightedNonlocal_compact (sigma : ℝ) (hsigma : sigma ≤ 2) :
    IsCompactOperator (weightedNonlocal sigma hsigma) := by
  exact (weightedHartreeOperator_compact.comp_clm (weightChangeOperator sigma hsigma)).clm_comp
    (weightChangeOperator sigma hsigma)

private theorem input_coordinate_to_endpoint (sigma : ℝ) (hsigma : sigma ≤ 2)
    (f : ℝ → ℝ) (hf : InWeightedL2 (-sigma) f) :
    (weightChangeOperator sigma hsigma (weightedSourceDataL2 (-sigma) f hf) : ℝ → ℝ)
      =ᵐ[halfLineMeasure] fun r => (1+r^2)⁻¹ * f r := by
  filter_upwards [weightChangeOperator_ae sigma hsigma (weightedSourceDataL2 (-sigma) f hf),
    weightedSourceDataL2_ae (-sigma) f hf] with r hm hf'
  rw [hm, hf', weightChange]
  have hw : affineJapaneseWeight (-sigma) r * affineJapaneseWeight sigma r = 1 :=
    affineJapaneseDecay_mul_weight sigma r
  calc
    affineJapaneseWeight sigma r * (1+r^2)⁻¹ * (affineJapaneseWeight (-sigma) r * f r) =
        (affineJapaneseWeight (-sigma) r * affineJapaneseWeight sigma r) * ((1+r^2)⁻¹ * f r) := by ring
    _ = _ := by rw [hw, one_mul]

private theorem endpointPotential_ae (ch : HartreeChannel) (x : E) (f : ℝ → ℝ)
    (hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] fun r => (1+r^2)⁻¹ * f r) :
    undress (endpointPotential ch x) =ᵐ[halfLineMeasure] physicalPotential ch f := by
  cases ch
  · exact actual_minus_undress x f hx
  · refine (actual_plus_undress x f hx).trans (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [physicalHartree_eq_nonlocalApply]
    unfold physicalPotential potential
    ring

theorem weightedPotential_ae (ch : HartreeChannel) (sigma : ℝ) (hsigma : sigma ≤ 2)
    (f : ℝ → ℝ) (hf : InWeightedL2 (-sigma) f) :
    (weightedPotential ch sigma hsigma (weightedSourceDataL2 (-sigma) f hf) : ℝ → ℝ)
      =ᵐ[halfLineMeasure] fun r => affineJapaneseWeight sigma r * physicalPotential ch f r := by
  let x := weightChangeOperator sigma hsigma (weightedSourceDataL2 (-sigma) f hf)
  have hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] fun r => (1+r^2)⁻¹ * f r :=
    input_coordinate_to_endpoint sigma hsigma f hf
  filter_upwards [weightChangeOperator_ae sigma hsigma (endpointPotential ch x),
    endpointPotential_ae ch x f hx] with r hm hq
  change (weightChangeOperator sigma hsigma (endpointPotential ch x)) r = _
  rw [hm, weightChange, mul_assoc]
  exact congrArg (affineJapaneseWeight sigma r * ·) hq

theorem weightedNonlocal_ae (sigma : ℝ) (hsigma : sigma ≤ 2)
    (f : ℝ → ℝ) (hf : InWeightedL2 (-sigma) f) :
    (weightedNonlocal sigma hsigma (weightedSourceDataL2 (-sigma) f hf) : ℝ → ℝ)
      =ᵐ[halfLineMeasure] fun r => affineJapaneseWeight sigma r * nonlocalApply f r := by
  let x := weightChangeOperator sigma hsigma (weightedSourceDataL2 (-sigma) f hf)
  have hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] fun r => (1+r^2)⁻¹ * f r :=
    input_coordinate_to_endpoint sigma hsigma f hf
  filter_upwards [weightChangeOperator_ae sigma hsigma (weightedHartreeOperator x),
    actual_hartree_undress x f hx] with r hm ht
  change (weightChangeOperator sigma hsigma (weightedHartreeOperator x)) r = _
  rw [hm, weightChange, mul_assoc]
  rw [physicalHartree_eq_nonlocalApply] at ht
  exact congrArg (affineJapaneseWeight sigma r * ·) ht

/-- Every vector in the coordinate Hilbert space is represented by a physical
profile at the prescribed weight. This gives the full, not a restricted,
weighted domain and codomain for all the compactness statements below. -/
theorem coordinates_onto (sigma : ℝ) (x : E) :
    ∃ (f : ℝ → ℝ) (hf : InWeightedL2 sigma f), weightedSourceDataL2 sigma f hf = x := by
  let f : ℝ → ℝ := fun r => affineJapaneseDecay sigma r * x r
  have he : (fun r => affineJapaneseWeight sigma r * f r) = (x : ℝ → ℝ) := by
    funext r
    unfold f
    rw [← mul_assoc, mul_comm (affineJapaneseWeight sigma r),
      affineJapaneseDecay_mul_weight, one_mul]
  have hf : InWeightedL2 sigma f := by
    unfold InWeightedL2
    rw [he]
    exact Lp.memLp x
  refine ⟨f, hf, ?_⟩
  apply Lp.ext
  exact (weightedSourceDataL2_ae sigma f hf).trans (EventuallyEq.of_eq he)

private theorem coordinate_realization (sigma : ℝ) (g : ℝ → ℝ) (y : E)
    (hy : (y : ℝ → ℝ) =ᵐ[halfLineMeasure] fun r => affineJapaneseWeight sigma r * g r) :
    ∃ hg : InWeightedL2 sigma g, weightedSourceDataL2 sigma g hg = y := by
  have hg : InWeightedL2 sigma g := (Lp.memLp y).ae_eq hy
  refine ⟨hg, ?_⟩
  apply Lp.ext
  exact (weightedSourceDataL2_ae sigma g hg).trans hy.symm

theorem weightedPotential_bound (ch : HartreeChannel) (sigma : ℝ) (hsigma : sigma ≤ 2)
    (f : ℝ → ℝ) (hf : InWeightedL2 (-sigma) f) :
    ∃ hq : InWeightedL2 sigma (physicalPotential ch f),
      weightedSourceDataL2 sigma (physicalPotential ch f) hq =
        weightedPotential ch sigma hsigma (weightedSourceDataL2 (-sigma) f hf) ∧
      weightedNorm sigma (physicalPotential ch f) ≤
        ‖endpointPotential ch‖ * weightedNorm (-sigma) f := by
  obtain ⟨hq, he⟩ := coordinate_realization sigma (physicalPotential ch f) _
    (weightedPotential_ae ch sigma hsigma f hf)
  refine ⟨hq, he, ?_⟩
  rw [weightedNorm_eq_coordinate sigma _ hq, weightedNorm_eq_coordinate (-sigma) f hf, he]
  let x := weightedSourceDataL2 (-sigma) f hf
  let M := weightChangeOperator sigma hsigma
  change ‖M (endpointPotential ch (M x))‖ ≤ ‖endpointPotential ch‖ * ‖x‖
  exact (weightChangeOperator_norm_le sigma hsigma _).trans
    (((endpointPotential ch).le_opNorm (M x)).trans
      (mul_le_mul_of_nonneg_left (weightChangeOperator_norm_le sigma hsigma x) (norm_nonneg _)))

/-- The exact Green kernel acts on arbitrary physical weighted data, not just
on a formal or abstract L2 right-hand side. -/
theorem exactGreen_physical (sigma : ℝ) (hsigma : 1 < sigma)
    (g : ℝ → ℝ) (hg : InWeightedL2 sigma g) :
    ∃ hG : InWeightedL2 (-sigma) (physicalGreen g),
      weightedSourceDataL2 (-sigma) (physicalGreen g) hG =
        exactWeightedGreenOperator sigma hsigma (weightedSourceDataL2 sigma g hg) := by
  refine coordinate_realization (-sigma) (physicalGreen g) _ ?_
  unfold exactWeightedGreenOperator exactWeightedGreenKernelL2
  refine (operator_toLp_ae_eq_integral _ _ (weightedSourceDataL2 sigma g hg)).trans ?_
  filter_upwards with r
  rw [physicalGreen, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [weightedSourceDataL2_ae sigma g hg] with t ht
  rw [ht]
  change min r t * affineJapaneseDecay sigma r * affineJapaneseDecay sigma t *
    (affineJapaneseWeight sigma t * g t) = affineJapaneseDecay sigma r * (min r t * g t)
  calc
    _ = (affineJapaneseDecay sigma t * affineJapaneseWeight sigma t) *
          (affineJapaneseDecay sigma r * (min r t * g t)) := by ring
    _ = _ := by rw [affineJapaneseDecay_mul_weight, one_mul]

/-- In the Hilbert coordinates of L²,-sigma this is the actual Fredholm
compact term G₀ Q. No compactness of multiplication is used. -/
def greenPotential (ch : HartreeChannel) (sigma : ℝ) (hlo : 1 < sigma) (hhi : sigma ≤ 2) :
    E →L[ℝ] E :=
  exactWeightedGreenOperator sigma hlo ∘L weightedPotential ch sigma hhi

theorem greenPotential_compact (ch : HartreeChannel) (sigma : ℝ)
    (hlo : 1 < sigma) (hhi : sigma ≤ 2) :
    IsCompactOperator (greenPotential ch sigma hlo hhi) :=
  (exactWeightedGreenOperator_compact sigma hlo).comp_clm (weightedPotential ch sigma hhi)

theorem greenPotential_physical (ch : HartreeChannel) (sigma : ℝ)
    (hlo : 1 < sigma) (hhi : sigma ≤ 2) (f : ℝ → ℝ) (hf : InWeightedL2 (-sigma) f) :
    ∃ hGQ : InWeightedL2 (-sigma) (physicalGreen (physicalPotential ch f)),
      weightedSourceDataL2 (-sigma) (physicalGreen (physicalPotential ch f)) hGQ =
        greenPotential ch sigma hlo hhi (weightedSourceDataL2 (-sigma) f hf) := by
  obtain ⟨hq, he, _⟩ := weightedPotential_bound ch sigma hhi f hf
  obtain ⟨hGQ, hGQeq⟩ := exactGreen_physical sigma hlo (physicalPotential ch f) hq
  refine ⟨hGQ, ?_⟩
  rw [hGQeq, he]
  rfl

/-- Corrected environment 18. Both physical channels, their quantitative
weighted action, the compact integral term, and the actual Green composite
are certified in a single statement. The positive lower bound on sigma is
the original manuscript range; the endpoint two is also covered. -/
theorem original18_corrected (sigma : ℝ) (_hpos : 0 < sigma) (hhi : sigma ≤ 2) :
    (∀ x : E, ∃ (f : ℝ → ℝ) (hf : InWeightedL2 (-sigma) f),
      weightedSourceDataL2 (-sigma) f hf = x) ∧
    (∀ y : E, ∃ (g : ℝ → ℝ) (hg : InWeightedL2 sigma g),
      weightedSourceDataL2 sigma g hg = y) ∧
    IsCompactOperator (weightedNonlocal sigma hhi) ∧
    (∀ (f : ℝ → ℝ) (hf : InWeightedL2 (-sigma) f),
      ∃ ht : InWeightedL2 sigma (nonlocalApply f),
        weightedSourceDataL2 sigma (nonlocalApply f) ht =
          weightedNonlocal sigma hhi (weightedSourceDataL2 (-sigma) f hf)) ∧
    (∀ ch : HartreeChannel,
      (∀ (f F : ℝ → ℝ) (r : ℝ),
        channelApply ch f r = -deriv (deriv f) r - physicalPotential ch f r ∧
        channelPoissonSource ch f F r = F r + physicalPotential ch f r) ∧
      (∀ (f : ℝ → ℝ) (hf : InWeightedL2 (-sigma) f),
        ∃ hq : InWeightedL2 sigma (physicalPotential ch f),
          weightedSourceDataL2 sigma (physicalPotential ch f) hq =
            weightedPotential ch sigma hhi (weightedSourceDataL2 (-sigma) f hf) ∧
          weightedNorm sigma (physicalPotential ch f) ≤
            ‖endpointPotential ch‖ * weightedNorm (-sigma) f)) ∧
    (∀ hlo : 1 < sigma,
      IsHilbertSchmidtKernelOperator (exactWeightedGreenOperator sigma hlo)
        (exactWeightedGreenKernelL2 sigma hlo) ∧
      IsCompactOperator (exactWeightedGreenOperator sigma hlo) ∧
      (∀ (g : ℝ → ℝ) (hg : InWeightedL2 sigma g),
        ∃ hG : InWeightedL2 (-sigma) (physicalGreen g),
          weightedSourceDataL2 (-sigma) (physicalGreen g) hG =
            exactWeightedGreenOperator sigma hlo (weightedSourceDataL2 sigma g hg)) ∧
      (∀ ch : HartreeChannel,
        IsCompactOperator (greenPotential ch sigma hlo hhi) ∧
        ∀ (f : ℝ → ℝ) (hf : InWeightedL2 (-sigma) f),
          ∃ hGQ : InWeightedL2 (-sigma) (physicalGreen (physicalPotential ch f)),
            weightedSourceDataL2 (-sigma) (physicalGreen (physicalPotential ch f)) hGQ =
              greenPotential ch sigma hlo hhi (weightedSourceDataL2 (-sigma) f hf))) := by
  refine ⟨coordinates_onto (-sigma), coordinates_onto sigma,
    weightedNonlocal_compact sigma hhi, ?_, ?_, ?_⟩
  · intro f hf
    exact coordinate_realization sigma (nonlocalApply f) _ (weightedNonlocal_ae sigma hhi f hf)
  · intro ch
    exact ⟨fun f F r => ⟨channelApply_eq_free_sub_potential ch f r,
      channelPoissonSource_eq ch f F r⟩, weightedPotential_bound ch sigma hhi⟩
  · intro hlo
    exact ⟨exactWeightedGreenOperator_kernel_certificate sigma hlo,
      exactWeightedGreenOperator_compact sigma hlo, exactGreen_physical sigma hlo,
      fun ch => ⟨greenPotential_compact ch sigma hlo hhi,
        greenPotential_physical ch sigma hlo hhi⟩⟩

#print axioms weightedNonlocal_compact
#print axioms weightedPotential_bound
#print axioms exactGreen_physical
#print axioms greenPotential_physical
#print axioms greenPotential_compact
#print axioms original18_corrected

end HBL.V7.Original18Corrected
