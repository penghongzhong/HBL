import HBL.TypeIIDynamicSelection.QuadraticCoordinateSource
import HBL.TypeIIDynamicSelection.QuadraticCompactFourier
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

noncomputable section
open Set Filter MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticEvenRay
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticCoordinateSource HBL.TypeIIDynamicSelection.QuadraticLinearEnergy
open HBL.TypeIIDynamicSelection.QuadraticCompactFourier

def reflect : Line →L[ℂ] Line :=
  (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg (volume:Measure ℝ))).toContinuousLinearMap

/-- Even extension of a vector that already vanishes on the nonpositive ray. -/
def even : Line →L[ℂ] Line := ContinuousLinearMap.id ℂ Line + reflect

def physicalSource (q : Line) : Line := Complex.I • even (source q)

theorem reflect_apply_ae (q : Line) : ⇑(reflect q) =ᵐ[volume] (fun x => q (-x)) :=
  Lp.coeFn_compMeasurePreserving q (Measure.measurePreserving_neg volume)

theorem even_apply_ae (q : Line) : ⇑(even q) =ᵐ[volume] (fun x => q x + q (-x)) := by
  filter_upwards [Lp.coeFn_add q (reflect q),reflect_apply_ae q] with x ha hr
  change (q+reflect q) x = _
  rw [ha,Pi.add_apply,hr]

theorem reflect_norm (q : Line) : ‖reflect q‖ = ‖q‖ := Lp.norm_compMeasurePreserving q _

private theorem even_bound (q : Line) : ‖even q‖ ≤ 2*‖q‖ := by
  exact (norm_add_le q (reflect q)).trans_eq (by rw [reflect_norm,two_mul])

theorem even_weak {Q : ℝ → Line} {s : Set ℝ}
    (weak : ∀ w : Line, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) s) :
    ∀ w : Line, ContinuousOn (fun t => ⟪w,even (Q t)⟫_ℝ) s := by
  intro w
  have h := weak (ContinuousLinearMap.adjoint even w)
  simp_rw [ContinuousLinearMap.adjoint_inner_left] at h
  have realPart (z : Line) : ⟪w,z⟫_ℝ = (⟪w,z⟫_ℂ).re := by
    rw [L2.inner_def,L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜:=ℂ) w z))
  simp_rw [realPart]
  exact Complex.continuous_re.comp_continuousOn h

private theorem norm_le_even {q : Line} (pos : ∀ᵐ x : ℝ, x ≤ 0 → q x = 0) :
    ‖q‖ ≤ ‖even q‖ := by
  have flip : ∀ᵐ x : ℝ, -x ≤ 0 → q (-x) = 0 :=
    (Measure.measurePreserving_neg (volume:Measure ℝ)).quasiMeasurePreserving.tendsto_ae pos
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [pos,flip,even_apply_ae q] with x hx hg he
  by_cases h : x ≤ 0
  · simp [hx h]
  · rw [he,hg (by linarith),add_zero]

theorem strong_of_even_strong {Q : ℝ → Line} {s : Set ℝ}
    (pos : ∀ t ∈ s, ∀ᵐ x : ℝ, x ≤ 0 → Q t x = 0)
    (h : ContinuousOn (fun t => even (Q t)) s) : ContinuousOn Q s := by
  intro x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_iff_norm_sub_tendsto_zero.mp (h x hx).tendsto)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [← map_sub]
  apply norm_le_even
  filter_upwards [pos y hy,pos x hx,Lp.coeFn_sub (Q y) (Q x)] with r h1 h2 h3 hr
  simp only [h3,Pi.sub_apply,h1 hr,h2 hr,sub_self]

/-- Folding a Schwartz test on a positive-supported vector produces its
ordinary radial integral with the reflected test added. -/
theorem even_pair (ψ : 𝓢(ℝ,ℂ)) {q : Line} (pos : ∀ᵐ x : ℝ, x ≤ 0 → q x = 0) :
    ⟪ψ.toLp 2,even q⟫_ℂ =
      ∫ r in Ioi (0:ℝ), (star (ψ r) + star (ψ (-r))) * q r := by
  let v := ψ.toLp 2
  have z : ⟪v,reflect q⟫_ℂ = ⟪reflect v,q⟫_ℂ := by
    rw [L2.inner_def,L2.inner_def,← integral_neg_eq_self (fun r : ℝ => ⟪(reflect v) r,q r⟫_ℂ)]
    have flip : ∀ᵐ r : ℝ, (reflect v) (-r) = v (-(-r)) :=
      (Measure.measurePreserving_neg (volume:Measure ℝ)).quasiMeasurePreserving.tendsto_ae (reflect_apply_ae v)
    apply integral_congr_ae
    filter_upwards [reflect_apply_ae q,flip] with r h1 h2
    rw [h1,h2,neg_neg]
  change ⟪v,q+reflect q⟫_ℂ = _
  rw [inner_add_right,z,L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner (𝕜:=ℂ) v q)
    (L2.integrable_inner (𝕜:=ℂ) (reflect v) q)]
  have h0 : ∀ᵐ r : ℝ, r ∉ Ioi (0:ℝ) → ⟪v r,q r⟫_ℂ + ⟪(reflect v) r,q r⟫_ℂ = 0 := by
    filter_upwards [pos] with r hr hn
    simp [hr (le_of_not_gt hn)]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero h0]
  apply integral_congr_ae
  have hf : ∀ᵐ r : ℝ, v (-r) = ψ (-r) :=
    (Measure.measurePreserving_neg (volume:Measure ℝ)).quasiMeasurePreserving.tendsto_ae (ψ.coeFn_toLp 2 volume)
  filter_upwards [ae_restrict_of_ae (reflect_apply_ae v),ae_restrict_of_ae hf,ae_restrict_of_ae (ψ.coeFn_toLp 2 volume)] with r ha hb hc
  change v r = _ at hc
  simp only [ha,hb,hc,RCLike.inner_apply,add_mul,Complex.star_def]
  ring

/-- The source pairing evaluates against the same folded Schwartz test.
On the right appears the actual derivative of the physical radial nonlinearity. -/
theorem physicalSource_pair_ae {Q : ℝ → RayL2} {t₀ T M a b : ℝ} (hM : 0 < M)
    (energy : ∀ t ∈ Ioo t₀ T, ‖Q t‖ ≤ M) (strich : localStrichartz Q t₀ T)
    (ha : t₀ < a) (hab : a < b) (hb : b < T) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ ψ : 𝓢(ℝ,ℂ),
      ⟪ψ.toLp 2,physicalSource (Q t)⟫_ℂ = Complex.I *
        ∫ r in Ioi (0:ℝ), (star (ψ r)+star (ψ (-r))) *
          HBL.TypeIIDynamicSelection.QuadraticEnergyForcing.coordSource (Q t) r := by
  filter_upwards [ae_source_eq_coordinate hM energy strich ha hab hb] with t ht
  intro ψ
  have hz : ∀ᵐ r : ℝ, r ≤ 0 → (source (Q t)) r = 0 := by
    filter_upwards [ht] with r hr hn
    rw [hr,indicator_of_notMem (show r ∉ Ioi (0:ℝ) from not_lt_of_ge hn)]
  rw [physicalSource,inner_smul_right,even_pair ψ hz]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr hp
  rw [hr,indicator_of_mem hp]

/-- The physical even-extended energy-coordinate source is Bochner integrable
on a compact window of the positive-ray Strichartz trajectory. -/
theorem physicalSource_integrable {Q : ℝ → RayL2} {t₀ T M a b : ℝ} (hM : 0 < M)
    (energy : ∀ t ∈ Ioo t₀ T, ‖Q t‖ ≤ M) (strich : localStrichartz Q t₀ T)
    (ha : t₀ < a) (hab : a < b) (hb : b < T)
    (weak : ∀ w : RayL2, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Icc a b)) :
    IntegrableOn (fun t => physicalSource (Q t)) (Icc a b) := by
  have h := local_coordinate_source_integrable hM energy strich ha hab hb weak
  exact (even.integrable_comp h).smul Complex.I

/-- Return to the original radial energy coordinate once its reflected physical
equation has been obtained using compact tests. -/
theorem ray_strong_of_compactLaw {Q : ℝ → RayL2} {t₀ T M a b : ℝ} (hM : 0 < M)
    (energy : ∀ t ∈ Ioo t₀ T, ‖Q t‖ ≤ M) (strich : localStrichartz Q t₀ T)
    (ha : t₀ < a) (hab : a < b) (hb : b < T)
    (weak : ∀ w : RayL2, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Icc a b))
    (pos : ∀ t ∈ Icc a b, ∀ᵐ r : ℝ, r ≤ 0 → Q t r = 0)
    (eqn : CompactLaw (fun t => even (Q t)) (fun t => physicalSource (Q t)) a b) :
    ContinuousOn Q (Icc a b) := by
  apply strong_of_even_strong pos
  apply full_line_strong_of_compactLaw hab.le
    (physicalSource_integrable hM energy strich ha hab hb weak) (M:=2*M) _ (even_weak weak) eqn
  intro t ht
  exact (even_bound _).trans (mul_le_mul_of_nonneg_left (energy t ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩) (by norm_num))

#print axioms even_pair
#print axioms physicalSource_pair_ae
#print axioms ray_strong_of_compactLaw
end HBL.TypeIIDynamicSelection.QuadraticEvenRay
