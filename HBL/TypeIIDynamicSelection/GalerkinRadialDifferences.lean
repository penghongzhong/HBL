import HBL.TypeIIDynamicSelection.GalerkinConsistency
import HBL.TypeIIDynamicSelection.QuadraticStrichartzLimit
import HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Fixed radial differences of the physical primitive recover the exact
local critical spacetime estimate after passage to a weak limit. No radial
derivative of any approximating solution occurs in the hypotheses. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.GalerkinRadialDifferences
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit GalerkinConsistency
open QuadraticStrichartzLimit QuadraticSourcePrimitive

def mesh (k : ℕ) : ℝ := 1/((k:ℝ)+1)
def annulus (k : ℕ) := Icc (mesh k) ((k:ℝ)+1)

/-- Averages of (ru)' over [r,r+h], expressed by two measured primitives. -/
def slopeSample (q : RayL2) (k : ℕ) (r : ℝ) : ℂ :=
  ((mesh k)⁻¹ • (energyPrimitive q (r+mesh k)-energyPrimitive q r)-rayField q r)/(r:ℂ)

private def weighted (r : ℝ) (z : ℂ) := ENNReal.ofReal (r^2*‖z‖^6)
private def sampledRow (q : RayL2) (k : ℕ) (r : ℝ) : ℝ≥0∞ :=
  (annulus k).indicator (fun x => weighted x (slopeSample q k x)) r

def sampledSixth (q : RayL2) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0:ℝ), sampledRow q k r

/-- Each fixed mesh only tests a compact annulus. The minimum resolution
required for a given mesh is allowed to depend on that mesh. -/
def sampledBound (A : ℕ → ℝ → RayL2) (t₀ T : ℝ) : Prop :=
  ∀ a b : ℝ, t₀<a → a<b → b<T → ∃ K : ℝ≥0∞, K<⊤ ∧ ∀ k : ℕ, ∀ᶠ n in atTop,
    (∫⁻ t in Icc a b, (sampledSixth (A n t) k)^(1/3:ℝ))≤K

private theorem row_meas (q : RayL2) (k : ℕ) : Measurable (sampledRow q k) := by
  change Measurable ((annulus k).indicator _)
  apply Measurable.indicator _ measurableSet_Icc
  have h := (continuous_primitive q).measurable
  unfold weighted slopeSample rayField
  fun_prop

private theorem weighted_tendsto {α : Type*} {l : Filter α} {z : α → ℂ} {v : ℂ} (r : ℝ)
    (h : Tendsto z l (𝓝 v)) : Tendsto (fun i => weighted r (z i)) l (𝓝 (weighted r v)) :=
  ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((h.norm.pow 6).const_mul (r^2))

/-- Each fixed annular measurement is lower semicontinuous for weak energy
convergence. Only the primitive at r and at r+h needs to converge. -/
theorem sampled_lsc {A : ℕ → RayL2} {q : RayL2} (h : WeakTo A q) (k : ℕ) :
    sampledSixth q k ≤ liminf (fun n => sampledSixth (A n) k) atTop := by
  have conv (r : ℝ) : Tendsto (fun n => sampledRow (A n) k r) atTop (𝓝 (sampledRow q k r)) := by
    by_cases hr : r∈annulus k
    · simp only [sampledRow,indicator_of_mem hr]
      apply weighted_tendsto
      unfold slopeSample rayField
      have hp := ((primitive_at_of_weak h (r+mesh k)).sub (primitive_at_of_weak h r)).const_smul (mesh k)⁻¹
      exact (hp.sub ((primitive_at_of_weak h r).div_const (r:ℂ))).div_const (r:ℂ)
    · simp [sampledRow,hr]
  calc sampledSixth q k = ∫⁻ r in Ioi (0:ℝ), liminf (fun n => sampledRow (A n) k r) atTop :=
        lintegral_congr_ae (Eventually.of_forall fun r => (conv r).liminf_eq.symm)
       _ ≤ _ := lintegral_liminf_le' (fun n => (row_meas (A n) k).aemeasurable)

/-- Lebesgue differentiation of the physical energy primitive recovers
the full sixth-power integral from increasingly fine, expanding annuli. -/
theorem recover_sixth (q : RayL2) :
    radialGradientSixth q ≤ liminf (fun k => sampledSixth q k) atTop := by
  have h0 : Tendsto mesh atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall (fun n => by
      change 0 < 1/((n:ℝ)+1)
      positivity)⟩
  have hu : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ha : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun k => sampledRow q k r) atTop (𝓝 (weighted r ((q r-rayField q r)/(r:ℂ)))) := by
    filter_upwards [primitive_jet q,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))]
      with r hr hp
    have hs := hr.tendsto_slope_zero_right.comp h0
    have hc := weighted_tendsto r ((hs.sub (tendsto_const_nhds (x:=rayField q r))).div_const (r:ℂ))
    apply hc.congr'
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (show 0<r from hp),
      hu.eventually (eventually_ge_atTop r)] with k hk hb
    change weighted r (slopeSample q k r) = sampledRow q k r
    rw [sampledRow,indicator_of_mem (show r∈annulus k from ⟨hk.le,hb⟩)]
  calc
    radialGradientSixth q = ∫⁻ r in Ioi (0:ℝ), weighted r ((q r-rayField q r)/(r:ℂ)) := by
      simp only [radialGradientSixth,weighted,ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    _ = ∫⁻ r in Ioi (0:ℝ),liminf (fun k => sampledRow q k r) atTop :=
      lintegral_congr_ae (ha.mono fun _ h => h.liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le' (fun k => (row_meas q k).aemeasurable)

private theorem meas_of_weak_lsc {G : RayL2 → ℝ≥0∞} {A : ℝ → RayL2} {a b : ℝ}
    (lsc : ∀ {v : ℕ → RayL2} {q : RayL2}, WeakTo v q → G q ≤ liminf (fun n => G (v n)) atTop)
    (w : ∀ v : RayL2, ContinuousOn (fun t => ⟪v,A t⟫_ℂ) (Icc a b)) :
    AEMeasurable (fun t => G (A t)) (volume.restrict (Icc a b)) := by
  have hsc : LowerSemicontinuous (fun t : Icc a b => G (A t)) := by
    apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro c
    apply isSeqClosed_iff_isClosed.mp
    intro s t hsc hs
    have hw : WeakTo (fun n => A (s n)) (A t) := fun v =>
      ((continuousOn_iff_continuous_domRestrict.mp (w v)).tendsto t).comp hs
    exact (lsc hw).trans (liminf_le_of_frequently_le' (.of_forall hsc))
  exact aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hsc.measurable

private theorem power_liminf {v : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (h : c≤liminf v atTop) :
    c^(1/3:ℝ) ≤ liminf (fun n => (v n)^(1/3:ℝ)) atTop := by
  have m : Monotone (fun x : ℝ≥0∞ => x^(1/3:ℝ)) := fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)
  exact (m h).trans_eq (m.map_liminf_of_continuousAt v ENNReal.continuous_rpow_const.continuousAt)

set_option maxHeartbeats 2400000 in
/-- The true limiting solution satisfies the full local endpoint estimate
even when the approximating orbits have no uniform full-gradient estimate. -/
theorem localStrichartz_of_samples {A : ℕ → ℝ → RayL2} {Q : ℝ → RayL2} {t₀ T : ℝ}
    (joint : ∀ s ∈ Ioo t₀ T, ∀ k : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto k atTop atTop →
      Tendsto y atTop (𝓝 s) → WeakTo (fun n => A (k n) (y n)) (Q s))
    (reg : ∀ a b : ℝ, t₀<a → a<b → b<T → ∀ᶠ n in atTop, ContinuousOn (A n) (Icc a b))
    (bound : sampledBound A t₀ T) : localStrichartz Q t₀ T := by
  intro a b ha hab hb
  obtain ⟨K,hK,bd⟩ := bound a b ha hab hb
  have interior {t : ℝ} (ht : t∈Icc a b) : t∈Ioo t₀ T := ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have w (v : RayL2) : ContinuousOn (fun t => ⟪v,Q t⟫_ℂ) (Icc a b) := fun t ht =>
    (inner_continuousAt_of_joint (interior ht) joint v).continuousWithinAt
  have meas (k : ℕ) : AEMeasurable (fun t => (sampledSixth (Q t) k)^(1/3:ℝ)) (volume.restrict (Icc a b)) :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (meas_of_weak_lsc (fun h => sampled_lsc h k) w)
  have finiteMesh (k : ℕ) : (∫⁻ t in Icc a b, (sampledSixth (Q t) k)^(1/3:ℝ)) ≤ K := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((reg a b ha hab hb).and (bd k))
    let f (n : ℕ) (t : ℝ) := (sampledSixth (A (n+N) t) k)^(1/3:ℝ)
    have fm (n : ℕ) : AEMeasurable (f n) (volume.restrict (Icc a b)) :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (meas_of_weak_lsc (fun h => sampled_lsc h k) (fun v =>
          continuousOn_const.inner ((hN (n+N) (Nat.le_add_left _ _)).1)))
    have lower : ∀ᵐ t ∂volume.restrict (Icc a b),
        (sampledSixth (Q t) k)^(1/3:ℝ) ≤ liminf (fun n => f n t) atTop := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=a) (b:=b))] with t ht
      exact power_liminf (sampled_lsc (joint t (interior ht) _ (fun _ => t)
        (tendsto_add_atTop_nat N) tendsto_const_nhds) k)
    exact (lintegral_mono_ae lower).trans ((lintegral_liminf_le' fm).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => (hN (n+N) (Nat.le_add_left _ _)).2)))
  refine ⟨meas_of_weak_lsc (fun h => radialGradientSixth_le_liminf h) w,?_⟩
  calc
    _ ≤ ∫⁻ t in Icc a b, liminf (fun k => (sampledSixth (Q t) k)^(1/3:ℝ)) atTop :=
      lintegral_mono (fun t => power_liminf (recover_sixth (Q t)))
    _ ≤ liminf (fun k => ∫⁻ t in Icc a b, (sampledSixth (Q t) k)^(1/3:ℝ)) atTop :=
      lintegral_liminf_le' meas
    _ ≤ K := liminf_le_of_frequently_le' (.of_forall finiteMesh)
    _ < ⊤ := hK

#print axioms recover_sixth
#print axioms localStrichartz_of_samples
end HBL.TypeIIDynamicSelection.GalerkinRadialDifferences
