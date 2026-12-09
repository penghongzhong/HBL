import HBL.TypeIIDynamicSelection.HartreeCommonWindow
import HBL.TypeIIDynamicSelection.FixedMeshEnergy
import HBL.TypeIIDynamicSelection.PositiveFiniteHorizons

/-! A scalar lifespan for strong radial blowup. Its finite-level tests use
nonempty time intervals all the way to the calibrated terminal snapshot. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.WeightedHartreeHorizon
open TerminalMassRigidity QuadraticGalerkinHierarchy QuadraticGalerkinSequence GalerkinMassBalance
open GalerkinRadialDifferences HartreeMeasuredBlowup GalerkinCommonHorizon FixedMeshEnergy
open LocalMassClock HartreeCommonWindow

def weight (T t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((T-t)^4)

def checks (A : ℝ→RayL2) (T h : ℝ) (k : ℕ) :=
  ∀ j : ℕ, j≤k → (∫⁻ t in Icc (T-h) T, weight T t*(sampledSixth (A t) j)^(1/3:ℝ))≤1

theorem checks_on_short_window {A : ℝ→RayL2} {T h : ℝ} {k : ℕ} (h₁ : h≤1)
    (raw : ∀ j : ℕ, j≤k → (∫⁻t in Icc (T-h) T, (sampledSixth (A t) j)^(1/3:ℝ))≤1) :
    checks A T h k := by
  intro j hj
  apply le_trans _ (raw j hj)
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have ht₀ : 0≤T-t := sub_nonneg.mpr ht.2
  have ht₁ : T-t≤1 := by linarith [ht.1]
  have hp : (T-t)^4≤1 := pow_le_one₀ ht₀ ht₁
  have hw : weight T t≤1 := by simpa only [weight,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  exact le_trans (mul_le_mul_of_nonneg_right hw (show 0≤(sampledSixth (A t) j)^(1/3:ℝ) from bot_le)) (one_mul _).le

theorem compact_samples {A : ℕ→ℝ→RayL2} {T h : ℝ}
    (rows : ∀ k, checks (A k) T h k) : sampledBound A (T-h) T := by
  intro a b ha _ hb
  let w := weight T b
  have wpos : w≠0 := (ENNReal.ofReal_pos.mpr (pow_pos (sub_pos.mpr hb) 4)).ne'
  have wfin : w≠⊤ := ENNReal.ofReal_ne_top
  refine ⟨w⁻¹,lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr wpos),?_⟩
  intro j
  filter_upwards [eventually_ge_atTop j] with k hk
  let f := fun t => (sampledSixth (A k t) j)^(1/3:ℝ)
  have win : Icc a b ⊆ Icc (T-h) T := Icc_subset_Icc ha.le hb.le
  have bd : w*(∫⁻t in Icc a b, f t) ≤ 1 := by
    rw [←lintegral_const_mul' _ _ wfin]
    apply le_trans _ (rows k j hk)
    apply le_trans _ (lintegral_mono_set (f:=fun t => weight T t*f t) win)
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have ww : w≤weight T t := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (sub_nonneg.mpr hb.le) (sub_le_sub_left ht.2 T) 4)
    exact mul_le_mul_of_nonneg_right ww (show 0≤f t from bot_le)
  have z := mul_le_mul_of_nonneg_left bd (show 0≤w⁻¹ from bot_le)
  simpa only [←mul_assoc,ENNReal.inv_mul_cancel wpos wfin,one_mul,mul_one] using z

def WitnessAt (K T M : ℝ) (k : ℕ) (h : ℝ) : Prop :=
  ∃ n : ℕ, k≤n ∧ ∃ l : ℝ, 0<l ∧ l≤1/((k:ℝ)+1) ∧
    ∃ z : Fin (count n) → ℂ, ∃ d B : ℝ,
      clockOn (orbitField n T z) (orbitResidual n T z) K T l (1/4) 4 (T-h) d B ∧
      (∀ t∈Icc (T-h) T, ‖orbit n T z t‖≤M) ∧
      (1/2≤∫ r in (5:ℝ)..6, ‖orbitField n T z T r‖^2) ∧ checks (orbit n T z) T h k

abbrev WeightedWitness (T M : ℝ) (k : ℕ) (h : ℝ) := WitnessAt 1 T M k h

/-- The integrals here include the entire positive-length interval. -/
theorem all_stages :
    ∃ M : ℝ, ∀ (T : ℝ) (k : ℕ), ∃ h ∈ Ioc (0:ℝ) 1, WeightedWitness T M k h := by
  obtain ⟨M,all⟩ := exists_uniform_positive_finite_horizons
  refine ⟨M,?_⟩
  intro T k
  obtain ⟨h,ph,n,hn,l,pl,cap,z,d,B,clock,energy,shell⟩ :=
    exists_witness_of_positive_horizon (all T k)
  obtain ⟨g,pg,gh,g₁,full⟩ := full_short_interval_samples (orbit n T z) ph k energy
  have sub : T-h≤T-g := sub_le_sub_left gh _
  exact ⟨g,⟨pg,g₁⟩,n,hn,l,pl,cap,z,d,B,clockOn_restrict clock sub (sub_lt_self _ pg),
    fun t ht => energy t ⟨sub.trans ht.1,ht.2⟩,shell,checks_on_short_window g₁ full⟩

def lengthsAt (K T M : ℝ) : Set ℝ := insert 0 {h | h∈Ioc 0 1 ∧ ∀ k, WitnessAt K T M k h}

def lifespanAt (K T M : ℝ) : ℝ := sSup (lengthsAt K T M)

theorem strong_blowup_of_positive_lifespan_at {K T M : ℝ} (hK : 0<K) (hp : 0<lifespanAt K T M) :
    ∃ a : ℝ, a<T ∧ measuredBlowupAt (Real.sqrt K) a T := by
  obtain ⟨h,hm,ph⟩ := exists_lt_of_lt_csSup
    (show (lengthsAt K T M).Nonempty from ⟨0,mem_insert _ _⟩) hp
  rcases hm with h₀|⟨_,rows⟩
  · exact False.elim ((lt_irrefl (0:ℝ)) (h₀ ▸ ph))
  · choose n high l pos cap z d B clock energy _shell mesh using rows
    have ha : T-h<T := sub_lt_self _ ph
    exact ⟨T-h,ha,strong_at_level_of_windows z hK ha high pos cap clock energy (compact_samples mesh)⟩

abbrev lengths (T M : ℝ) := lengthsAt 1 T M
abbrev lifespan (T M : ℝ) := lifespanAt 1 T M

theorem strong_blowup_of_positive_lifespan {T M : ℝ} (hp : 0<lifespan T M) :
    ∃ a : ℝ, a<T ∧ measuredBlowupAt 1 a T := by
  simpa only [Real.sqrt_one] using strong_blowup_of_positive_lifespan_at zero_lt_one hp

#print axioms strong_blowup_of_positive_lifespan_at
#print axioms checks_on_short_window
#print axioms compact_samples
#print axioms all_stages
#print axioms strong_blowup_of_positive_lifespan
end HBL.TypeIIDynamicSelection.WeightedHartreeHorizon
