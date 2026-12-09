import HBL.TypeIIDynamicSelection.GroundMeshBudget
import HBL.TypeIIDynamicSelection.GalerkinParabolicBands
import HBL.TypeIIDynamicSelection.SingleMeshExtraction

/-! Simultaneous concentration signals and a weighted sixth-moment estimate
on the same genuine orbit. A fixed mesh is chosen before the Galerkin rank,
and the budget on the full interval is independent of that choice. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace HBL.TypeIIDynamicSelection.GalerkinBandMesh
open TerminalMassRigidity QuadraticTypeII QuadraticBubbleCoordinate QuadraticGalerkinHierarchy
open QuadraticGalerkinFlow QuadraticGalerkinSequence QuadraticGalerkinGroundCutoff
open GalerkinRadialDifferences GalerkinSingleMesh SingleMeshExtraction WeightedHartreeHorizon
open GalerkinParabolicBands CheckpointBandWidth GroundMeshBudget

private theorem cube_bound {q : RayL2} {j : ℕ} {l : ℝ} (hl : 0<l)
    (h : sampledSixth q j ≤ ENNReal.ofReal (4096*Real.pi*l^6)) :
    (sampledSixth q j)^(1/3:ℝ)≤ENNReal.ofReal (32*l^2) := by
  have b : 4096*Real.pi*l^6≤(32*l^2)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right Real.pi_le_four (show 0≤4096*l^6 by positivity),
      pow_nonneg hl.le 6]
  have s := ENNReal.rpow_le_rpow (h.trans (ENNReal.ofReal_le_ofReal b)) (by norm_num : (0:ℝ)≤1/3)
  rw [ENNReal.ofReal_pow (by positivity : 0≤32*l^2),←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at s
  simpa only [show ((3:ℕ):ℝ)*(1/3)=1 by norm_num,ENNReal.rpow_one] using s

/-- The terminal time, the band width, and the measured spatial resolution
can be chosen independently. The energy bound and the mesh budget hold on
the whole interval up to the terminal time. -/
theorem orbit_with_budget {d m ε : ℝ} (hd : 0<d) (hm : 1≤m) (he : 0<ε)
    (T : ℝ) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ z : Fin (count k)→ℂ,
      (∀ t∈Icc (T-d) T, ‖orbit k T z t‖≤Real.sqrt Real.pi+ε) ∧
      (∀ t∈Icc (T-d) (T-d/m), level m-ε<(T-t)*‖rayField (orbit k T z t) ((T-t)^2)‖ ∧
        (T-t)*‖rayField (orbit k T z t) ((T-t)^2)‖<Real.sqrt (1/2:ℝ)+ε) ∧
      (∫⁻ t in Icc (T-d) T, weight T t*(sampledSixth (orbit k T z t) j)^(1/3:ℝ))
        ≤ ENNReal.ofReal (32*m^2*d) := by
  let l := m/d^2
  obtain ⟨hl,signal⟩ := stationary_band_scale (T:=T) hd hm
  obtain ⟨δ,hδ,meshBound⟩ := neighborhood hl j
  obtain ⟨ξ,hξ,stab⟩ := fixed_scale_stability hl d (min δ ε) (lt_min hδ he)
  filter_upwards [eventually_approximate_ground hl hξ] with k hk
  obtain ⟨z,hz⟩ := hk
  have near (t : ℝ) (ht : t∈Icc (T-d) T) := stab k T z hz t ht
  refine ⟨z,?_,?_,?_⟩
  · intro t ht
    have h := (near t ht).trans_le (min_le_right ..)
    have n := norm_add_le (orbit k T z t-ground hl) (ground hl)
    rw [sub_add_cancel] at n
    linarith [ground_bound hl]
  · intro t ht
    have mp := zero_lt_one.trans_le hm
    have tp : 0<T-t := by linarith only [ht.2,div_pos hd mp]
    have dlt := (near t ⟨ht.1,by linarith⟩).trans_le (min_le_right ..)
    have hr := sq_pos_of_pos tp
    have diff := abs_le.mp (probe_lipschitz (orbit k T z t) (ground hl) hr)
    obtain ⟨lo,hi⟩ := signal t ht
    have eq := GalerkinFluxCriterion.amplitude_probe_identity (orbit k T z t) hr
    rw [Real.sqrt_sq tp.le,mul_comm] at eq
    rw [eq]
    exact ⟨by linarith only [lo,diff.1,dlt],by linarith only [hi,diff.2,dlt]⟩
  · have bound (t : ℝ) (ht : t∈Icc (T-d) T) :
        weight T t*(sampledSixth (orbit k T z t) j)^(1/3:ℝ)≤ENNReal.ofReal (d^4*(32*l^2)) := by
      have h := cube_bound hl (meshBound _ ((near t ht).trans_le (min_le_left ..)))
      have wt : weight T t ≤ ENNReal.ofReal (d^4) := ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (by linarith only [ht.1] : T-t≤d) 4)
      rw [ENNReal.ofReal_mul (by positivity : 0≤d^4)]
      exact mul_le_mul' wt h
    calc
      _ ≤ ∫⁻ _ in Icc (T-d) T, ENNReal.ofReal (d^4*(32*l^2)) :=
        setLIntegral_mono' measurableSet_Icc bound
      _ = ENNReal.ofReal (d^4*(32*l^2)*d) := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_sub_cancel,ENNReal.ofReal_mul (by positivity : 0≤d^4*(32*l^2))]
      _ = _ := by congr 1; dsimp [l]; field_simp

/-- A complete finite strong mesh check on the full nonempty interval,
together with all dyadic-band amplitude signals on this very orbit. -/
theorem dyadic_master_check {d : ℝ} (hd : 0<d) (hsmall : d≤1/128) (T : ℝ) (s : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ z : Fin (count k)→ℂ, masterCheck (orbit k T z) T d s ∧
      (∀ t∈Icc (T-d) T, ‖orbit k T z t‖≤Real.sqrt Real.pi+1/10) ∧
      ∀ t∈Icc (T-d) (T-d/2), 1/2<(T-t)*‖rayField (orbit k T z t) ((T-t)^2)‖ ∧
        (T-t)*‖rayField (orbit k T z t) ((T-t)^2)‖<1 := by
  have lo : (1/2:ℝ)<level 2-1/10 := by
    have u : (3/5:ℝ)<Real.sqrt (2/5) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have eq : level 2=Real.sqrt (2/5:ℝ) := by unfold level; norm_num
    rw [eq]
    linarith only [u]
  have hi : Real.sqrt (1/2:ℝ)+1/10<1 := by
    have u : Real.sqrt (1/2:ℝ)<9/10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith only [u]
  filter_upwards [orbit_with_budget (m:=2) (ε:=1/10) hd (by norm_num) (by norm_num) T (master s)] with k hk
  obtain ⟨z,en,sig,cost⟩ := hk
  have small : ENNReal.ofReal (32*(2:ℝ)^2*d)≤1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hsmall])
  exact ⟨z,cost.trans small,en,fun t ht => ⟨lo.trans (sig t ht).1,(sig t ht).2.trans hi⟩⟩

#print axioms orbit_with_budget
#print axioms dyadic_master_check
end HBL.TypeIIDynamicSelection.GalerkinBandMesh
