import HBL.TypeIIDynamicSelection.ScaledGroundGarding
import HBL.TypeIIDynamicSelection.StationaryGalerkinHorizons
import HBL.TypeIIDynamicSelection.CheckpointBandWidth

/-! Selection of a single canonical finite Hartree orbit on the entire prescribed
band, at every sufficiently large rank. The time interval can contain arbitrarily
many checkpoints. The explicit lower signal depends on the endpoint ratio. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GalerkinParabolicBands
open TerminalMassRigidity QuadraticTypeII QuadraticBubbleCoordinate QuadraticGalerkinHierarchy
open QuadraticGalerkinFlow QuadraticGalerkinSequence QuadraticGalerkinGroundCutoff
open GroundRelativeEnergy GroundFrozenResidual GroundEnergyConservation StationaryGalerkinSlab
open StationaryGalerkinHorizons CheckpointBandWidth ScaledGroundGarding

theorem fixed_scale_stability {l : ℝ} (hl : 0<l) (L δ : ℝ) (hδ : 0<δ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ),
      ‖model (frame k) z-ground hl‖<ξ → ∀ t∈Icc (T-L) T, ‖orbit k T z t-ground hl‖<δ := by
  obtain ⟨A,hA,comp⟩ := exists_compact_pair hl
  exact on_compact_of_slab (ground hl)
    (uniform_slab_of_bounds (ground hl) A hA (nonlinear_garding_of_compact _ _ comp)
      (relative_conserved_at_scale hl) (fun h v => near_ground_residual_at_scale hl h v)) L δ hδ

theorem one_orbit_on_band {d m ε : ℝ} (hd : 0<d) (hm : 1≤m) (he : 0<ε) (T : ℝ) :
    ∃ l : ℝ, ∃ hl : 0<l, ∀ᶠ k in atTop, ∃ z : Fin (count k)→ℂ,
      ∀ t∈Icc (T-d) (T-d/m),
        let q := orbit k (T-d/m) z t
        ‖q-ground hl‖<ε ∧ ‖q‖≤Real.sqrt Real.pi+ε ∧
        level m-ε<(T-t)*‖rayField q ((T-t)^2)‖ ∧
        (T-t)*‖rayField q ((T-t)^2)‖<Real.sqrt (1/2:ℝ)+ε := by
  have mp := zero_lt_one.trans_le hm
  obtain ⟨l,hl,bounds⟩ := stationary_band (T:=T) hd hm
  obtain ⟨ξ,hξ,slab⟩ := fixed_scale_stability hl d ε he
  refine ⟨l,hl,?_⟩
  filter_upwards [eventually_approximate_ground hl hξ] with k hk
  obtain ⟨z,hz⟩ := hk
  refine ⟨z,fun t ht => ?_⟩
  let q := orbit k (T-d/m) z t
  have low : (T-d/m)-d≤t := by linarith only [ht.1,(div_pos hd mp).le]
  have nc : ‖q-ground hl‖<ε := slab k _ z hz t ⟨low,ht.2⟩
  have u := norm_add_le (q-ground hl) (ground hl)
  rw [sub_add_cancel] at u
  have en : ‖q‖≤Real.sqrt Real.pi+ε := by linarith only [nc,u,ground_bound hl]
  have tp : 0<T-t := by linarith only [ht.2,div_pos hd mp]
  have hr := sq_pos_of_pos tp
  have diff := abs_le.mp (probe_lipschitz q (ground hl) hr)
  obtain ⟨lo,hi⟩ := bounds t ht
  have iden := GalerkinFluxCriterion.amplitude_probe_identity q hr
  rw [Real.sqrt_sq tp.le,mul_comm] at iden
  refine ⟨nc,en,?_,?_⟩
  · change level m-ε<(T-t)*‖rayField q ((T-t)^2)‖
    rw [iden]
    linarith only [lo,diff.1,nc]
  · change (T-t)*‖rayField q ((T-t)^2)‖<_
    rw [iden]
    linarith only [hi,diff.2,nc]

theorem dyadic_orbit {d : ℝ} (hd : 0<d) (T : ℝ) :
    ∀ᶠ k in atTop, ∃ z : Fin (count k)→ℂ, ∀ t∈Icc (T-d) (T-d/2),
      let q := orbit k (T-d/2) z t
      ‖q‖≤Real.sqrt Real.pi+1/10 ∧
      1/2<(T-t)*‖rayField q ((T-t)^2)‖ ∧ (T-t)*‖rayField q ((T-t)^2)‖<1 := by
  obtain ⟨_,_,ev⟩ := one_orbit_on_band (m:=2) (ε:=1/10) hd (by norm_num) (by norm_num) T
  have c : (1/2:ℝ)<level 2-1/10 := by
    have u : (3/5:ℝ)<Real.sqrt (2/5) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have eq : level 2=Real.sqrt (2/5:ℝ) := by unfold level; norm_num
    rw [eq]
    linarith only [u]
  have C : Real.sqrt (1/2:ℝ)+1/10<1 := by
    have u : Real.sqrt (1/2:ℝ)<9/10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith only [u]
  filter_upwards [ev] with k hk
  obtain ⟨z,hz⟩ := hk
  exact ⟨z,fun t ht => ⟨(hz t ht).2.1,c.trans (hz t ht).2.2.1,(hz t ht).2.2.2.trans C⟩⟩

#print axioms fixed_scale_stability
#print axioms one_orbit_on_band
#print axioms dyadic_orbit
end HBL.TypeIIDynamicSelection.GalerkinParabolicBands
