import HBL.TypeIIDynamicSelection.GalerkinRadialDifferences

/-! At each fixed spatial resolution a kinetic energy ball has a finite,
orbit-independent sample bound. Finitely many resolutions therefore admit a
genuinely nonempty common time interval of integrated sample bound one. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.FixedMeshEnergy
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit GalerkinRadialDifferences

theorem sample_bound_on_ball (M : ℝ) (k : ℕ) :
    ∃ b : ℝ, 0≤b ∧ ∀ q : RayL2, ‖q‖≤M →
      (sampledSixth q k)^(1/3:ℝ)≤ENNReal.ofReal b := by
  let d : ℝ := k+1
  let s := mesh k
  let P := √(d+s)*max M 0
  let G := (s⁻¹*(P+P)+P/s)/s
  have ds : 0<s := by unfold s mesh; positivity
  have dd : 0<d := by dsimp [d]; positivity
  have PP : 0≤P := mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
  have GG : 0≤G := div_nonneg (add_nonneg (mul_nonneg (inv_nonneg.mpr ds.le) (add_nonneg PP PP))
    (div_nonneg PP ds.le)) ds.le
  let B := ENNReal.ofReal (d^2*G^6)*volume (annulus k)
  have fin : B<⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_Icc.measure_lt_top)
  have powfin : B^(1/3:ℝ)<⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) fin.ne
  refine ⟨(B^(1/3:ℝ)).toReal,ENNReal.toReal_nonneg,?_⟩
  intro q hq
  rw [ENNReal.ofReal_toReal powfin.ne]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  have pbound {r : ℝ} (hr : r≤d+s) : ‖energyPrimitive q r‖≤P :=
    (primitive_estimate q r).trans (mul_le_mul (Real.sqrt_le_sqrt hr) (hq.trans (le_max_left _ _))
      (norm_nonneg _) (Real.sqrt_nonneg _))
  have bound (r : ℝ) (hr : r∈annulus k) : ‖slopeSample q k r‖≤G := by
    have rpos := ds.trans_le hr.1
    have left : ‖energyPrimitive q (r+s)‖≤P := pbound (add_le_add hr.2 le_rfl)
    have right : ‖energyPrimitive q r‖≤P := pbound (hr.2.trans (le_add_of_nonneg_right ds.le))
    have rv : ‖rayField q r‖≤P/s := by
      rw [rayField,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rpos]
      exact (div_le_div_of_nonneg_right right rpos.le).trans
        (div_le_div_of_nonneg_left PP ds hr.1)
    have num : ‖s⁻¹ • (energyPrimitive q (r+s)-energyPrimitive q r)-rayField q r‖≤s⁻¹*(P+P)+P/s :=
      (norm_sub_le _ _).trans (add_le_add (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ds)]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add left right)) (inv_nonneg.mpr ds.le)) rv)
    rw [slopeSample,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rpos]
    exact (div_le_div_of_nonneg_right num rpos.le).trans
      (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg (inv_nonneg.mpr ds.le) (add_nonneg PP PP))
        (div_nonneg PP ds.le)) ds hr.1)
  let f := fun r : ℝ => ENNReal.ofReal (r^2*‖slopeSample q k r‖^6)
  change (∫⁻ r in Ioi (0:ℝ), (annulus k).indicator f r) ≤ B
  apply (setLIntegral_le_lintegral _ _).trans
  rw [lintegral_indicator (show MeasurableSet (annulus k) from measurableSet_Icc)]
  calc (∫⁻ r in annulus k, f r) ≤ ∫⁻ _ in annulus k, ENNReal.ofReal (d^2*G^6) := by
         apply setLIntegral_mono' (show MeasurableSet (annulus k) from measurableSet_Icc)
         intro r hr
         exact ENNReal.ofReal_le_ofReal (mul_le_mul
           (pow_le_pow_left₀ (ds.le.trans hr.1) hr.2 2)
           (pow_le_pow_left₀ (norm_nonneg _) (bound r hr) 6) (by positivity) (sq_nonneg _))
       _ = B := by rw [lintegral_const,Measure.restrict_apply_univ]

theorem finite_mesh_bound_on_ball (M : ℝ) (k : ℕ) :
    ∃ b : ℝ, 0≤b ∧ ∀ j≤k, ∀ q : RayL2, ‖q‖≤M →
      (sampledSixth q j)^(1/3:ℝ)≤ENNReal.ofReal b := by
  choose B hB estimate using sample_bound_on_ball M
  let b := ∑ j ∈ Finset.range (k+1), B j
  refine ⟨b,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro j hj q hq
  exact (estimate j q hq).trans (ENNReal.ofReal_le_ofReal
    (Finset.single_le_sum (f:=B) (fun i _ => hB i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))

theorem full_short_interval_samples (A : ℝ→RayL2) {M T h : ℝ} (hh : 0<h) (k : ℕ)
    (bound : ∀ t∈Icc (T-h) T, ‖A t‖≤M) :
    ∃ g : ℝ, 0<g ∧ g≤h ∧ g≤1 ∧ ∀ j≤k,
      (∫⁻ t in Icc (T-g) T, (sampledSixth (A t) j)^(1/3:ℝ))≤1 := by
  obtain ⟨b,hb,est⟩ := finite_mesh_bound_on_ball M k
  let g := min (min h 1) (1/(b+1))
  have gb : g≤1/(b+1) := min_le_right _ _
  have gₕ : g≤h := (min_le_left _ _).trans (min_le_left _ _)
  have gp : 0<g := lt_min (lt_min hh zero_lt_one) (by positivity)
  refine ⟨g,gp,gₕ,(min_le_left _ _).trans (min_le_right _ _),?_⟩
  intro j hj
  have small : b*g≤1 := by
    have h₁ := (le_div_iff₀ (show 0<b+1 by linarith)).mp gb
    nlinarith only [h₁,gp.le]
  calc (∫⁻ t in Icc (T-g) T, (sampledSixth (A t) j)^(1/3:ℝ)) ≤ ∫⁻ _ in Icc (T-g) T, ENNReal.ofReal b := by
         apply setLIntegral_mono' measurableSet_Icc
         intro t ht
         exact est j hj (A t) (bound t ⟨(sub_le_sub_left gₕ _).trans ht.1,ht.2⟩)
       _ = ENNReal.ofReal (b*g) := by
         rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_sub_cancel,ENNReal.ofReal_mul hb]
       _ ≤ 1 := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal small

#print axioms sample_bound_on_ball
#print axioms finite_mesh_bound_on_ball
#print axioms full_short_interval_samples
end HBL.TypeIIDynamicSelection.FixedMeshEnergy
