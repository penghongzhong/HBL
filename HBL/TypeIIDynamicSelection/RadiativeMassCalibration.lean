import HBL.TypeIIDynamicSelection.CompactCalibratedData
import HBL.TypeIIDynamicSelection.QuadraticWeakLimit

/-! A single compactly supported energy datum attains the core mass and
inward current calibrations while carrying a fixed amount of exterior mass. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.RadiativeMassCalibration
open TerminalMassRigidity QuadraticWeakLimit DynamicMassRadius

/-- A fixed compact exterior profile, equal to η throughout [5,6]. -/
def tailCutoff : ContDiffBump (11/2:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def radiation (η r : ℝ) : ℂ := ((η * tailCutoff r : ℝ):ℂ)

private theorem tail_zero {r : ℝ} (hr : r≤2) : tailCutoff r=0 := by
  apply tailCutoff.zero_of_le_dist
  rw [Real.dist_eq,abs_of_nonpos (show r-11/2≤0 by linarith)]
  change (2:ℝ) ≤ -(r-11/2)
  linarith

private theorem plateau {r : ℝ} (hr : r∈Icc (5:ℝ) 6) : tailCutoff r=1 := by
  apply tailCutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -(1:ℝ)≤r-11/2 ∧ r-11/2≤1
  constructor <;> linarith [hr.1,hr.2]

/-- The exterior profile and its mass η² are independent of the chosen
core radius. The conserved mass can therefore stay uniformly positive as
the calibrated terminal radius tends to zero. -/
theorem exists_radiative_calibration {ℓ η : ℝ} (hℓ : 0<ℓ) (hℓ1 : ℓ<1) (hη : 0<η) :
    ∃ (q : RayL2) (F : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      (∀ r : ℝ, 0≤r → energyPrimitive q r=F r) ∧ (∀ᵐ r : ℝ, r≤0 → q r=0) ∧
      HasCompactSupport (energyPrimitive q) ∧
      massInside (fun _ => energyPrimitive q) 0 ℓ = massFraction * ℓ^2 ∧
      transverse massFraction (fun _ => energyPrimitive q) 0 ℓ = (3-Real.pi)*ℓ/2 ∧
      current (fun _ => energyPrimitive q) 0 ℓ /
        transverse massFraction (fun _ => energyPrimitive q) 0 ℓ = √ℓ ∧
      (∀ r : ℝ, 3≤r → energyPrimitive q r=radiation η r) ∧
      (∀ r ∈ Icc (5:ℝ) 6, energyPrimitive q r=(η:ℂ)) ∧
      (∫ r in (5:ℝ)..6, ‖energyPrimitive q r‖^2)=η^2 ∧
      η^2≤∫ r, ‖energyPrimitive q r‖^2 := by
  obtain ⟨q₀,F₀,smooth,_,orig,_,_,mass,trans,flux⟩ := exists_smooth_calibrated_snapshot hℓ
  let χ : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let F (r:ℝ) := (χ r:ℂ)*F₀ r+radiation η r
  have sc : ContDiff ℝ (⊤:ℕ∞) (fun r => (χ r:ℂ)) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have sr : ContDiff ℝ (⊤:ℕ∞) (radiation η) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul tailCutoff.contDiff)
  have hf : ContDiff ℝ (⊤:ℕ∞) F := (sc.mul smooth).add sr
  have cc : HasCompactSupport (fun r => (χ r:ℂ)) :=
    χ.hasCompactSupport.comp_left (g:=Complex.ofReal) rfl
  have rc : HasCompactSupport (radiation η) := by
    have c : HasCompactSupport (fun r : ℝ => η*tailCutoff r) := tailCutoff.hasCompactSupport.mul_left
    exact c.comp_left (g:=Complex.ofReal) rfl
  have fc : HasCompactSupport F := cc.mul_right.add rc
  have core (r:ℝ) (h0 : 0≤r) (h2 : r≤2) : F r=energyPrimitive q₀ r := by
    have hχ : χ r=1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg h0]
      exact h2)
    simp only [F,radiation,hχ,Complex.ofReal_one,one_mul,tail_zero h2,mul_zero,Complex.ofReal_zero,
      add_zero,orig r h0]
  have z : F 0=0 := by rw [core _ le_rfl (by norm_num)]; simp [energyPrimitive]
  obtain ⟨q,pq,eq⟩ := realize_profile F (hf.of_le (by simp)) fc z
  have qc : HasCompactSupport (energyPrimitive q) := by
    apply HasCompactSupport.intro fc.isCompact
    intro r hr
    by_cases p : 0≤r
    · exact (eq r p).trans (image_eq_zero_of_notMem_tsupport hr)
    · simp [energyPrimitive,Ioc_eq_empty_of_le (le_of_not_ge p)]
  have onCore (r : ℝ) (h0 : 0≤r) (h2 : r≤2) : energyPrimitive q r=energyPrimitive q₀ r :=
    (eq r h0).trans (core r h0 h2)
  have atℓ := onCore ℓ hℓ.le (by linarith)
  have near : energyPrimitive q =ᶠ[𝓝 ℓ] energyPrimitive q₀ := by
    filter_upwards [Ioi_mem_nhds hℓ,Iio_mem_nhds (show ℓ<2 by linarith)] with r h0 h2
    exact onCore r (le_of_lt h0) (le_of_lt h2)
  have same : massInside (fun _ => energyPrimitive q) 0 ℓ = massInside (fun _ => energyPrimitive q₀) 0 ℓ := by
    apply intervalIntegral.integral_congr
    intro r h
    rw [uIcc_of_le hℓ.le] at h
    exact congrArg (fun v : ℂ => ‖v‖^2) (onCore r h.1 (by linarith [h.2]))
  have away (r:ℝ) (h : 3≤r) : energyPrimitive q r = radiation η r := by
    rw [eq r (by linarith)]
    change (χ r:ℂ)*F₀ r+radiation η r = _
    have cut : χ r=0 := χ.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (by linarith : 0≤r)]
      exact h)
    simp [cut]
  have shell (r:ℝ) (h : r∈Icc (5:ℝ) 6) : energyPrimitive q r=(η:ℂ) := by
    rw [away r (by linarith [h.1]),radiation,plateau h,mul_one]
  have exactMass : (∫ r in (5:ℝ)..6, ‖energyPrimitive q r‖^2) = η^2 := by
    calc
      _ = ∫ _r in (5:ℝ)..6, η^2 := by
        apply intervalIntegral.integral_congr
        intro r h
        rw [uIcc_of_le (by norm_num : (5:ℝ)≤6)] at h
        change ‖energyPrimitive q r‖^2 = η^2
        rw [shell r h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη]
      _ = _ := by norm_num [intervalIntegral.integral_const]
  have global : Integrable (fun r => ‖energyPrimitive q r‖^2) :=
    ((continuous_primitive q).norm.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two] using (qc.norm.mul_right : HasCompactSupport (fun r => ‖energyPrimitive q r‖*‖energyPrimitive q r‖)))
  refine ⟨q,F,hf,fc,eq,pq,qc,same.trans mass,?_,?_,away,shell,exactMass,?_⟩
  · simpa only [transverse,atℓ] using trans
  · simpa only [transverse,current,atℓ,near.deriv_eq] using flux
  · rw [←exactMass,intervalIntegral.integral_of_le (by norm_num : (5:ℝ)≤6)]
    exact setIntegral_le_integral global (Eventually.of_forall fun _ => sq_nonneg _)

#print axioms exists_radiative_calibration
end HBL.TypeIIDynamicSelection.RadiativeMassCalibration
