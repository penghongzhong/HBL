import HBL.TypeIIDynamicSelection.StationaryCheckpointBand

/-! Sharp dependence of the stationary signal along r=(T-t)^2 on the
ratio of the two endpoint times to blow-up. -/
noncomputable section
open Filter Set
open scoped Topology
namespace HBL.TypeIIDynamicSelection.CheckpointBandWidth
open TerminalMassRigidity QuadraticTypeII QuadraticBubbleCoordinate QuadraticWeakLimit QuadraticCriticalDilation
open StationaryCheckpointBand

def level (m : ℝ) := Real.sqrt (m/(1+m^2))

theorem probe_lipschitz (q z : RayL2) {r : ℝ} (hr : 0<r) :
    |probe (energyPrimitive q) r-probe (energyPrimitive z) r|≤‖q-z‖ := by
  rw [probe,probe,←sub_div,abs_div,abs_of_pos (Real.sqrt_pos.mpr hr),div_le_iff₀ (Real.sqrt_pos.mpr hr)]
  have B := abs_norm_sub_norm_le (energyPrimitive q r) (energyPrimitive z r)
  rw [←primitive_sub] at B
  exact B.trans ((primitive_estimate _ _).trans_eq (mul_comm ..))

private theorem square_signal {l r : ℝ} (hl : 0<l) (hr : 0<r) :
    (probe (energyPrimitive (ground hl)) r)^2=(l*r)/(1+(l*r)^2) := by
  exact (eq_div_iff (by positivity)).mpr (ground_signal_eq hl hr)

theorem stationary_band_scale {T d m : ℝ} (hd : 0<d) (hm : 1≤m) :
    let l := m/d^2
    ∃ hl : 0<l, ∀ t∈Icc (T-d) (T-d/m),
      level m≤probe (energyPrimitive (ground hl)) ((T-t)^2) ∧
        probe (energyPrimitive (ground hl)) ((T-t)^2)≤Real.sqrt (1/2:ℝ) := by
  have hmp : 0<m := zero_lt_one.trans_le hm
  let l := m/d^2
  have hl : 0<l := div_pos hmp (sq_pos_of_pos hd)
  refine ⟨hl,fun t ht => ?_⟩
  let y := T-t
  have low : d/m≤y := by dsimp [y]; linarith only [ht.2]
  have high : y≤d := by dsimp [y]; linarith only [ht.1]
  have yp := (div_pos hd hmp).trans_le low
  let x := l*y^2
  have up : x≤m := by
    change m/d^2*y^2≤m
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hd)]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ yp.le hd.le).mpr high) hmp.le
  have dn : 1≤m*x := by
    have dq := (div_le_iff₀ hmp).mp low
    have ds := (sq_le_sq₀ hd.le (mul_nonneg yp.le hmp.le)).mpr dq
    change 1≤m*(m/d^2*y^2)
    rw [show m*(m/d^2*y^2)=(y*m)^2/d^2 by ring,le_div_iff₀ (sq_pos_of_pos hd),one_mul]
    exact ds
  have h : m/(1+m^2)≤x/(1+x^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr dn) (sub_nonneg.mpr up)]
  have hr := sq_pos_of_pos yp
  have p : 0≤probe (energyPrimitive (ground hl)) (y^2) := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  change m/(1+m^2)≤(l*y^2)/(1+(l*y^2)^2) at h
  rw [←square_signal hl hr] at h
  exact ⟨(Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq p),GroundMassThreshold.ground_probe_bound hl hr⟩

theorem stationary_band {T d m : ℝ} (hd : 0<d) (hm : 1≤m) :
    ∃ l : ℝ, ∃ hl : 0<l, ∀ t∈Icc (T-d) (T-d/m),
      level m≤probe (energyPrimitive (ground hl)) ((T-t)^2) ∧
        probe (energyPrimitive (ground hl)) ((T-t)^2)≤Real.sqrt (1/2:ℝ) := by
  obtain ⟨hl,h⟩ := stationary_band_scale (T:=T) hd hm
  exact ⟨m/d^2,hl,h⟩

private theorem interior {m x : ℝ} (hm : 1≤m) (hx : 0<x)
    (h : m/(1+m^2)<x/(1+x^2)) : 1<m*x ∧ x<m := by
  have p := (div_lt_div_iff₀ (by positivity : (0:ℝ)<1+m^2) (by positivity : (0:ℝ)<1+x^2)).mp h
  have fact : 0<(m*x-1)*(m-x) := by nlinarith only [p]
  rcases (mul_pos_iff.mp fact) with h | h
  · exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  · exfalso
    have mx : x≤m*x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm hx.le
    linarith only [h.1,h.2,mx,hm]

/-- No stationary scale can have a strictly higher signal at both endpoints. -/
theorem sharp_endpoints {m d l : ℝ} (hm : 1≤m) (hd : 0<d) (hl : 0<l) :
    min (probe (energyPrimitive (ground hl)) ((d/m)^2))
      (probe (energyPrimitive (ground hl)) (d^2)) ≤ level m := by
  have mp := zero_lt_one.trans_le hm
  have hs {r : ℝ} (hr : 0<r) (h : level m<probe (energyPrimitive (ground hl)) r) :
      1<m*(l*r) ∧ l*r<m := by
    have h0 : 0≤level m := Real.sqrt_nonneg _
    have hi := (sq_lt_sq₀ h0 (h0.trans h.le)).mpr h
    rw [level,Real.sq_sqrt (by positivity),square_signal hl hr] at hi
    exact interior hm (mul_pos hl hr) hi
  by_contra bad
  have h := lt_of_not_ge bad
  have lo := (hs (sq_pos_of_pos (div_pos hd mp)) (h.trans_le (min_le_left ..))).1
  have up := (hs (sq_pos_of_pos hd) (h.trans_le (min_le_right ..))).2
  have eq : m*(l*(d/m)^2)=(l*d^2)/m := by field_simp
  rw [eq,lt_div_iff₀ mp,one_mul] at lo
  exact lo.not_ge up.le

/-- The endpoint obstruction is stable under independent perturbations at
the two times; no equation for the perturbations is needed. -/
theorem endpoint_bound {m d l : ℝ} (hm : 1≤m) (hd : 0<d) (hl : 0<l)
    (q₀ q₁ : RayL2) {ε : ℝ} (h₀ : ‖q₀-ground hl‖≤ε) (h₁ : ‖q₁-ground hl‖≤ε) :
    min (probe (energyPrimitive q₀) ((d/m)^2)) (probe (energyPrimitive q₁) (d^2))≤
      (Real.sqrt m)⁻¹+ε := by
  have mp := zero_lt_one.trans_le hm
  have a := (abs_le.mp (probe_lipschitz q₀ (ground hl) (sq_pos_of_pos (div_pos hd mp)))).2
  have b := (abs_le.mp (probe_lipschitz q₁ (ground hl) (sq_pos_of_pos hd))).2
  have bound := sharp_endpoints hm hd hl
  have c : level m≤(Real.sqrt m)⁻¹ := by
    rw [level,←Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) mp]
    nlinarith
  rcases le_total (probe (energyPrimitive (ground hl)) ((d/m)^2))
      (probe (energyPrimitive (ground hl)) (d^2)) with h | h
  · rw [min_eq_left h] at bound
    apply (min_le_left ..).trans
    linarith only [a,h₀,bound,c]
  · rw [min_eq_right h] at bound
    apply (min_le_right ..).trans
    linarith only [b,h₁,bound,c]

#print axioms probe_lipschitz
#print axioms stationary_band_scale
#print axioms stationary_band
#print axioms sharp_endpoints
#print axioms endpoint_bound
end HBL.TypeIIDynamicSelection.CheckpointBandWidth
