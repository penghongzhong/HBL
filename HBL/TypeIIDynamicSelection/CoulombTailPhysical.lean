import HBL.TypeIIDynamicSelection.AnnularOuterCorrection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.CoulombTailPhysical
open HBL.TypeIIDynamicSelection.AnnularOuterCorrection

/-- Real exterior field left after cancellation of the 1/r radiation tail. -/
def tail (τ r : ℝ) : ℝ := τ*(core (τ^4) r - core 0 r)

private theorem square_half_power {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (r^2)^(-((n:ℝ)/2)) = (r^n)⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*(-((n:ℝ)/2)) = -(n:ℝ) by ring, Real.rpow_neg hr.le, Real.rpow_natCast]

private theorem parameter_difference {r a q : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hq : 0 < q) :
    |(r^2+a)^(-q)-(r^2)^(-q)| ≤ q*(r^2)^(-q-1)*a := by
  let f := fun x : ℝ => (r^2+x)^(-q)
  let f' := fun x : ℝ => -q*(r^2+x)^(-q-1)
  have hder (x : ℝ) (hx : x ∈ Icc 0 a) : HasDerivWithinAt f (f' x) (Icc 0 a) x := by
    have hpos : 0 < r^2+x := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) hx.1
    exact (by simpa [f,f'] using
      (((hasDerivAt_id x).const_add (r^2)).rpow_const (p:=-q) (Or.inl hpos.ne')) :
      HasDerivAt f (f' x) x).hasDerivWithinAt
  have hbound (x : ℝ) (hx : x ∈ Ico 0 a) : ‖f' x‖ ≤ q*(r^2)^(-q-1) := by
    have hp : 0 < r^2+x := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) hx.1
    have hb := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr)
      (show r^2 ≤ r^2+x by linarith [hx.1]) (show -q-1 ≤ 0 by linarith)
    simpa [f', abs_mul,abs_of_pos hq,abs_of_pos (Real.rpow_pos_of_pos hp (-q-1))] using
      mul_le_mul_of_nonneg_left hb hq.le
  simpa [f] using norm_image_sub_le_of_norm_deriv_le_segment' hder hbound a (right_mem_Icc.mpr ha)

private theorem radial_power {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (p : ℝ) :
    HasDerivAt (fun x : ℝ => (x^2+a)^p) (p*(r^2+a)^(p-1)*(2*r)) r := by
  have h0 : HasDerivAt (fun x : ℝ => x*x+a) (1*r+r*1) r :=
    ((hasDerivAt_id r).mul (hasDerivAt_id r)).add_const a
  have h1 : HasDerivAt (fun x : ℝ => x^2+a) (2*r) r := by
    simpa only [pow_two,two_mul,one_mul,mul_one] using h0
  apply (h1.rpow_const (p:=p) (Or.inl (show r^2+a ≠ 0 by positivity))).congr_deriv
  ring

private theorem cap {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (n : ℕ) :
    (r^2+a)^(-((n:ℝ)/2)) ≤ (r^n)⁻¹ := by
  rw [← square_half_power hr n]
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) (by linarith) (neg_nonpos.mpr (by positivity))

private theorem core_diff {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    |core a r - core 0 r| ≤ (1/2)*(r^3)⁻¹*a := by
  have h := parameter_difference hr ha (show 0 < (1/2 : ℝ) by norm_num)
  rw [show -(1/2 : ℝ)-1 = -((3:ℝ)/2) by norm_num] at h
  rw [show (r^2)^(-((3:ℝ)/2)) = (r^3)⁻¹ from square_half_power hr 3] at h
  simpa [core] using h

/-- Ordinary spatial and remaining-time derivatives of the exact far profile. -/
theorem tail_spatial_derivative {τ r : ℝ} (hr : 0 < r) :
    HasDerivAt (tail τ)
      (-τ*r*((r^2+τ^4)^(-(3/2):ℝ) - (r^2)^(-(3/2):ℝ))) r := by
  apply (((radial_power hr (show 0 ≤ τ^4 by positivity) (-(1/2))).sub
    (radial_power hr (show 0 ≤ (0:ℝ) by rfl) (-(1/2)))).const_mul τ).congr_deriv
  rw [show -(1/2 : ℝ)-1 = -(3/2 : ℝ) by norm_num,add_zero]
  ring

theorem tail_time_derivative {τ r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun σ => tail σ r)
      (core (τ^4) r-core 0 r - 2*τ^4*(r^2+τ^4)^(-(3/2) : ℝ)) τ := by
  have h0 : HasDerivAt (fun σ : ℝ => r^2+σ^4) (4*τ^3) τ := by
    have hw := ((hasDerivAt_pow 4 τ).const_add (r^2))
    simpa using hw
  have h1 := h0.rpow_const (p:=-(1/2)) (Or.inl (show r^2+τ^4 ≠ 0 by positivity))
  apply ((hasDerivAt_id τ).mul (h1.sub_const (core 0 r))).congr_deriv
  rw [show -(1/2 : ℝ)-1 = -(3/2 : ℝ) by norm_num]
  unfold core
  simp only [id_eq,one_mul]
  ring

theorem tail_lap {τ r : ℝ} (hr : 0 < r) :
    radialLap (tail τ) r = -3*τ^5*(r^2+τ^4)^(-(5/2) : ℝ) := by
  have h := realField_lap (fun _ => 0) τ hr (fun _ _ => differentiableAt_const _) (by simp)
  have he : realField (fun _ => 0) τ = tail τ := by
    funext x
    simp [realField,tail]
  rw [he] at h
  have hz : radialLap (fun _ => 0) r = 0 := by simp [radialLap]
  rw [h,hz]
  ring

/-- Sharp Coulomb gain on the whole exterior for all positive radii. No
spatial cutoff or spatial boundedness has been inserted. -/
theorem tail_jet_bounds {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 < r) :
    |tail τ r| ≤ τ^5/(2*r^3) ∧
    |deriv (tail τ) r| ≤ 3*τ^5/(2*r^4) ∧
    |deriv (fun σ => tail σ r) τ| ≤ 5*τ^4/(2*r^3) ∧
    |radialLap (tail τ) r| ≤ 3*τ^5/r^5 := by
  have ha : 0 ≤ τ^4 := by positivity
  have hd := core_diff hr ha
  have h3 := cap hr ha 3
  have h5 := cap hr ha 5
  norm_num only [Nat.cast_ofNat] at h3 h5
  have he3 : 0 < (r^2+τ^4)^(-(3/2):ℝ) := by positivity
  have he5 : 0 < (r^2+τ^4)^(-(5/2):ℝ) := by positivity
  constructor
  · rw [tail,abs_mul,abs_of_nonneg hτ]
    calc
      _ ≤ τ*((1/2)*(r^3)⁻¹*τ^4) := mul_le_mul_of_nonneg_left hd hτ
      _ = _ := by field_simp
  constructor
  · rw [(tail_spatial_derivative (τ:=τ) hr).deriv, abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ, abs_of_pos hr]
    have h := parameter_difference hr ha (by norm_num : (0:ℝ) < 3/2)
    rw [show -(3/2 : ℝ)-1 = -((5:ℝ)/2) by norm_num] at h
    rw [show (r^2)^(-((5:ℝ)/2)) = (r^5)⁻¹ from square_half_power hr 5] at h
    calc
      _ ≤ (τ*r)*((3/2)*(r^5)⁻¹*τ^4) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  constructor
  · rw [(tail_time_derivative (τ:=τ) hr).deriv]
    calc
      _ ≤ |core (τ^4) r-core 0 r| + |2*τ^4*(r^2+τ^4)^(-(3/2):ℝ)| := abs_sub _ _
      _ ≤ (1/2)*(r^3)⁻¹*τ^4 + 2*τ^4*(r^3)⁻¹ := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 2*τ^4*(r^2+τ^4)^(-(3/2):ℝ))]
        exact add_le_add hd (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = _ := by field_simp; ring
  · rw [tail_lap hr]
    calc
      _ = 3*τ^5*(r^2+τ^4)^(-(5/2):ℝ) := by
        have hn : -3*τ^5*(r^2+τ^4)^(-(5/2):ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) he5.le
        rw [abs_of_nonpos hn]; ring
      _ ≤ 3*τ^5*(r^5)⁻¹ := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by rw [div_eq_mul_inv]


/-- The spatial derivatives of the two leading fields in the residual also
retain the cancellations in the explicit, unbounded exterior. -/
theorem tail_residual_derivative_bounds {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 < r) :
    |deriv (fun x => deriv (fun σ => tail σ x) τ) r| ≤ 15*τ^4/(2*r^4) ∧
    |deriv (radialLap (tail τ)) r| ≤ 15*τ^5/r^6 := by
  have ha : 0 ≤ τ^4 := by positivity
  have he : (fun x => deriv (fun σ => tail σ x) τ) =ᶠ[𝓝 r]
      fun x => core (τ^4) x-core 0 x - 2*τ^4*(x^2+τ^4)^(-(3/2):ℝ) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (tail_time_derivative (τ:=τ) hx).deriv
  have hd := ((radial_power hr ha (-(1/2))).sub
      (radial_power hr (show 0 ≤ (0:ℝ) by rfl) (-(1/2)))).sub
      ((radial_power hr ha (-(3/2))).const_mul (2*τ^4))
  have hslope : deriv (fun x => deriv (fun σ => tail σ x) τ) r =
      -r*((r^2+τ^4)^(-(3/2):ℝ)-(r^2)^(-(3/2):ℝ))+
      6*τ^4*r*(r^2+τ^4)^(-(5/2):ℝ) := by
    rw [he.deriv_eq, show deriv (fun x => core (τ^4) x-core 0 x -
      2*τ^4*(x^2+τ^4)^(-(3/2):ℝ)) r = _ from hd.deriv]
    rw [add_zero,show -(3/2:ℝ)-1 = -(5/2:ℝ) by norm_num,
      show -(1/2:ℝ)-1 = -(3/2:ℝ) by norm_num]
    ring
  have hel : radialLap (tail τ) =ᶠ[𝓝 r] fun x => -3*τ^5*(x^2+τ^4)^(-(5/2):ℝ) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using tail_lap (τ:=τ) hx
  have dl : deriv (radialLap (tail τ)) r = 15*τ^5*r*(r^2+τ^4)^(-(7/2):ℝ) := by
    rw [hel.deriv_eq,((radial_power hr ha (-(5/2))).const_mul (-3*τ^5)).deriv,
      show -(5/2:ℝ)-1=-(7/2:ℝ) by norm_num]
    ring
  have hdiff := parameter_difference hr ha (by norm_num : (0:ℝ) < 3/2)
  rw [show -(3/2 : ℝ)-1 = -((5:ℝ)/2) by norm_num,
    show (r^2)^(-((5:ℝ)/2)) = (r^5)⁻¹ from square_half_power hr 5] at hdiff
  have h5 := cap hr ha 5
  have h7 := cap hr ha 7
  norm_num only [Nat.cast_ofNat] at h5 h7
  constructor
  · rw [hslope]
    calc
      _ ≤ |-r*((r^2+τ^4)^(-(3/2):ℝ)-(r^2)^(-(3/2):ℝ))| +
          |6*τ^4*r*(r^2+τ^4)^(-(5/2):ℝ)| := abs_add_le _ _
      _ ≤ r*((3/2)*(r^5)⁻¹*τ^4)+6*τ^4*r*(r^5)⁻¹ := by
        rw [abs_mul,abs_neg,abs_of_pos hr,abs_of_nonneg (by positivity :
          0 ≤ 6*τ^4*r*(r^2+τ^4)^(-(5/2):ℝ))]
        exact add_le_add (mul_le_mul_of_nonneg_left hdiff hr.le)
          (mul_le_mul_of_nonneg_left h5 (by positivity))
      _ = _ := by field_simp; ring
  · rw [dl,abs_of_nonneg (by positivity)]
    calc
      _ ≤ 15*τ^5*r*(r^7)⁻¹ := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by field_simp

#print axioms tail_residual_derivative_bounds

#print axioms tail_jet_bounds
end HBL.TypeIIDynamicSelection.CoulombTailPhysical
