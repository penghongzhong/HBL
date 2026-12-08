import HBL.TypeIIDynamicSelection.QuadraticGalerkinGroundCutoff
import HBL.TypeIIDynamicSelection.QuadraticGalerkinSequence

/-! Each freely specified preterminal scale is realized by a true Galerkin
orbit. The central and exterior measurements persist on an open time
neighborhood that may depend on the level. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinTerminalOrbit
open HBL.Modulation TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit
open QuadraticBubbleCoordinate QuadraticCriticalDilation QuadraticWeakTube
open QuadraticGalerkinFlow QuadraticGalerkinHierarchy QuadraticGalerkinSequence QuadraticGalerkinGroundCutoff

theorem tube_of_near_ground {l η : ℝ} (hl : 0<l) {q : RayL2} (h : ‖q-ground hl‖≤η) :
    bubbleTube q l η := by
  refine ⟨1,q-ground hl,norm_one,h,?_⟩
  intro r hr
  rw [one_mul,primitive_sub,ground_primitive hl hr]
  abel

private def amplitude (l r : ℝ) := bubbleMassField l r/Real.sqrt r

private theorem amplitude_sq {l r : ℝ} (hl : 0<l) (hr : 0<r) :
    0≤amplitude l r ∧ amplitude l r^2*(1+(l*r)^2)=l*r := by
  unfold amplitude bubbleMassField bubble
  constructor
  · positivity
  · rw [div_pow,mul_pow,mul_pow,inv_pow,Real.sq_sqrt hl.le,Real.sq_sqrt hr.le,Real.sq_sqrt (by positivity)]
    field_simp

theorem probe_stability {l : ℝ} (hl : 0<l) (q : RayL2) {r : ℝ} (hr : 0<r) :
    |probe (energyPrimitive q) r-bubbleMassField l r/Real.sqrt r|≤‖q-ground hl‖ := by
  have hW : 0≤bubbleMassField l r := by unfold bubbleMassField bubble; positivity
  have h := abs_norm_sub_norm_le (energyPrimitive q r) (energyPrimitive (ground hl) r)
  rw [←primitive_sub] at h
  rw [ground_primitive hl hr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hW] at h
  rw [probe,←sub_div,abs_div,abs_of_pos (Real.sqrt_pos.mpr hr),div_le_iff₀ (Real.sqrt_pos.mpr hr),mul_comm]
  exact h.trans (primitive_estimate _ _)

theorem detection_near_ground {q : RayL2} {l d : ℝ} (hl : 0<l)
    (hq : ‖q-ground hl‖≤1/64) (lo : 1/2≤l*d) (hi : l*d≤2) :
    1/2≤probe (energyPrimitive q) d ∧ ∀ r : ℝ, 0<r →
      (r<(1/16)*d ∨ 16*d<r) → probe (energyPrimitive q) r≤3/8 := by
  have hd : 0<d := pos_of_mul_pos_right (by linarith : 0<l*d) hl.le
  constructor
  · obtain ⟨a,e⟩ := amplitude_sq hl hd
    have core : (3/5:ℝ)≤amplitude l d := by
      by_contra! small
      have sq : amplitude l d^2<(3/5:ℝ)^2 := by nlinarith [mul_pos (sub_pos.mpr small) (show 0<3/5+amplitude l d by linarith)]
      have m := mul_lt_mul_of_pos_right sq (by positivity : 0<1+(l*d)^2)
      nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    have h := (abs_le.mp ((probe_stability hl q hd).trans hq)).1
    dsimp [amplitude] at core
    linarith
  · intro r hr ext
    obtain ⟨a,e⟩ := amplitude_sq hl hr
    have outer : amplitude l r≤23/64 := by
      by_contra! big
      have sq : (1/8:ℝ)<amplitude l r^2 := by
        nlinarith [mul_pos (sub_pos.mpr big) (show 0<23/64+amplitude l r by linarith)]
      have prod := mul_lt_mul_of_pos_right sq (by positivity : 0<1+(l*r)^2)
      rcases ext with left|right
      · have small := mul_lt_mul_of_pos_left left hl
        nlinarith [sq_nonneg (l*r)]
      · have large := mul_lt_mul_of_pos_left right hl
        have eight : 8<l*r := by linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr eight.le) (mul_pos hl hr).le]
    have h := (abs_le.mp ((probe_stability hl q hr).trans hq)).2
    dsimp [amplitude] at outer
    linarith

/-- The neighborhoods in this conclusion are genuine open neighborhoods of
the finite endpoints. Every required terminal accuracy is allowed. -/
theorem terminal_orbits {d : ℝ → ℝ} (hd : Continuous d) (τ ε : ℕ → ℝ)
    (hp : ∀ n, 0<d (τ n)) (he : ∀ n, 0<ε n) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ z : ∀ n, Fin (count (m n)) → ℂ, ∀ n : ℕ,
      ‖orbit (m n) (τ n) (z n) (τ n)-ground (inv_pos.mpr (hp n))‖<ε n ∧
      bubbleTube (orbit (m n) (τ n) (z n) (τ n)) (d (τ n))⁻¹ (ε n) ∧
      ∀ᶠ t in 𝓝 (τ n),
        1/2≤probe (energyPrimitive (orbit (m n) (τ n) (z n) t)) (d t) ∧
        ∀ r : ℝ, 0<r → (r<(1/16)*d t ∨ 16*d t<r) →
          probe (energyPrimitive (orbit (m n) (τ n) (z n) t)) r≤3/8 := by
  let l (n : ℕ) := (d (τ n))⁻¹
  have hl (n : ℕ) : 0<l n := inv_pos.mpr (hp n)
  have select (n : ℕ) := eventually_atTop.mp
    (eventually_approximate_ground (hl n) (lt_min (he n) (by norm_num : (0:ℝ)<1/128)))
  choose K hK using select
  let m : ℕ → ℕ := Nat.rec (K 0) (fun n a => max (a+1) (K (n+1)))
  have hm : StrictMono m := strictMono_nat_of_lt_succ (fun n => (Nat.lt_succ_self (m n)).trans_le (le_max_left _ _))
  have hkm (n : ℕ) : K n≤m n := by
    cases n with
    | zero => rfl
    | succ n => exact le_max_right _ _
  choose z hz using fun n => hK n (m n) (hkm n)
  refine ⟨m,hm,z,?_⟩
  intro n
  let U := orbit (m n) (τ n) (z n)
  have start : ‖U (τ n)-ground (hl n)‖ < min (ε n) (1/128) := by
    rw [show U (τ n)=_ from orbit_start _ _ _]
    exact hz n
  have near : ∀ᶠ t in 𝓝 (τ n), ‖U t-ground (hl n)‖<1/64 := by
    apply (((orbit_continuous _ _ _).sub continuous_const).norm.continuousAt).eventually_lt_const
    exact (start.trans_le (min_le_right _ _)).trans (by norm_num)
  have lc : Continuous (fun t => l n*d t) := continuous_const.mul hd
  have center : l n*d (τ n)=1 := inv_mul_cancel₀ (hp n).ne'
  have lo : (1/2:ℝ)<l n*d (τ n) := by rw [center]; norm_num
  have hi : l n*d (τ n)<2 := by rw [center]; norm_num
  have close := start.trans_le (min_le_left _ _)
  refine ⟨close,tube_of_near_ground (hl n) close.le,?_⟩
  filter_upwards [near,lc.continuousAt.eventually_const_lt lo,lc.continuousAt.eventually_lt_const hi] with t ht low high
  exact detection_near_ground (hl n) ht.le low.le high.le

#print axioms detection_near_ground
#print axioms terminal_orbits
end HBL.TypeIIDynamicSelection.QuadraticGalerkinTerminalOrbit
