import HBL.TypeIIDynamicSelection.RadiativeGroundWindows

/-! A common time interval cannot follow from energy proximity to the
terminal-scale bubble frozen throughout each orbit. Its admissible duration
is at most a constant times the square root of the terminal width. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.FrozenGroundDuration
open TerminalMassRigidity QuadraticWeakLimit QuadraticCriticalDilation QuadraticBubbleCoordinate
open DynamicMassRadius FirstMassRadius LocalMassClock RadiativeGroundOrbits
open FixedExteriorTest GroundCoreApproximants

theorem mass_radius_at_frozen_width {l R K ε : ℝ} (hl : 0<l) (hr : 0<R) (hR : R≤2)
    (hK : 0<K) (q : RayL2) (near : ‖q-(ground (inv_pos.mpr hl)+radiation)‖≤ε)
    (mass : K*R^2≤∫ x in (0:ℝ)..R, ‖energyPrimitive q x‖^2) :
    (√K-ε)*√R≤√l := by
  let G := ground (inv_pos.mpr hl)
  have ep : 0≤ε := (norm_nonneg _).trans near
  let B := √R*ε+√l
  have bp : 0≤B := by dsimp [B]; positivity
  have point (x : ℝ) (hx : x∈Icc (0:ℝ) R) : ‖energyPrimitive q x‖ ≤ B := by
    rcases eq_or_lt_of_le hx.1 with e|xp
    · subst x
      simpa [energyPrimitive] using bp
    have bg : energyPrimitive radiation x=0 := by
      rw [radiation,primitive_real_test exterior_test xp.le,exterior_zero (hx.2.trans hR),Complex.ofReal_zero]
    have eq : energyPrimitive q x=energyPrimitive (q-(G+radiation)) x+energyPrimitive G x := by
      rw [primitive_sub,primitive_add,bg]
      abel
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add
      ((primitive_estimate _ _).trans (mul_le_mul (Real.sqrt_le_sqrt hx.2) near
        (norm_nonneg _) (Real.sqrt_nonneg _))) (core_bound hl xp))
  have bd := intervalIntegral.integral_mono_on (μ:=volume) hr.le
    (((continuous_primitive q).norm.pow 2).intervalIntegrable 0 R)
    (g:=fun _ : ℝ => B^2) intervalIntegrable_const (fun x hx => (sq_le_sq₀ (norm_nonneg _) bp).2 (point x hx))
  have bound : K*R^2≤R*B^2 := by
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using mass.trans bd
  have iden : K*R*R=K*R^2 := by ring
  have red : K*R≤B^2 := (mul_le_mul_iff_left₀ hr).mp (by
    rw [iden,mul_comm (B^2)]
    exact bound)
  have root : √K*√R ≤ B := by
    apply (sq_le_sq₀ (by positivity) bp).mp
    simpa only [mul_pow,Real.sq_sqrt hK.le,Real.sq_sqrt hr.le] using red
  linarith only [show √K*√R≤√R*ε+√l from root,show (√K-ε)*√R=√K*√R-√R*ε by ring]

theorem window_le_sqrt_width {l K ε T a d B c C : ℝ} {A : ℝ→RayL2} {e : ℝ→ℝ→ℂ}
    (hl : 0<l) (hK : 0<K) (eps : ε≤√K/2) (hc : 1/2≤c) (hC : C≤2)
    (narrow : √l≤1/4) (gap : 16*√l<√K)
    (clock : clockOn (fun t => energyPrimitive (A t)) e K T l c C a d B)
    (near : ∀ t∈Icc a T, ‖A t-(ground (inv_pos.mpr hl)+radiation)‖≤ε) :
    T-a≤4*√l/√K := by
  let h := min (T-a) (1/4:ℝ)
  have hp : 0<h := lt_min (sub_pos.mpr clock.1) (by norm_num)
  have h₁ : h≤T-a := min_le_left _ _
  have h₂ : h≤1/4 := min_le_right _ _
  let t := T-h
  have ht : t∈Icc a T := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have htime : t<T := sub_lt_self T hp
  let R := firstRoot (defect (fun t => energyPrimitive (A t)) K) d B t
  obtain ⟨_,hd,_,_,last,_,levels,speed⟩ := clock
  obtain ⟨_,_,inside,mass,_⟩ := levels t ht
  have hr : 0<R := hd.trans inside.1
  have sp := speed t T ht.1 htime le_rfl
  rw [last,show T-t=h from sub_sub_cancel _ _] at sp
  have lo : √l+h/2≤√R := by linarith only [sp.1,mul_le_mul_of_nonneg_right hc hp.le]
  have hi : √R≤√l+2*h := by linarith only [sp.2,mul_le_mul_of_nonneg_right hC hp.le]
  have rootcap : √R≤1 := by linarith only [hi,h₂,narrow]
  have cap : R≤2 := by nlinarith only [Real.sq_sqrt hr.le,(sq_le_sq₀ (Real.sqrt_nonneg R) zero_le_one).2 rootcap]
  have bd := mass_radius_at_frozen_width hl hr cap hK (A t) (near t ht) mass.ge
  have mulBound : √K*√R≤2*√l := by
    nlinarith only [bd,mul_le_mul_of_nonneg_right eps (Real.sqrt_nonneg R)]
  have kp := Real.sqrt_pos.mpr hK
  have dur : h≤4*√l/√K := by
    apply (le_div_iff₀ kp).2
    nlinarith only [mulBound,mul_le_mul_of_nonneg_left lo kp.le,
      mul_nonneg kp.le (Real.sqrt_nonneg l)]
  have short : 4*√l/√K < 1/4 := (div_lt_iff₀ kp).2 (by linarith only [gap])
  have actual : T-a≤1/4 := by
    by_contra! tooLong
    have eq : h=1/4 := min_eq_right tooLong.le
    linarith only [dur,short,eq]
  simpa only [h,min_eq_left actual] using dur

/-- Every choice of windows with vanishing error about the terminal-scale
bubble and fixed exterior mode has vanishing physical length. -/
theorem all_frozen_durations_vanish {K : ℝ} (hK : 0<K)
    {l ε τ a d B : ℕ→ℝ} (hl : ∀ n, 0<l n) (shrink : Tendsto l atTop (𝓝 0))
    (accurate : Tendsto ε atTop (𝓝 0))
    (A : ℕ→ℝ→RayL2) (e : ℕ→ℝ→ℝ→ℂ)
    (windows : ∀ᶠ n in atTop,
      clockOn (fun t => energyPrimitive (A n t)) (e n) K (τ n) (l n) (1-ε n) (1+ε n) (a n) (d n) (B n) ∧
      ∀ t∈Icc (a n) (τ n), ‖A n t-(ground (inv_pos.mpr (hl n))+radiation)‖≤ε n) :
    Tendsto (fun n => τ n-a n) atTop (𝓝 0) := by
  have sr : Tendsto (fun n => √(l n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using shrink.sqrt
  have kp := Real.sqrt_pos.mpr hK
  apply squeeze_zero' (windows.mono fun _ w => (sub_pos.mpr w.1.1).le)
  · filter_upwards [windows,accurate.eventually_lt_const (half_pos kp),
      accurate.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
      sr.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
      sr.eventually_lt_const (show 0<√K/16 by positivity)] with n row he hs small gap
    exact window_le_sqrt_width (hl n) hK he.le (by linarith) (by linarith)
      small.le (by linarith) row.1 row.2
  · simpa only [mul_zero,zero_div] using (sr.const_mul 4).div_const (√K)

#print axioms all_frozen_durations_vanish
#print axioms mass_radius_at_frozen_width
#print axioms window_le_sqrt_width
end HBL.TypeIIDynamicSelection.FrozenGroundDuration
