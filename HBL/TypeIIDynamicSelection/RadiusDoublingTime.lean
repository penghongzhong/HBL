import HBL.TypeIIDynamicSelection.LocalMassClock

/-! Traveling from terminal radius l to 2l takes order sqrt l in physical
time, and order l^(-3/2) when measured in terminal Schrödinger units. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.RadiusDoublingTime
open LocalMassClock FirstMassRadius

theorem doubling_window {F e : ℝ→ℝ→ℂ} {K T l c C a d B s : ℝ}
    (clock : clockOn F e K T l c C a d B) (hc : 0<c) (hC : 0<C)
    (hs : s∈Ico a T) (hit : firstRoot (defect F K) d B s=2*l) :
    (√2-1)*√l/C ≤ T-s ∧ T-s ≤ (√2-1)*√l/c ∧
    (√2-1)/C*((√l)^3)⁻¹ ≤ (T-s)/l^2 := by
  obtain ⟨_,hd,hdl,_,endpt,_,_,estimate⟩ := clock
  have hl := hd.trans hdl
  obtain ⟨lo,hi⟩ := estimate s T hs.1 hs.2 le_rfl
  rw [endpt,hit,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at lo hi
  have lower : (√2-1)*√l/C ≤ T-s := (div_le_iff₀ hC).mpr (by linarith only [hi])
  refine ⟨lower,(le_div_iff₀ hc).mpr (by linarith only [lo]),?_⟩
  have factor : (√2-1)/C*((√l)^3)⁻¹=((√2-1)*√l/C)/l^2 := by
    have algebra (x : ℝ) (hx : 0<x) : (√2-1)/C*(x^3)⁻¹=((√2-1)*x/C)/(x^2)^2 := by
      field_simp [hx.ne',hC.ne']
    simpa only [Real.sq_sqrt hl.le] using algebra (√l) (Real.sqrt_pos.mpr hl)
  rw [factor]
  exact div_le_div_of_nonneg_right lower (sq_nonneg _)

/-- A window of length at most A l² cannot reach double the terminal
radius once A C l^(3/2) is smaller than the explicit gap sqrt 2 - 1. -/
theorem no_doubling_on_short_window {F e : ℝ→ℝ→ℂ} {K T l c C a d B s A : ℝ}
    (clock : clockOn F e K T l c C a d B) (hc : 0<c) (hC : 0<C)
    (hs : s∈Ico a T) (short : T-s ≤ A*l^2) (small : A*C*(√l)^3 < √2-1) :
    firstRoot (defect F K) d B s≠2*l := by
  intro hit
  have hl := clock.2.1.trans clock.2.2.1
  have h := (div_le_iff₀ hC).mp ((doubling_window clock hc hC hs hit).1.trans short)
  have q := mul_lt_mul_of_pos_right small (Real.sqrt_pos.mpr hl)
  rw [show A*C*(√l)^3*√l=A*l^2*C from by
    rw [←Real.sq_sqrt hl.le]; simp only [Real.sqrt_sq (Real.sqrt_nonneg l)]; ring] at q
  exact (not_lt_of_ge h) q

/-- If time is instead rescaled by the moving radius, throughout the doubling
window the dynamic clock is at least one fourth of the fixed-unit duration. -/
theorem doubling_rescaled_time {F e : ℝ→ℝ→ℂ} {K T l c C a d B s : ℝ}
    (clock : clockOn F e K T l c C a d B) (hc : 0<c) (hC : 0<C)
    (hs : s∈Ico a T) (hit : firstRoot (defect F K) d B s=2*l) :
    (√2-1)/(4*C)*((√l)^3)⁻¹ ≤
      ∫ t in s..T, ((firstRoot (defect F K) d B t)^2)⁻¹ := by
  let R := firstRoot (defect F K) d B
  have duration := (doubling_window clock hc hC hs hit).2.2
  obtain ⟨_,hd,hdl,_,_,cont,pts,estimate⟩ := clock
  have hl := hd.trans hdl
  have inc : Icc s T ⊆ Icc a T := Icc_subset_Icc_left hs.1
  have pos {t : ℝ} (ht : t∈Icc s T) : 0<R t := hd.trans (pts t (inc ht)).2.2.1.1
  have bound {t : ℝ} (ht : t∈Icc s T) : R t≤2*l := by
    rcases ht.1.eq_or_lt with et|et
    · rw [←et]; exact hit.le
    · have h := (estimate s t hs.1 et ht.2).1
      change √(R t)+c*(t-s)≤√(R s) at h
      rw [show R s=2*l from hit] at h
      have b : √(R t)≤√(2*l) := by linarith only [h,mul_nonneg hc.le (sub_nonneg.mpr et.le)]
      exact (Real.sqrt_le_sqrt_iff (by positivity : 0≤2*l)).mp b
  have integ : IntervalIntegrable (fun t => ((R t)^2)⁻¹) volume s T :=
    (((cont.mono inc).pow 2).inv₀ (fun t ht => (sq_pos_of_pos (pos ht)).ne')).intervalIntegrable_of_Icc hs.2.le
  calc
    _ = ((√2-1)/C*((√l)^3)⁻¹)/4 := by ring
    _ ≤ ((T-s)/l^2)/4 := div_le_div_of_nonneg_right duration (by norm_num)
    _ = ∫ _t in s..T, ((2*l)^2)⁻¹ := by
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_pow,mul_inv_rev]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on hs.2.le (intervalIntegrable_const (c:=((2*l)^2)⁻¹)) integ
      (fun t ht => inv_anti₀ (sq_pos_of_pos (pos ht)) (pow_le_pow_left₀ (pos ht).le (bound ht) 2))

#print axioms doubling_rescaled_time
#print axioms doubling_window
#print axioms no_doubling_on_short_window
end HBL.TypeIIDynamicSelection.RadiusDoublingTime
