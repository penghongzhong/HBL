import HBL.TypeIIDynamicSelection.QuadraticTypeIIGoal
import HBL.TypeIIDynamicSelection.QuadraticWeakLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Spatial control of the actual positive-ray representative from its energy
and its physical endpoint gradient norm. -/
noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology
namespace HBL.TypeIIDynamicSelection.QuadraticRadialMorrey
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticWeakLimit

private def grad (q : RayL2) (r : ℝ) : ℂ := (q r - rayField q r)/(r:ℂ)

private theorem gradient_meas (q : RayL2) : Measurable (grad q) := by
  have hq := (Lp.stronglyMeasurable q).measurable
  have hc := (continuous_primitive q).measurable
  unfold grad rayField
  fun_prop

private theorem segment_control (q : RayL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖rayField q b-rayField q a‖ₑ ≤ ∫⁻ r in Ioc a b, ‖grad q r‖ₑ := by
  obtain ⟨L,hL,hval⟩ := exists_dual_vector'' ℝ (rayField q b - rayField q a)
  let f (t : ℝ) := L (q t)
  let F (t : ℝ) := ∫ y in (0:ℝ)..t, f y
  have hq (r t : ℝ) : IntervalIntegrable (fun y => q y) volume r t :=
    (((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hf (r t : ℝ) : IntervalIntegrable f volume r t :=
    ⟨L.integrable_comp (hq r t).1,L.integrable_comp (hq r t).2⟩
  have hF (t : ℝ) (ht : 0 < t) : F t = L (energyPrimitive q t) := by
    change (∫ y in (0:ℝ)..t, f y) = _
    rw [show (∫ y in (0:ℝ)..t, f y) = L (∫ y in (0:ℝ)..t, q y) from L.intervalIntegral_comp_comm (hq _ _),
      intervalIntegral.integral_of_le ht.le,energyPrimitive]
  have hFb : AbsolutelyContinuousOnInterval F 0 b :=
    (hf 0 b).absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)
  have hFa : AbsolutelyContinuousOnInterval F a b := hFb.mono (by
    rw [uIcc_of_le hab,uIcc_of_le (ha.le.trans hab)]
    exact Icc_subset_Icc_left ha.le)
  let C : ℝ≥0 := ⟨(a^2)⁻¹,by positivity⟩
  have hInv : LipschitzOnWith C (fun r : ℝ => r⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun r : ℝ => -(r^2)⁻¹)
    · exact fun x hx => (hasDerivAt_inv (ha.trans_le hx.1).ne').hasDerivWithinAt
    · intro x hx
      change ‖-(x^2)⁻¹‖ ≤ (a^2)⁻¹
      rw [norm_neg,Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hx.1 2)
  let G := fun r : ℝ => F r * r⁻¹
  have hG : AbsolutelyContinuousOnInterval G a b := hFa.mul hInv.absolutelyContinuousOnInterval
  have hscale (v : ℂ) (r : ℝ) : L (v/(r:ℂ)) = (L v)*r⁻¹ := by
    rw [show v/(r:ℂ) = r⁻¹ • v by simp [Complex.real_smul,div_eq_mul_inv,mul_comm],map_smul,smul_eq_mul,mul_comm]
  have hGr (r : ℝ) (hr : 0 < r) : G r = L (rayField q r) := by
    change F r * r⁻¹ = _
    rw [hF r hr,rayField,hscale]
  have hd : (∫ r in a..b, deriv G r) = ∫ r in a..b, L (grad q r) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hf 0 b).ae_hasDerivAt_integral] with r hr hmem
    rw [uIoc_of_le hab] at hmem
    have hp : 0 < r := ha.trans hmem.1
    have hh : HasDerivAt F (f r) r := hr (by rw [uIcc_of_le (ha.le.trans hab)]; exact ⟨hp.le,hmem.2⟩) 0 (by simp)
    rw [show deriv G r = f r * r⁻¹ + F r * (-(r^2)⁻¹) from (hh.mul (hasDerivAt_inv hp.ne')).deriv]
    rw [grad,hscale,map_sub,rayField,hscale,hF r hp]
    dsimp [f]
    ring
  calc
    _ = ‖L (rayField q b - rayField q a)‖ₑ := by rw [hval]; simp
    _ = ‖∫ r in Ioc a b, L (grad q r)‖ₑ := by
      rw [← intervalIntegral.integral_of_le hab,← hd,hG.integral_deriv_eq_sub,
        hGr b (ha.trans_le hab),hGr a ha,map_sub]
    _ ≤ ∫⁻ r in Ioc a b, ‖L (grad q r)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ _ := by
      apply lintegral_mono
      intro r
      change ‖L (grad q r)‖ₑ ≤ ‖grad q r‖ₑ
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((L.le_opNorm _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg (grad q r))))

private theorem invweight (b : ℝ) (hb : 0 < b) :
    (∫⁻ y in Ioc (0:ℝ) b, (ENNReal.ofReal y)^(-(2/5):ℝ)) =
      ENNReal.ofReal ((5/3:ℝ)*b^(3/5 : ℝ)) := by
  have hi : IntervalIntegrable (fun y : ℝ => y^(-(2/5):ℝ)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have he : (fun y : ℝ => (ENNReal.ofReal y)^(-(2/5):ℝ)) =ᵐ[volume.restrict (Ioc 0 b)]
      (fun y => ENNReal.ofReal (y^(-(2/5):ℝ))) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=b))] with y hy
    exact ENNReal.ofReal_rpow_of_pos hy.1
  rw [lintegral_congr_ae he,← ofReal_integral_eq_lintegral_ofReal hi.1 (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=b))] with y hy
    exact Real.rpow_nonneg hy.1.le _),← intervalIntegral.integral_of_le hb.le,integral_rpow (Or.inl (by norm_num))]
  apply congrArg ENNReal.ofReal
  norm_num
  ring

private theorem holder_segment (q : RayL2) {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hB : 0 ≤ B)
    (hgrad : radialGradientSixth q ≤ (ENNReal.ofReal B)^6) :
    ‖rayField q b-rayField q a‖ ≤ 2*B*Real.sqrt b := by
  have hb := ha.trans_le hab
  let u := fun y : ℝ => ENNReal.ofReal y
  let f := fun y : ℝ => u y ^ (1/3:ℝ) * ‖grad q y‖ₑ
  let g := fun y : ℝ => u y ^ (-(1/3):ℝ)
  have hu : Measurable u := ENNReal.continuous_ofReal.measurable
  have hf : Measurable f := (hu.pow_const _).mul (gradient_meas q).enorm
  have hg : Measurable g := hu.pow_const _
  have hpq : (6:ℝ).HolderConjugate (6/5) := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hfg : ∀ᵐ y ∂volume.restrict (Ioc a b), ‖grad q y‖ₑ = (f*g) y := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=a) (b:=b))] with y hy
    have hpos : u y ≠ 0 := (ENNReal.ofReal_pos.mpr (ha.trans hy.1)).ne'
    calc
      _ = (u y ^ (1/3:ℝ) * u y ^ (-(1/3):ℝ)) * ‖grad q y‖ₑ := by
        rw [← ENNReal.rpow_add _ _ hpos ENNReal.ofReal_ne_top,add_neg_cancel,ENNReal.rpow_zero,one_mul]
      _ = _ := by dsimp [f,g]; ac_rfl
  have hleft : (∫⁻ y in Ioc a b, f y ^ (6:ℝ)) ≤ (ENNReal.ofReal B)^6 := by
    apply le_trans _ hgrad
    unfold radialGradientSixth
    calc
      _ = ∫⁻ y in Ioc a b, ENNReal.ofReal (y^2)*‖grad q y‖ₑ^6 := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=a) (b:=b))] with y hy
        dsimp only [f,u]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6),← ENNReal.rpow_mul]
        norm_num [← ENNReal.ofReal_pow (ha.trans hy.1).le]
      _ ≤ _ := lintegral_mono_set (fun _ h => ha.trans h.1)
  have hright : (∫⁻ y in Ioc a b, g y ^ (6/5:ℝ)) ≤ ENNReal.ofReal ((5/3:ℝ)*b^(3/5:ℝ)) := by
    rw [← invweight b hb]
    calc
      _ = ∫⁻ y in Ioc a b, (ENNReal.ofReal y)^(-(2/5):ℝ) := by
        apply lintegral_congr
        intro y
        dsimp [g,u]
        rw [← ENNReal.rpow_mul]
        norm_num
      _ ≤ _ := lintegral_mono_set (show Ioc a b ⊆ Ioc 0 b from fun _ h => ⟨ha.trans h.1,h.2⟩)
  have hC : ‖rayField q b-rayField q a‖ₑ ≤ ENNReal.ofReal (2*B*Real.sqrt b) := by
    calc
      _ ≤ ∫⁻ y in Ioc a b, (f*g) y := (segment_control q ha hab).trans_eq (lintegral_congr_ae hfg)
      _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hf.aemeasurable hg.aemeasurable
      _ ≤ ((ENNReal.ofReal B)^6)^(1/6:ℝ) * (ENNReal.ofReal ((5/3:ℝ)*b^(3/5:ℝ)))^(1/(6/5):ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hleft (by norm_num)) (ENNReal.rpow_le_rpow hright (by norm_num))
      _ ≤ _ := by
        rw [← ENNReal.rpow_natCast (ENNReal.ofReal B) 6,← ENNReal.rpow_mul,
          show (↑(6:ℕ):ℝ)*(1/6)=1 by norm_num,ENNReal.rpow_one,show (1/(6/5):ℝ)=5/6 by norm_num]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← ENNReal.ofReal_mul hB]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hb.le]
        norm_num
        have hc : (5/3:ℝ)^(5/6:ℝ) ≤ 2 := (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)).trans (by norm_num)
        rw [Real.sqrt_eq_rpow]
        calc
          _ ≤ B * (2*b^(1/2:ℝ)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hc (by positivity)) hB
          _ = _ := by ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa only [ofReal_norm] using hC)

private theorem field_ray_estimate {q : RayL2} {M r : ℝ} (hq : ‖q‖ ≤ M) (hr : 0 < r) :
    ‖rayField q r‖ ≤ M / Real.sqrt r := by
  have hs := Real.sqrt_pos.mpr hr
  have hp := (primitive_estimate q r).trans (mul_le_mul_of_nonneg_left hq hs.le)
  rw [rayField,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
  calc
    _ ≤ (Real.sqrt r*M)/r := div_le_div_of_nonneg_right hp hr.le
    _ = M/Real.sqrt r := by
      apply (div_eq_div_iff hr.ne' hs.ne').2
      calc
        _ = M*(Real.sqrt r)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hr.le]

/-- A slice with radial energy at most M and physical L⁶ gradient seminorm
at most B has a pointwise bound of 3√(MB) at every positive radius. -/
theorem endpoint_field_sup {q : RayL2} {M B : ℝ} (hM : 0 < M) (hB : 0 < B)
    (hq : ‖q‖ ≤ M) (hgrad : radialGradientSixth q ≤ (ENNReal.ofReal B)^6) {r : ℝ} (hr : 0 < r) :
    ‖rayField q r‖ ≤ 3 * Real.sqrt (M*B) := by
  let R := M/B
  have hR : 0 < R := div_pos hM hB
  have h1 : M/Real.sqrt R = Real.sqrt (M*B) := by
    dsimp only [R]
    rw [Real.sqrt_div hM.le,Real.sqrt_mul hM.le]
    field_simp
    nlinarith [Real.sq_sqrt hM.le]
  have h2 : B*Real.sqrt R = Real.sqrt (M*B) := by
    dsimp only [R]
    rw [Real.sqrt_div hM.le,Real.sqrt_mul hM.le]
    field_simp
    nlinarith [Real.sq_sqrt hB.le]
  by_cases h : r ≤ R
  · have hfar := field_ray_estimate hq hR
    rw [h1] at hfar
    have hnear := holder_segment q hr h hB.le hgrad
    rw [norm_sub_rev,mul_assoc,h2] at hnear
    have htri := norm_le_insert' (rayField q r) (rayField q R)
    linarith
  · have hp := field_ray_estimate hq hr
    have hlo := Real.sqrt_le_sqrt (le_of_not_ge h)
    have := div_le_div_of_nonneg_left hM.le (Real.sqrt_pos.mpr hR) hlo
    linarith [h1,Real.sqrt_nonneg (M*B)]

/-- The fourth power of the positive-radius supremum, allowing extended values. -/
def fieldSupFourth (q : RayL2) : ℝ≥0∞ := ⨆ r : Ioi (0:ℝ), ‖rayField q r‖ₑ ^ 4

/-- Endpoint spatial estimate with the exact measured gradient functional. -/
theorem fieldSupFourth_bound {q : RayL2} {M : ℝ} (hM : 0 < M) (hq : ‖q‖ ≤ M) :
    fieldSupFourth q ≤ ENNReal.ofReal (81*M^2) * (radialGradientSixth q)^(1/3:ℝ) := by
  by_cases ht : radialGradientSixth q = ⊤
  · rw [ht,ENNReal.top_rpow_of_pos (by norm_num : (0:ℝ) < 1/3),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (show 0 < 81*M^2 by positivity)).ne']
    exact le_top
  let g := (radialGradientSixth q).toReal
  have hg : 0 ≤ g := ENNReal.toReal_nonneg
  have hge : ENNReal.ofReal g = radialGradientSixth q := ENNReal.ofReal_toReal ht
  apply iSup_le
  intro r
  have hbound (B : ℝ) (hB : 0 < B) (hgB : radialGradientSixth q ≤ (ENNReal.ofReal B)^6) :
      ‖rayField q r‖^4 ≤ 81*M^2*B^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (endpoint_field_sup hM hB hq hgB r.property) 4
    calc
      _ ≤ _ := h
      _ = _ := by
        rw [mul_pow,show (Real.sqrt (M*B))^4 = (M*B)^2 by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]]
        ring
  rw [← hge,ENNReal.ofReal_rpow_of_nonneg hg (by norm_num),← ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  by_cases h0 : g = 0
  · rw [h0,Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0),mul_zero]
    by_contra! hpos
    let B := ‖rayField q r‖^2 / (18*M)
    have hn : 0 < ‖rayField q r‖ := lt_of_le_of_ne (norm_nonneg _) (by
      intro hh
      rw [← hh] at hpos
      norm_num at hpos)
    have hB : 0 < B := div_pos (sq_pos_of_pos hn) (by positivity)
    have h := hbound B hB (by rw [← hge,h0,ENNReal.ofReal_zero]; exact bot_le)
    dsimp [B] at h
    field_simp at h
    nlinarith [mul_pos (sq_pos_of_pos hM) hpos]
  · let B := g^(1/6 : ℝ)
    have hB : 0 < B := Real.rpow_pos_of_pos (lt_of_le_of_ne hg (Ne.symm h0)) _
    have hB6 : B^6 = g := by
      dsimp [B]
      rw [← Real.rpow_natCast,← Real.rpow_mul hg]
      norm_num
    have hB2 : B^2 = g^(1/3:ℝ) := by
      dsimp [B]
      rw [← Real.rpow_natCast,← Real.rpow_mul hg]
      norm_num
    have h := hbound B hB (by rw [← ENNReal.ofReal_pow hB.le,hB6,hge])
    rwa [hB2] at h

/-- The physical endpoint gradient norm yields an L⁴-in-time L∞-in-radius bound. -/
theorem local_peak_fourth_integral {Q : ℝ → RayL2} {t₀ T M : ℝ} (hM : 0 < M)
    (henergy : ∀ t ∈ Ioo t₀ T, ‖Q t‖ ≤ M) (hS : localStrichartz Q t₀ T)
    {a b : ℝ} (ha : t₀ < a) (hab : a < b) (hb : b < T) :
    (∫⁻ t in Icc a b, fieldSupFourth (Q t)) < ⊤ := by
  calc
    _ ≤ ∫⁻ t in Icc a b, ENNReal.ofReal (81*M^2) * (radialGradientSixth (Q t))^(1/3:ℝ) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=a) (b:=b))] with t ht
      exact fieldSupFourth_bound hM (henergy t ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩)
    _ < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hS a b ha hab hb).2

#print axioms fieldSupFourth_bound
#print axioms local_peak_fourth_integral

#print axioms endpoint_field_sup

end HBL.TypeIIDynamicSelection.QuadraticRadialMorrey
