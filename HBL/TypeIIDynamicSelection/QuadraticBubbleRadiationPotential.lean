import HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The physical cross potential P(w³|g|) in the quadratic Hessian. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticBubbleRadiationPotential
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity

def w (r : ℝ) := (Real.sqrt (1+r^2))⁻¹
def source (g : ℝ → ℂ) (r : ℝ) := w r^3*‖g r‖
def potential (g : ℝ → ℂ) := radialHartreePotential (source g)
private def F (y : ℝ) := w y^3 / Real.sqrt y
private def E (y : ℝ) := if y ≤ 1 then y^(-(1/2):ℝ) else y^(-(3/2):ℝ)
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)

def crossConstant := 2*|2*Real.pi*hartreeKappa| * (16+2*rowMass)

private theorem E_integrable : Integrable E μ := by
  have hl : IntegrableOn (fun y : ℝ => y^(-(1/2):ℝ)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2)) (a:=0) (b:=1)).1
  have hr := integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ) < -1) zero_lt_one
  have h₁ : IntegrableOn E (Ioc 0 1) := hl.congr_fun (fun x hx => by simp [E,hx.2]) measurableSet_Ioc
  have h₂ : IntegrableOn E (Ioi 1) := hr.congr_fun (fun x hx => by simp [E,not_le.mpr (show 1 < x from hx)]) measurableSet_Ioi
  change IntegrableOn E (Ioi 0)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  exact h₁.union h₂

private theorem E_mass : (∫ y, E y ∂μ) = 4 := by
  have hi : IntegrableOn E (Ioi (0:ℝ)) := E_integrable
  have h₁ : IntegrableOn E (Ioc (0:ℝ) 1) := hi.mono_set (fun _ h => h.1)
  have h₂ : IntegrableOn E (Ioi (1:ℝ)) := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have i₁ : (∫ y in Ioc (0:ℝ) 1, E y) = 2 := by
    have he : E =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun y => y^(-(1/2):ℝ)) := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y hy
      simp [E,hy.2]
    rw [integral_congr_ae he,← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2)))]
    norm_num [Real.zero_rpow]
  have i₂ : (∫ y in Ioi (1:ℝ), E y) = 2 := by
    have he : E =ᵐ[volume.restrict (Ioi (1:ℝ))] (fun y => y^(-(3/2):ℝ)) := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with y hy
      simp [E,not_le.mpr (show 1<y from hy)]
    rw [integral_congr_ae he,integral_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) zero_lt_one]
    norm_num
  change (∫ y in Ioi (0:ℝ), E y) = 4
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := disjoint_left.mpr (fun _ h g => not_lt_of_ge h.2 g)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),setIntegral_union hd measurableSet_Ioi h₁ h₂,i₁,i₂]
  norm_num

private theorem profile_bounds {y : ℝ} (hy : 0 < y) :
    F y ≤ E y ∧ y^2*F y ≤ E y ∧ y^2*F y ≤ y ∧ y^2*F y ≤ y⁻¹ := by
  let s := Real.sqrt y
  let t := Real.sqrt (1+y^2)
  have s0 : 0 < s := Real.sqrt_pos.mpr hy
  have t0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ss : s^2 = y := Real.sq_sqrt hy.le
  have tt : t^2 = 1+y^2 := Real.sq_sqrt (by positivity)
  have t1 : 1 ≤ t := by nlinarith only [tt,t0,sq_nonneg y]
  have yt : y ≤ t := by nlinarith only [tt,t0,hy]
  have hF : F y = 1/(s*t^3) := by unfold F w; dsimp [s,t]; rw [inv_pow]; ring
  have a : F y ≤ 1/s := by
    rw [hF]
    apply one_div_le_one_div_of_le s0
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ t1 (n:=3)) s0.le]
  have b : y^2 *F y ≤ 1/(s*y) := by
    rw [hF]
    apply (le_div_iff₀ (mul_pos s0 hy)).2
    rw [show y^2 * (1/(s*t^3)) * (s*y) = y^3/t^3 by field_simp]
    exact (div_le_one (pow_pos t0 3)).2 (pow_le_pow_left₀ hy.le yt 3)
  have f0 : 0 ≤ F y := by rw [hF]; positivity
  by_cases h : y ≤ 1
  · have e : E y = 1/s := by simp [E,h,Real.rpow_neg hy.le,Real.sqrt_eq_rpow,s,one_div]
    have ys : y ≤ s := by nlinarith only [ss,s0,hy,h]
    have y2 : y^2 ≤ 1 := pow_le_one₀ hy.le h
    have first : y^2*F y ≤ F y := (mul_le_mul_of_nonneg_right y2 f0).trans_eq (one_mul _)
    have my : y^2 * F y ≤ y := by
      apply (mul_le_mul_of_nonneg_left a (sq_nonneg y)).trans
      rw [show y^2*(1/s) = y*(y/s) by ring]
      exact (mul_le_mul_of_nonneg_left ((div_le_one s0).2 ys) hy.le).trans_eq (mul_one _)
    have inv : y ≤ y⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hy).2 (by nlinarith only [y2])
    exact ⟨a.trans_eq e.symm,first.trans (a.trans_eq e.symm),my,my.trans inv⟩
  · have h1 : 1 ≤ y := le_of_not_ge h
    have s1 : 1 ≤ s := by nlinarith only [ss,s0,h1]
    have e : E y = 1/(s*y) := by
      rw [show E y = y^(-(3/2):ℝ) by simp [E,h],Real.rpow_neg hy.le,show (3/2:ℝ)=(1/2)+1 by norm_num,Real.rpow_add hy,
        Real.rpow_one,← Real.sqrt_eq_rpow]
      simp [s,one_div]
    have first : F y ≤ y^2*F y := (one_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right (one_le_pow₀ h1 (n:=2)) f0)
    have inv : 1/(s*y) ≤ y⁻¹ := by
      rw [← one_div y]
      exact one_div_le_one_div_of_le hy (by nlinarith only [mul_le_mul_of_nonneg_right s1 hy.le])
    have iy : y⁻¹ ≤ y := by rw [← one_div]; exact (div_le_iff₀ hy).2 (by nlinarith only [one_le_pow₀ h1 (n:=2)])
    exact ⟨first.trans (b.trans_eq e.symm),b.trans_eq e.symm,(b.trans inv).trans iy,b.trans inv⟩

def rowTerm (g : ℝ → ℂ) (r y : ℝ) := (y/r)*hartreeRadialLog r y*source g y

private theorem pointwise_majorant (g : ℝ → ℂ) {X r y : ℝ} (hX : 0 ≤ X) (hr : 0 < r) (hy : 0 < y)
    (hg : ‖g y‖ ≤ X/Real.sqrt y) :
    (1+r^2)*rowTerm g r y ≤ (2*X)*(4*E y+2*row r y) := by
  obtain ⟨fe,me,my,mi⟩ := profile_bounds hy
  have w0 : 0 ≤ w y := by unfold w; positivity
  have f0 : 0 ≤ F y := by unfold F; positivity
  have e0 := f0.trans fe
  have l0 := hartreeRadialLog_nonneg r y hr hy
  have n0 : 0 ≤ row r y := div_nonneg l0 hy.le
  have hs : source g y ≤ X*F y := by
    unfold source F
    exact (mul_le_mul_of_nonneg_left hg (pow_nonneg w0 3)).trans_eq (by ring)
  have A : rowTerm g r y ≤ X*((y/r)*hartreeRadialLog r y*F y) :=
    (mul_le_mul_of_nonneg_left hs (mul_nonneg (div_nonneg hy.le hr.le) l0)).trans_eq (by ring)
  let d := (y/r)*hartreeRadialLog r y*F y
  have id : d = (y^2*F y)/r*row r y := by dsimp [d,row]; field_simp
  have small : d ≤ 4*E y+2*row r y := by
    by_cases near : y ≤ 2*r
    · rw [id]
      have h : y^2*F y/r ≤ 2 := (div_le_iff₀ hr).2 (my.trans near)
      linarith only [mul_le_mul_of_nonneg_right h n0,e0]
    · have k := (radialLog_far_inv_bound r y hr (le_of_not_ge near)).2
      have h : (y/r)*hartreeRadialLog r y ≤ 4 :=
        (mul_le_mul_of_nonneg_left k (div_nonneg hy.le hr.le)).trans_eq (by field_simp)
      dsimp [d]
      linarith only [mul_le_mul_of_nonneg_right h f0,fe,n0]
  have large : r^2*d ≤ 4*E y+2*row r y := by
    by_cases near : r ≤ 2*y
    · rw [id,show r^2*(y^2*F y/r*row r y) = (r*(y^2*F y))*row r y by field_simp]
      have h : r*(y^2*F y) ≤ 2 := (mul_le_mul_of_nonneg_left mi hr.le).trans
        (by rw [← div_eq_mul_inv]; exact (div_le_iff₀ hy).2 near)
      linarith only [mul_le_mul_of_nonneg_right h n0,e0]
    · have k := (radialLog_far_inv_bound y r hy (le_of_not_ge near)).2
      have sym : hartreeRadialLog y r = hartreeRadialLog r y := by unfold hartreeRadialLog; rw [add_comm y r,abs_sub_comm y r]
      change hartreeRadialLog y r ≤ 4*y/r at k
      rw [sym] at k
      have kk := mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).mp k) (mul_nonneg hy.le f0)
      have hid : r^2*d = (hartreeRadialLog r y*r)*(y*F y) := by dsimp [d]; field_simp
      rw [hid]
      linarith only [kk,me,n0]
  have sum : (1+r^2)*d ≤ 2*(4*E y+2*row r y) := by linarith only [small,large]
  change rowTerm g r y ≤ X*d at A
  nlinarith only [mul_le_mul_of_nonneg_left A (by positivity : 0 ≤ 1+r^2),mul_le_mul_of_nonneg_left sum hX]

private theorem integral_formula (g : ℝ → ℂ) (r : ℝ) :
    potential g r = (2*Real.pi*hartreeKappa)*(∫ y, rowTerm g r y ∂μ) := by
  unfold potential radialHartreePotential rowTerm
  have he (y : ℝ) : (y/r)*hartreeRadialLog r y*source g y = r⁻¹*(y*hartreeRadialLog r y*source g y) := by ring
  simp only [he,integral_const_mul]
  ring

/-- The untruncated potential of the true cross source decays quadratically.
The source kernel is integrable at every positive observation radius. -/
theorem cross_potential_decay (g : ℝ → ℂ) {r X : ℝ} (hr : 0 < r) (hX : 0 ≤ X)
    (mg : Measurable g) (hg : ∀ y, 0 < y → ‖g y‖ ≤ X/Real.sqrt y) :
    Integrable (rowTerm g r) μ ∧ |potential g r| ≤ crossConstant*X/(1+r^2) := by
  have hb := (row_integrable_mass hr).1
  have ig : Integrable (fun y => (2*X)*(4*E y+2*row r y)) μ :=
    ((E_integrable.const_mul 4).add (hb.const_mul 2)).const_mul (2*X)
  have pos : ∀ᵐ y : ℝ ∂μ, 0 < y := ae_restrict_mem measurableSet_Ioi
  have m : Measurable (rowTerm g r) := by unfold rowTerm source w hartreeRadialLog; fun_prop
  have n {y : ℝ} (hy : 0 < y) : 0 ≤ rowTerm g r y := by
    have := hartreeRadialLog_nonneg r y hr hy
    unfold rowTerm source w
    positivity
  have H {y : ℝ} (hy : 0 < y) := pointwise_majorant g hX hr hy (hg y hy)
  have it : Integrable (fun y => (1+r^2)*rowTerm g r y) μ := by
    apply ig.mono' (measurable_const.mul m).aestronglyMeasurable
    filter_upwards [pos] with y hy
    change ‖(1+r^2)*rowTerm g r y‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (n hy))]
    exact H hy
  have den : 0 < 1+r^2 := by positivity
  have irow : Integrable (rowTerm g r) μ := by
    apply (it.const_mul (1+r^2)⁻¹).congr
    filter_upwards with y
    field_simp
  refine ⟨irow,?_⟩
  have ih := integral_mono_ae it ig (pos.mono (fun _ hy => H hy))
  rw [integral_const_mul,integral_const_mul,integral_add (E_integrable.const_mul 4) (hb.const_mul 2),
    integral_const_mul,integral_const_mul] at ih
  change (1+r^2)* (∫ y, rowTerm g r y ∂μ) ≤ (2*X)*(4*(∫ y, E y ∂μ)+2*(∫ y, row r y ∂μ)) at ih
  have hrm : (∫ y, row r y ∂μ) = rowMass := (row_integrable_mass hr).2
  rw [hrm,E_mass] at ih
  rw [integral_formula g r,abs_mul,abs_of_nonneg (integral_nonneg_of_ae (pos.mono fun _ h => n h))]
  apply (le_div_iff₀ den).2
  unfold crossConstant
  nlinarith only [mul_le_mul_of_nonneg_left ih (abs_nonneg (2*Real.pi*hartreeKappa))]

/-- Squared spatial moment of the physical cross potential on the radiation
window: the coefficient in front of X² grows only linearly with L. -/
theorem cross_potential_moment (g : ℝ → ℂ) {X L : ℝ} (hX : 0 ≤ X) (hL : 0 < L)
    (mg : Measurable g) (hg : ∀ y, 0 < y → ‖g y‖ ≤ X/Real.sqrt y) :
    IntegrableOn (fun r : ℝ => r^4*(potential g r)^2) (Ioo 0 L) ∧
      (∫ r in Ioo (0:ℝ) L, r^4*(potential g r)^2) ≤ L*(crossConstant*X)^2 := by
  have mp : Measurable (potential g) := by
    unfold potential radialHartreePotential
    have mk : Measurable (fun z : ℝ × ℝ => z.2*hartreeRadialLog z.1 z.2*source g z.2) := by unfold hartreeRadialLog source w; fun_prop
    exact (measurable_const.div measurable_id).mul mk.stronglyMeasurable.integral_prod_right'.measurable
  have bound {r : ℝ} (hr : 0 < r) : r^4*(potential g r)^2 ≤ (crossConstant*X)^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+r^2)).mp (cross_potential_decay g hr hX mg hg).2
    have b : r^2*|potential g r| ≤ crossConstant*X := by linarith only [h,abs_nonneg (potential g r)]
    have p := pow_le_pow_left₀ (mul_nonneg (sq_nonneg r) (abs_nonneg _)) b 2
    rwa [mul_pow,sq_abs,show (r^2)^2=r^4 by ring] at p
  have ic : IntegrableOn (fun _ : ℝ => (crossConstant*X)^2) (Ioo 0 L) := integrableOn_const (by simp)
  have ae : ∀ᵐ r : ℝ ∂volume.restrict (Ioo 0 L), r ∈ Ioo 0 L := ae_restrict_mem measurableSet_Ioo
  have it : IntegrableOn (fun r : ℝ => r^4*(potential g r)^2) (Ioo 0 L) := by
    apply ic.mono' ((measurable_id.pow_const 4).mul (mp.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae] with r hr
    change ‖r^4*(potential g r)^2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ r^4*(potential g r)^2)]
    exact bound hr.1
  refine ⟨it, (integral_mono_ae it ic (ae.mono (fun _ h => bound h.1))).trans_eq ?_⟩
  rw [setIntegral_const,Real.volume_real_Ioo_of_le hL.le,sub_zero,smul_eq_mul]

#print axioms cross_potential_decay
#print axioms cross_potential_moment
end HBL.TypeIIDynamicSelection.QuadraticBubbleRadiationPotential
