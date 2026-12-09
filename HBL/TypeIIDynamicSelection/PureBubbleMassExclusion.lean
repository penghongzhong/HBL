import HBL.TypeIIDynamicSelection.TerminalMassRigidity
import HBL.AffineTailCutoff
import HBL.ModulationJacobian
import HBL.TypeIIDynamicSelection.ActualCutoffUniformTransport
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Excludes a finite-time pure concentrating bubble from the actual local
mass-balance criterion. Work in the radial coordinate F=r u, extending its
energy derivative by zero to negative radii. Common angular factor 4*pi is
suppressed. No integrable mass assumption is placed on the original field. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.Modulation HBL.Modulation.AffineTail

abbrev RayL2 := Lp ℂ 2 (volume : Measure ℝ)

private def unitBox (r : ℝ) : RayL2 :=
  indicatorConstLp 2 (s := Ioc (0:ℝ) r) measurableSet_Ioc (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (1:ℂ)

private theorem unitBox_norm {r : ℝ} (hr : 0 ≤ r) : ‖unitBox r‖ = Real.sqrt r := by
  unfold unitBox
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def,Real.volume_Ioc]
  simp [Real.sqrt_eq_rpow, ENNReal.toReal_ofReal hr]

/-- Canonical primitive of the energy remainder q=(r eta)' with zero
initial trace at radius zero. -/
def energyPrimitive (q : RayL2) (r : ℝ) : ℂ := ∫ z in Ioc (0:ℝ) r, q z

private theorem primitive_le (q : RayL2) {r : ℝ} (hr : 0 ≤ r) :
    ‖energyPrimitive q r‖ ≤ Real.sqrt r * ‖q‖ := by
  have he : ⟪unitBox r,q⟫_ℂ = energyPrimitive q r :=
    L2.inner_indicatorConstLp_one measurableSet_Ioc _ _
  rw [← he, ← unitBox_norm hr]
  exact norm_inner_le_norm _ _

/-- The actual compact spatial mass cutoff, equal to one on the inner ball. -/
def window (R r : ℝ) : ℝ := if 0 < r then 1 - cutoff (r/R) else 0

private theorem window_abs (R r : ℝ) : |window R r| ≤ 1 := by
  by_cases h : 0 < r
  · have he : window R r = 1 - cutoff (r/R) := by simp [window,h]
    rw [he,abs_of_nonneg (sub_nonneg.mpr (show cutoff _ ≤ 1 from Real.smoothTransition.le_one _))]
    linarith [show 0 ≤ cutoff (r/R) from Real.smoothTransition.nonneg _]
  · simp [window,h]

private theorem window_ball {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (h : r ≤ R) : window R r = 1 := by
  simp [window,hr,cutoff_zero_of_le_one _ ((div_le_one hR).mpr h)]

private theorem window_off {R r : ℝ} (hR : 0 < R) (hr : r ∉ Ioc 0 (2*R)) : window R r = 0 := by
  by_cases h : 0 < r
  · have hx : 2*R ≤ r := le_of_lt (lt_of_not_ge (fun H => hr ⟨h,H⟩))
    simp [window,h,cutoff_one_of_two_le _ ((le_div_iff₀ hR).mpr hx)]
  · simp [window,h]

/-- Positive-radius r-coordinate of the project bubble lambda^(1/2) W(lambda*r). -/
def bubbleMassField (l r : ℝ) := r * Real.sqrt l * bubble (l*r)

private theorem bubbleMass_upper {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    |bubbleMassField l r| ≤ (Real.sqrt l)⁻¹ := by
  have hs := Real.sqrt_pos.mpr hl
  have hdim : l*r ≤ Real.sqrt (1+(l*r)^2) :=
    (Real.le_sqrt (mul_nonneg hl.le hr.le) (by positivity)).mpr (by nlinarith)
  have hw : 0 < Real.sqrt (1+(l*r)^2) := Real.sqrt_pos.mpr (by positivity)
  unfold bubbleMassField bubble
  rw [abs_of_pos (by positivity), ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hw hs]
  calc
    r * Real.sqrt l * Real.sqrt l = l*r := by nlinarith [Real.sq_sqrt hl.le]
    _ ≤ 1 * _ := by simpa only [one_mul] using hdim

private theorem local_decays (Y : ℝ → ℝ → RayL2) (F : ℝ → ℝ → ℂ)
    (l : ℝ → ℝ) (p : ℝ → ℝ → ℂ) (e : ℝ → RayL2) (T : ℝ)
    (hY : ∀ R, 0 < R → ∀ t, ∀ᵐ r : ℝ,
      Y R t r = (window R r : ℂ)*F t r)
    (hdec : ∀ᶠ t in 𝓝[<] T, (∀ r : ℝ, 0<r → ‖p t r‖=1) ∧
      ∀ᵐ r : ℝ, 0 < r → F t r = p t r * (bubbleMassField (l t) r : ℂ) + energyPrimitive (e t) r)
    (hl : Tendsto l (𝓝[<] T) atTop) (he : Tendsto e (𝓝[<] T) (𝓝 0)) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun t => ‖Y R t‖) (𝓝[<] T) (𝓝 0) := by
  let A := fun t => (Real.sqrt (l t))⁻¹ + Real.sqrt (2*R) * ‖e t‖
  have hsup : ∀ᶠ t in 𝓝[<] T, ‖Y R t‖ ≤ A t * ‖unitBox (2*R)‖ := by
    filter_upwards [hdec,hl.eventually (eventually_gt_atTop (0:ℝ))] with t hd hlt
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hY R hR t, hd.2, (indicatorConstLp_coeFn (p:=2) (hs := measurableSet_Ioc)
      (hμs := (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top : volume (Ioc (0:ℝ) (2*R)) ≠ ⊤))
      (c := (1:ℂ)))] with r hy hf hbox
    change unitBox (2*R) r = _ at hbox
    rw [hy,hbox]
    by_cases hr : r ∈ Ioc (0:ℝ) (2*R)
    · rw [indicator_of_mem hr,norm_one,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_left (norm_nonneg _) (window_abs R r)).trans
      rw [hf hr.1]
      apply (norm_add_le _ _).trans
      rw [norm_mul,hd.1 r hr.1,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add (bubbleMass_upper hlt hr.1)
        ((primitive_le (e t) hr.1.le).trans (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt hr.2) (norm_nonneg _)))
    · simp [window_off hR hr,Set.indicator,hr]
  have hbase : Tendsto A (𝓝[<] T) (𝓝 0) := by
    have hlr : Tendsto (fun t => Real.sqrt (l t)) (𝓝[<] T) atTop := by
      simpa only [Real.sqrt_eq_rpow,Function.comp_def] using (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hl
    have hinv := tendsto_inv_atTop_zero.comp hlr
    simpa only [A,norm_zero,mul_zero,add_zero,Function.comp_def] using
      hinv.add ((tendsto_const_nhds (x := Real.sqrt (2*R))).mul he.norm)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    hsup (by simpa only [zero_mul] using hbase.mul (tendsto_const_nhds (x := ‖unitBox (2*R)‖)))

/-- Nonexistence at finite physical time of a phased concentrating W plus an
actual remainder tending to zero in radial energy. The weak local mass flux
identity and its uniform weighted-gradient bound are the PDE interface.
The common physical field and actual cutoff preclude independently chosen
local masses. -/
private theorem exclude_with_flux_bound (Y G : ℝ → ℝ → RayL2) (F : ℝ → ℝ → ℂ)
    (l : ℝ → ℝ) (p : ℝ → ℝ → ℂ) (e : ℝ → RayL2) (t₀ T K : ℝ)
    (htT : t₀ < T) (hK : 0 ≤ K)
    (hY : ∀ R, 0 < R → ∀ t, ∀ᵐ r : ℝ, Y R t r = (window R r : ℂ)*F t r)
    (hflux : ∀ R, 0 < R → ∀ t ∈ Ico t₀ T, HasDerivAt (fun v => ‖Y R v‖^2)
      ((4/R) * (⟪Y R t, G R t⟫_ℂ).im) t)
    (hen : ∀ R, 0 < R → ∀ t ∈ Ico t₀ T, ‖G R t‖ ≤ K)
    (hl : Tendsto l (𝓝[<] T) atTop) (he : Tendsto e (𝓝[<] T) (𝓝 0)) :
    ¬ (∀ᶠ t in 𝓝[<] T, (∀ r : ℝ, 0<r → ‖p t r‖=1) ∧ ∀ᵐ r : ℝ, 0 < r →
      F t r = p t r * (bubbleMassField (l t) r : ℂ) + energyPrimitive (e t) r) := by
  intro hdec
  have hlim := local_decays Y F l p e T hY hdec hl he
  have hzero (t : ℝ) (ht : t ∈ Ico t₀ T) : Y 1 t = 0 := by
    have hm := (terminal_mass_rigidity Y G (fun _ => 0) t₀ T K 0 hK hflux hen hlim tendsto_const_nhds t ht).2
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply ge_of_tendsto hm
    filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
    apply Lp.norm_le_norm_of_ae_le
    have hR0 : 0 < R := by linarith
    filter_upwards [hY 1 zero_lt_one t,hY R hR0 t] with r hy hz
    rw [hy,hz]
    by_cases hr : r ∈ Ioc (0:ℝ) (2*1)
    · rw [window_ball hR0 hr.1 (hr.2.trans (by linarith)), Complex.ofReal_one,one_mul,
        norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (window_abs 1 r)
    · rw [window_off zero_lt_one hr,Complex.ofReal_zero,zero_mul,norm_zero]
      exact norm_nonneg _
  have hs : ∀ᶠ t in 𝓝[<] T, t ∈ Ico t₀ T ∧ 2 < l t ∧ ‖e t‖ < 1/10 := by
    filter_upwards [Ioo_mem_nhdsLT htT,hl.eventually (eventually_gt_atTop (2:ℝ)),
      he.norm.eventually (gt_mem_nhds (show ‖(0:RayL2)‖ < 1/10 by norm_num))] with t h1 h2 h3
    exact ⟨Ioo_subset_Ico_self h1,h2,h3⟩
  obtain ⟨t,ht,hd⟩ := (hs.and hdec).exists
  let a := l t
  have ha : 2 < a := ht.2.1
  have ha0 : 0 < a := by linarith
  have hh : ∀ᵐ r : ℝ, r ∈ Ioo (1/a) (2/a) → F t r = 0 := by
    filter_upwards [hY 1 zero_lt_one t,Lp.coeFn_zero ℂ 2 (volume:Measure ℝ)] with r hy hz hr
    have hz0 : (0 : RayL2) r = (0:ℂ) := hz
    rw [hzero t ht.1,hz0] at hy
    have hr0 : 0 < r := (one_div_pos.mpr ha0).trans hr.1
    have hr1 : r ≤ 1 := hr.2.le.trans ((div_le_one ha0).mpr ha.le)
    simpa only [window_ball zero_lt_one hr0 hr1,Complex.ofReal_one,one_mul] using hy.symm
  have hvol : volume (Ioo (1/a) (2/a)) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
    have hpos : 1/a < 2/a := div_lt_div_of_pos_right (by norm_num) ha0
    linarith
  obtain ⟨r,hr,heq,hdec'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol (ae_restrict_of_ae (hh.and hd.2))
  have hr0 : 0 < r := (one_div_pos.mpr ha0).trans hr.1
  have hzeroF := heq hr
  have hEq := hdec' hr0
  rw [hzeroF] at hEq
  have equalN : |bubbleMassField a r| = ‖energyPrimitive (e t) r‖ := by
    have hx := eq_neg_of_add_eq_zero_left hEq.symm
    have hn := congrArg norm hx
    simpa [hd.1 r hr0, a, norm_mul, Complex.norm_real,Real.norm_eq_abs] using hn
  have hQ := (primitive_le (e t) hr0.le).trans_lt
    (mul_lt_mul_of_pos_left ht.2.2 (Real.sqrt_pos.mpr hr0))
  rw [← equalN] at hQ
  have hlower : Real.sqrt r / 3 ≤ |bubbleMassField a r| := by
    have hLo : 1 < r*a := (div_lt_iff₀ ha0).mp hr.1
    have hHi : r*a < 2 := (lt_div_iff₀ ha0).mp hr.2
    have hsqprod : Real.sqrt r * Real.sqrt a = Real.sqrt (r*a) := (Real.sqrt_mul hr0.le _).symm
    have h1 : 1 ≤ Real.sqrt (r*a) := Real.one_le_sqrt.mpr hLo.le
    have h3 : Real.sqrt (1+(a*r)^2) ≤ 3 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [sq_nonneg (2-r*a), mul_nonneg (sub_nonneg.mpr hHi.le) (show 0 ≤ 2 + r*a by linarith)]⟩)
    have hsp := Real.sqrt_pos.mpr (show 0 < 1+(a*r)^2 by positivity)
    have hsR := Real.sqrt_pos.mpr hr0
    unfold bubbleMassField bubble
    rw [abs_of_pos (by positivity),← div_eq_mul_inv]
    apply (le_div_iff₀ hsp).mpr
    have hA := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.sqrt r / 3 by positivity)
    have hB := mul_le_mul_of_nonneg_left h1 hsR.le
    rw [← hsqprod] at hB
    have hC : r * Real.sqrt a = Real.sqrt r * (Real.sqrt r * Real.sqrt a) := by
      rw [← mul_assoc,Real.mul_self_sqrt hr0.le]
    linarith [hC]
  nlinarith [Real.sqrt_pos.mpr hr0]

/-- The physical kinetic energy is bounded in the standard conjugated radial
coordinate q=(ru)'. Both Hilbert vectors in the weak flux are tied to this
same q, the original manuscript cutoff and the same physical time. The
only PDE input is the squared-cutoff local mass balance. -/
theorem radial_phase_excluded_by_local_mass (Q : ℝ → RayL2) (Y G : ℝ → ℝ → RayL2)
    (l : ℝ → ℝ) (p : ℝ → ℝ → ℂ) (e : ℝ → RayL2) (t₀ T K : ℝ)
    (htT : t₀ < T) (hK : 0 ≤ K) (hQ : ∀ t ∈ Ico t₀ T, ‖Q t‖ ≤ K)
    (hY : ∀ R, 0 < R → ∀ t, ∀ᵐ r : ℝ, Y R t r = (window R r : ℂ)*energyPrimitive (Q t) r)
    (hG : ∀ R, 0 < R → ∀ t ∈ Ico t₀ T, ∀ᵐ r : ℝ,
      G R t r = ((-deriv cutoff (r/R) : ℝ) : ℂ)*Q t r)
    (hflux : ∀ R, 0 < R → ∀ t ∈ Ico t₀ T, HasDerivAt (fun v => ‖Y R v‖^2)
      ((4/R) * (⟪Y R t, G R t⟫_ℂ).im) t)
    (hl : Tendsto l (𝓝[<] T) atTop) (he : Tendsto e (𝓝[<] T) (𝓝 0)) :
    ¬ (∀ᶠ t in 𝓝[<] T, (∀ r : ℝ, 0<r → ‖p t r‖=1) ∧ ∀ᵐ r : ℝ, 0 < r →
      energyPrimitive (Q t) r = p t r * (bubbleMassField (l t) r : ℂ) + energyPrimitive (e t) r) := by
  obtain ⟨C,hC,hb⟩ := exists_actual_fixed_cutoff_uniform_deriv_bound
  apply exclude_with_flux_bound Y G (fun t => energyPrimitive (Q t)) l p e t₀ T (C*K)
    htT (mul_nonneg hC.le hK) hY hflux _ hl he
  intro R hR t ht
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (f := G R t) (g := Q t) (c := C) ?_).trans
    (mul_le_mul_of_nonneg_left (hQ t ht) hC.le)
  filter_upwards [hG R hR t ht] with r hr
  rw [hr,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem pure_bubble_excluded_by_local_mass (Q : ℝ → RayL2) (Y G : ℝ → ℝ → RayL2)
    (l : ℝ → ℝ) (p : ℝ → ℂ) (e : ℝ → RayL2) (t₀ T K : ℝ)
    (htT : t₀ < T) (hK : 0 ≤ K) (hQ : ∀ t ∈ Ico t₀ T, ‖Q t‖ ≤ K)
    (hY : ∀ R, 0 < R → ∀ t, ∀ᵐ r : ℝ, Y R t r = (window R r : ℂ)*energyPrimitive (Q t) r)
    (hG : ∀ R, 0 < R → ∀ t ∈ Ico t₀ T, ∀ᵐ r : ℝ,
      G R t r = ((-deriv cutoff (r/R) : ℝ) : ℂ)*Q t r)
    (hflux : ∀ R, 0 < R → ∀ t ∈ Ico t₀ T, HasDerivAt (fun v => ‖Y R v‖^2)
      ((4/R) * (⟪Y R t, G R t⟫_ℂ).im) t)
    (hl : Tendsto l (𝓝[<] T) atTop) (he : Tendsto e (𝓝[<] T) (𝓝 0)) :
    ¬ (∀ᶠ t in 𝓝[<] T, ‖p t‖ = 1 ∧ ∀ᵐ r : ℝ, 0 < r →
      energyPrimitive (Q t) r = p t * (bubbleMassField (l t) r : ℂ) + energyPrimitive (e t) r) := by
  intro h
  apply radial_phase_excluded_by_local_mass Q Y G l (fun t _ => p t) e t₀ T K htT hK hQ hY hG hflux hl he
  exact h.mono (fun t ht => ⟨fun _ _ => ht.1,ht.2⟩)

#print axioms radial_phase_excluded_by_local_mass
#print axioms pure_bubble_excluded_by_local_mass
end HBL.TypeIIDynamicSelection.TerminalMassRigidity
