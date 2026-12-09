import HBL.TypeIIDynamicSelection.GaugedBubbleExterior
import Mathlib.Tactic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
namespace HBL.TypeIIDynamicSelection.GaugedBubbleGlobalForcing
open ParabolicShellCalculus GaugedBubbleShell GaugedBubbleExterior
open GaugedBubbleEnergySource GaugedBubbleCoreEnergy

def density (s r : ℝ) := (r*‖deriv (residual s) r‖)^2
def energy (s : ℝ) := Real.sqrt (∫ r in Ioi (0:ℝ), density s r)

private theorem density_meas (s : ℝ) : Measurable (density s) := by unfold density; fun_prop

private theorem root_power {s : ℝ} (hs : 0<s) :
    Real.sqrt s/s^3 = (s^(-(5/4):ℝ))^2 := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast s 3,← Real.rpow_sub hs,
    ← Real.rpow_natCast (s^(-(5/4):ℝ)) 2,← Real.rpow_mul hs.le]
  norm_num

private theorem tail {s : ℝ} (sp : 0<s) :
    IntegrableOn (density s) (Ioi (2*Real.sqrt s)) ∧
    (∫ r in Ioi (2*Real.sqrt s), density s r)≤2*Real.sqrt s/s^3 := by
  have wp := Real.sqrt_pos.mpr sp
  have ep : 0<2*Real.sqrt s := by positivity
  have g (r : ℝ) (hr : 2*Real.sqrt s<r) :
      density s r≤(4/s^2)*r^(-(2:ℝ)) := by
    have rp := ep.trans hr
    have ho : 2<a s*r := by
      change 2<(Real.sqrt s)⁻¹*r
      rw [inv_mul_eq_div,lt_div_iff₀ wp]
      exact hr
    have bound := outer_gradient sp ho
    have sq := pow_le_pow_left₀ (norm_nonneg _) bound 2
    rw [Real.rpow_neg rp.le,Real.rpow_two]
    change (r*‖_‖)^2≤_
    rw [mul_pow]
    calc
      _ ≤ r^2*(2/(s*r^2))^2 := mul_le_mul_of_nonneg_left sq (sq_nonneg _)
      _ = _ := by field_simp; norm_num
  have major := (integrableOn_Ioi_rpow_of_lt (a:=-(2:ℝ)) (by norm_num) ep).const_mul (4/s^2)
  have hi : IntegrableOn (density s) (Ioi (2*Real.sqrt s)) := by
    apply major.mono' (density_meas s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤density s r from sq_nonneg _)]
    exact g r hr
  refine ⟨hi,?_⟩
  have mm := setIntegral_mono_on hi major measurableSet_Ioi g
  calc
    _ ≤ ∫ r in Ioi (2*Real.sqrt s), (4/s^2)*r^(-(2:ℝ)) := mm
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) ep]
      norm_num
      rw [Real.rpow_neg_one]
      have hw := Real.sq_sqrt sp.le
      field_simp
      nlinarith only [congrArg (fun x : ℝ => 2*s^2*x) hw]

private theorem middle {s C : ℝ} (sp : 0<s) (c0 : 0≤C)
    (bound : ∀ r ∈ Ioc (Real.sqrt s) (2*Real.sqrt s), ‖deriv (residual s) r‖ ≤ C/s^2) :
    IntegrableOn (density s) (Ioc (Real.sqrt s) (2*Real.sqrt s)) ∧
    (∫ r in Ioc (Real.sqrt s) (2*Real.sqrt s), density s r)≤4*C^2*Real.sqrt s/s^3 := by
  have wp := Real.sqrt_pos.mpr sp
  have order : Real.sqrt s≤2*Real.sqrt s := by linarith
  have g (r : ℝ) (hr : r∈Ioc (Real.sqrt s) (2*Real.sqrt s)) :
      density s r≤4*C^2/s^3 := by
    have rp := wp.trans hr.1
    have rs : r^2≤4*s := by
      have h := pow_le_pow_left₀ rp.le hr.2 2
      rwa [mul_pow,Real.sq_sqrt sp.le,show (2:ℝ)^2=4 by norm_num] at h
    change (r*‖_‖)^2≤_
    rw [mul_pow]
    calc
      _ ≤ (4*s)*(C/s^2)^2 := mul_le_mul rs (pow_le_pow_left₀ (norm_nonneg _) (bound r hr) 2)
        (sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hi : IntegrableOn (density s) (Ioc (Real.sqrt s) (2*Real.sqrt s)) := by
    apply IntegrableOn.of_bound measure_Ioc_lt_top (density_meas s).aestronglyMeasurable (4*C^2/s^3)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤density s r from sq_nonneg _)]
    exact g r hr
  refine ⟨hi,?_⟩
  have h := setIntegral_mono_on hi (g:=fun _ : ℝ => 4*C^2/s^3)
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc g
  calc
    _ ≤ ∫ _ in Ioc (Real.sqrt s) (2*Real.sqrt s),4*C^2/s^3 := h
    _ = _ := by rw [← intervalIntegral.integral_of_le order,intervalIntegral.integral_const,smul_eq_mul]; ring

/-- The residual of the concrete truncated phase has finite radial
energy on the full positive ray at each s≥1. Its norm is O(s^(-5/4)). -/
theorem global_bound :
    ∃ K : ℝ, 0<K ∧ ∀ s : ℝ, 1≤s →
      IntegrableOn (density s) (Ioi (0:ℝ)) ∧ energy s≤K*s^(-(5/4):ℝ) := by
  obtain ⟨C,c0,cb⟩ := shell_gradient
  obtain ⟨I,ip,ib⟩ := full_core_integrable.2
  refine ⟨Real.sqrt (I^2+4*C^2+2),by positivity,?_⟩
  intro s hs
  have sp := zero_lt_one.trans_le hs
  have wp := Real.sqrt_pos.mpr sp
  have ord : Real.sqrt s≤2*Real.sqrt s := by linarith
  have coreeq : density s=ᵐ[volume.restrict (Ioc 0 (Real.sqrt s))] gradientDensity s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (Measure.ae_ne volume (Real.sqrt s)).filter_mono ae_restrict_le] with r hr hne
    have ha : a s*r<1 := by
      rw [a,inv_mul_eq_div,div_lt_one wp]
      exact lt_of_le_of_ne hr.2 hne
    dsimp [density,gradientDensity]
    rw [inner_derivative sp hr.1 ha]
  obtain ⟨hint,hb⟩ := ib s hs
  have ic : IntegrableOn (density s) (Ioc (0:ℝ) (Real.sqrt s)) := hint.1.congr coreeq.symm
  have co : (∫ r in Ioc (0:ℝ) (Real.sqrt s), density s r)≤I^2*(Real.sqrt s/s^3) := by
    rw [integral_congr_ae coreeq,← intervalIntegral.integral_of_le wp.le]
    unfold coreEnergy at hb
    have q := (Real.sqrt_le_iff.mp hb).2
    rwa [mul_pow,← root_power sp] at q
  obtain ⟨im,hm⟩ := middle sp c0 (fun r hr => cb hs (by
    rw [a,inv_mul_eq_div,le_div_iff₀ wp]; simpa using hr.1.le) (by
    rw [a,inv_mul_eq_div,div_le_iff₀ wp]; exact hr.2))
  obtain ⟨it,ht⟩ := tail sp
  have ui := Ioc_union_Ioi_eq_Ioi ord
  have uj := Ioc_union_Ioi_eq_Ioi wp.le
  have join : IntegrableOn (density s) (Ioi (Real.sqrt s)) := ui ▸ im.union it
  have allint : IntegrableOn (density s) (Ioi (0:ℝ)) := uj ▸ ic.union join
  refine ⟨allint,?_⟩
  have d1 : Disjoint (Ioc (0:ℝ) (Real.sqrt s)) (Ioi (Real.sqrt s)) :=
    Set.disjoint_left.2 fun _ h q => (not_lt_of_ge h.2) q
  have d2 : Disjoint (Ioc (Real.sqrt s) (2*Real.sqrt s)) (Ioi (2*Real.sqrt s)) :=
    Set.disjoint_left.2 fun _ h q => (not_lt_of_ge h.2) q
  unfold energy
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · rw [← uj,setIntegral_union d1 measurableSet_Ioi ic join,← ui,
      setIntegral_union d2 measurableSet_Ioi im it,mul_pow,
      Real.sq_sqrt (by positivity : 0≤I^2+4*C^2+2),← root_power sp]
    linarith only [co,hm,ht]

/-- The entire positive-ray energy norm of the genuine Hartree residual
has finite nonnegative time integral. -/
theorem finite_global_forcing :
    (∫⁻ s in Ioi (1:ℝ), ENNReal.ofReal (energy s))<∞ := by
  obtain ⟨K,kp,hK⟩ := global_bound
  have major := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/4:ℝ)< -1) zero_lt_one).const_mul K
  apply lt_of_le_of_lt (lintegral_mono_ae (g:=fun s : ℝ => ENNReal.ofReal (K*s^(-(5/4):ℝ))) ?_)
  · rw [← ofReal_integral_eq_lintegral_ofReal major]
    · exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg kp.le (Real.rpow_nonneg (zero_lt_one.trans hs).le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact ENNReal.ofReal_le_ofReal (hK s hs.le).2

#print axioms global_bound
#print axioms finite_global_forcing
end HBL.TypeIIDynamicSelection.GaugedBubbleGlobalForcing
