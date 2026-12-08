import HBL.TypeIIDynamicSelection.PureBubbleMassExclusion
import HBL.MonopoleComplexResidual
import Mathlib.Tactic

/-! A quadratic concentration target for the original physical radial equation.
The threshold probe is computed on the canonical representative F=r u. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.Modulation HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection.TerminalMassRigidity

def rayField (q : RayL2) (r : ℝ) : ℂ := energyPrimitive q r / (r : ℂ)

def probe (F : ℝ → ℂ) (r : ℝ) : ℝ := ‖F r‖ / Real.sqrt r

/-- The radial distributional equation on the positive ray for F=r u. -/
def satisfiesHartree (Q : ℝ → RayL2) (t₀ T : ℝ) : Prop :=
  ∀ t ∈ Ioo t₀ T, ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    HasDerivAt (fun v => ∫ r, energyPrimitive (Q v) r * (φ r : ℂ))
      (Complex.I * ∫ r, energyPrimitive (Q t) r * ((deriv (deriv φ) r : ℝ) : ℂ) +
        (r : ℂ) * complexRadialHartreeNonlinearity (rayField (Q t)) r * (φ r : ℂ)) t

/-- Positive-ray critical Strichartz regularity of the physical radial derivative. -/
def radialGradientSixth (q : RayL2) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) *
    (‖(q r - rayField q r) / (r : ℂ)‖ₑ)^6

def localStrichartz (Q : ℝ → RayL2) (t₀ T : ℝ) : Prop :=
  ∀ a b : ℝ, t₀ < a → a < b → b < T →
    AEMeasurable (fun t => radialGradientSixth (Q t)) (volume.restrict (Icc a b)) ∧
    (∫⁻ t in Icc a b, (radialGradientSixth (Q t)) ^ (1/3 : ℝ)) < ⊤

/-- A quantitative two-sided rate, measured directly on the solution. -/
def quadraticRate (Q : ℝ → RayL2) (T : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ t in 𝓝[<] T,
    (∃ r : ℝ, 0 < r ∧ 1/2 ≤ probe (energyPrimitive (Q t)) r) ∧
    ∀ r : ℝ, 0 < r → 1/2 ≤ probe (energyPrimitive (Q t)) r →
      c*(T-t)^2 ≤ r ∧ r ≤ C*(T-t)^2

/-- Existence target: a strong radial energy trajectory solving the original
unforced equation, with a bounded critical norm and a finite singular time. -/
def existenceWithQuadraticRate : Prop :=
  ∃ t₀ T : ℝ, t₀ < T ∧ ∃ Q : ℝ → RayL2,
    (∀ t ∈ Ico t₀ T, ∀ᵐ r : ℝ, r ≤ 0 → Q t r = 0) ∧
    ContinuousOn Q (Ico t₀ T) ∧ satisfiesHartree Q t₀ T ∧ localStrichartz Q t₀ T ∧
    (∃ M : ℝ, ∀ t ∈ Ico t₀ T, ‖Q t‖ ≤ M) ∧
    (∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z)) ∧ quadraticRate Q T

private theorem primitive_bound (q : RayL2) {r : ℝ} (hr : 0 < r) :
    ‖energyPrimitive q r‖ ≤ Real.sqrt r * ‖q‖ := by
  let v : RayL2 := indicatorConstLp 2 (s := Ioc (0 : ℝ) r) measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (1 : ℂ)
  have hv : ‖v‖ = Real.sqrt r := by
    unfold v
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def, Real.volume_Ioc]
    simp [Real.sqrt_eq_rpow, ENNReal.toReal_ofReal hr.le]
  have hi : ⟪v,q⟫_ℂ = energyPrimitive q r :=
    L2.inner_indicatorConstLp_one measurableSet_Ioc _ _
  rw [← hi, ← hv]
  exact norm_inner_le_norm _ _

private def signal (l r : ℝ) : ℝ := bubbleMassField l r / Real.sqrt r

private theorem signal_identity {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    0 ≤ signal l r ∧ (signal l r)^2*(1+(l*r)^2)=l*r := by
  have hs := Real.sq_sqrt hl.le
  have ht := Real.sq_sqrt hr.le
  have hB := Real.sq_sqrt (show 0 ≤ 1+(l*r)^2 by positivity)
  unfold signal bubbleMassField bubble
  constructor
  · positivity
  · rw [div_pow, mul_pow, mul_pow, inv_pow,hs,ht,hB]
    field_simp

private theorem probe_error (p : ℂ) (hp : ‖p‖ = 1) (q : RayL2)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    |probe (fun x => p*(bubbleMassField l x : ℂ)+energyPrimitive q x) r - signal l r| ≤ ‖q‖ := by
  have hb : 0 ≤ bubbleMassField l r := by unfold bubbleMassField bubble; positivity
  have he := abs_norm_sub_norm_le (p*(bubbleMassField l r : ℂ)+energyPrimitive q r)
    (p*(bubbleMassField l r : ℂ))
  rw [add_sub_cancel_left,norm_mul,hp,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb] at he
  unfold probe signal
  rw [← sub_div,abs_div,abs_of_pos (Real.sqrt_pos.mpr hr), div_le_iff₀ (Real.sqrt_pos.mpr hr)]
  simpa only [mul_comm] using he.trans (primitive_bound q hr)

theorem fixed_tube_rate (p : ℂ) (hp : ‖p‖ = 1) (q : RayL2) (hq : ‖q‖ ≤ 1/8)
    {l : ℝ} (hl : 0 < l) :
    let F := fun r => p*(bubbleMassField l r : ℂ)+energyPrimitive q r
    1/2 ≤ probe F l⁻¹ ∧ ∀ r : ℝ, 0 < r → 1/2 ≤ probe F r → 1/9 ≤ l*r ∧ l*r ≤ 9 := by
  dsimp only
  constructor
  · have hi := signal_identity hl (inv_pos.mpr hl)
    rw [mul_inv_cancel₀ hl.ne'] at hi
    have hx := abs_le.mp (probe_error p hp q hl (inv_pos.mpr hl))
    have hv : 5/8 ≤ signal l l⁻¹ := by
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 5/8+signal l l⁻¹ by linarith [hi.1])]
    linarith [hx.1]
  · intro r hr h
    obtain ⟨h0,hi⟩ := signal_identity hl hr
    have hx := abs_le.mp (probe_error p hp q hl hr)
    have hb : 1/9 ≤ (signal l r)^2 := by
      have hs : 1/3 ≤ signal l r := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ signal l r+1/3 by linarith)]
    have prod := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1+(l*r)^2 by positivity)
    constructor
    · nlinarith [sq_nonneg (l*r)]
    · by_contra! hbig
      nlinarith [mul_pos (show 0 < l*r-9 by linarith) (mul_pos hl hr)]

#print axioms fixed_tube_rate
private theorem probe_le_local (q : RayL2) {r : ℝ} (hr : 0 < r) :
    probe (energyPrimitive q) r ≤ Real.sqrt (∫ x in Ioc (0:ℝ) r, ‖q x‖^2) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) r)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hm : MemLp (fun x => q x) (ENNReal.ofReal (2:ℝ)) μ := by
    simpa using (Lp.memLp q).mono_measure (Measure.restrict_le_self (μ:=volume) (s:=Ioc (0:ℝ) r))
  have H := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) Real.HolderConjugate.two_two
    (memLp_const (μ:=μ) (p:=ENNReal.ofReal (2:ℝ)) (1:ℂ)) hm
  have hu : μ.real univ = r := by
    simp [μ, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hr.le]
  have hbound : (∫ x, ‖q x‖ ∂μ) ≤ Real.sqrt r * Real.sqrt (∫ x, ‖q x‖^2 ∂μ) := by
    simpa [Real.sqrt_eq_rpow, hu, Real.rpow_two] using H
  unfold probe
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hr)).2
  rw [mul_comm]
  exact (norm_integral_le_integral_norm _).trans hbound

private theorem probe_perturb (q z : RayL2) {r : ℝ} (hr : 0 < r) :
    probe (energyPrimitive q) r ≤ ‖q-z‖ + probe (energyPrimitive z) r := by
  let v : RayL2 := indicatorConstLp 2 (s := Ioc (0 : ℝ) r) measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (1 : ℂ)
  have hp (w : RayL2) : ⟪v,w⟫_ℂ = energyPrimitive w r :=
    L2.inner_indicatorConstLp_one measurableSet_Ioc _ _
  have he : energyPrimitive q r = energyPrimitive (q-z) r + energyPrimitive z r := by
    simp only [← hp, inner_sub_right, sub_add_cancel]
  unfold probe
  rw [he, div_le_iff₀ (Real.sqrt_pos.mpr hr), add_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hr).ne']
  exact (norm_add_le _ _).trans (add_le_add (by simpa only [mul_comm] using primitive_bound (q-z) hr) le_rfl)

/-- For strong convergence, all normalized primitive probes at shrinking
positive radii vanish, including radii that vary with the trajectory. -/
theorem shrinking_probe_of_strong_limit {Q : ℝ → RayL2} {z : RayL2} {T : ℝ} {x : ℝ → ℝ}
    (hQ : Tendsto Q (𝓝[<] T) (𝓝 z)) (hx : Tendsto x (𝓝[<] T) (𝓝 0))
    (hp : ∀ᶠ t in 𝓝[<] T, 0 < x t) :
    Tendsto (fun t => probe (energyPrimitive (Q t)) (x t)) (𝓝[<] T) (𝓝 0) := by
  have hm : Tendsto (fun t => volume (Ioc (0:ℝ) (x t))) (𝓝[<] T) (𝓝 0) := by
    simpa only [Real.volume_Ioc, sub_zero, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx)
  have hz := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
  have hs := hz.tendsto_setIntegral_nhds_zero (s:=fun t => Ioc (0:ℝ) (x t)) hm
  have hE : Tendsto (fun t => ‖Q t-z‖) (𝓝[<] T) (𝓝 0) := by
    simpa using (hQ.sub (tendsto_const_nhds (x := z))).norm
  apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  · filter_upwards [hp] with t ht
    exact (probe_perturb (Q t) z ht).trans (add_le_add le_rfl (probe_le_local z ht))
  · simpa using hE.add (Real.continuous_sqrt.continuousAt.tendsto.comp hs)

/-- A trajectory with the stated quadratic concentration rate has no
strong terminal energy limit. -/
theorem quadratic_rate_no_strong_limit {Q : ℝ → RayL2} {T : ℝ} (h : quadraticRate Q T)
    (z : RayL2) : ¬ Tendsto Q (𝓝[<] T) (𝓝 z) := by
  classical
  rintro hQ
  obtain ⟨c,C,hc,hcC,hrate⟩ := h
  let x := fun t => Classical.epsilon (fun r : ℝ => 0 < r ∧ 1/2 ≤ probe (energyPrimitive (Q t)) r)
  have hx : ∀ᶠ t in 𝓝[<] T, (0 < x t ∧ 1/2 ≤ probe (energyPrimitive (Q t)) (x t)) ∧
        x t ≤ C*(T-t)^2 := by
    filter_upwards [hrate] with t ht
    have hw : 0 < x t ∧ 1/2 ≤ probe (energyPrimitive (Q t)) (x t) := Classical.epsilon_spec ht.1
    exact ⟨hw,(ht.2 _ hw.1 hw.2).2⟩
  have htime : Tendsto (fun t : ℝ => C*(T-t)^2) (𝓝[<] T) (𝓝 0) := by
    have hct : Continuous (fun t : ℝ => C*(T-t)^2) := by fun_prop
    simpa using hct.continuousAt.continuousWithinAt (s:=Iio T) (x:=T) |>.tendsto
  have hxt := squeeze_zero' (hx.mono fun _ h0 => h0.1.1.le) (hx.mono fun _ h0 => h0.2) htime
  have hz := shrinking_probe_of_strong_limit hQ hxt (hx.mono fun _ h0 => h0.1.1)
  have hcontra : (1/2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hz
    (hx.mono fun _ h0 => h0.1.2)
  norm_num at hcontra

/-- An eventual critical-energy tube of radius 1/8 at inverse width
(T-t)^(-2) yields a measured quadratic concentration rate and forbids
strong energy continuation. -/
theorem quadratic_tube_rate_and_nonextension {Q : ℝ → RayL2} {T : ℝ}
    (htube : ∀ᶠ t in 𝓝[<] T, ∃ (p : ℂ) (e : RayL2), ‖p‖ = 1 ∧ ‖e‖ ≤ 1/8 ∧
       ∀ r : ℝ, 0 < r → energyPrimitive (Q t) r =
         p*(bubbleMassField ((T-t)^2)⁻¹ r : ℂ) + energyPrimitive e r) :
    quadraticRate Q T ∧ ∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z) := by
  have hrate : quadraticRate Q T := by
    refine ⟨1/9,9,by norm_num,by norm_num,?_⟩
    filter_upwards [htube, self_mem_nhdsWithin] with t ht htT
    have hpos : 0 < (T-t)^2 := sq_pos_of_pos (sub_pos.mpr (show t < T from htT))
    obtain ⟨p,e,hp,he,hF⟩ := ht
    obtain ⟨h1,h2⟩ := fixed_tube_rate p hp e he (inv_pos.mpr hpos)
    constructor
    · refine ⟨(T-t)^2,hpos,?_⟩
      simpa only [probe, hF _ hpos, inv_inv] using h1
    · intro r hr hprobe
      unfold probe at hprobe
      rw [hF r hr] at hprobe
      obtain ⟨hlo,hhi⟩ := h2 r hr hprobe
      rw [← div_eq_inv_mul] at hlo hhi
      exact ⟨(le_div_iff₀ hpos).mp hlo,(div_le_iff₀ hpos).mp hhi⟩
  exact ⟨hrate,quadratic_rate_no_strong_limit hrate⟩

#print axioms shrinking_probe_of_strong_limit
#print axioms quadratic_rate_no_strong_limit
#print axioms quadratic_tube_rate_and_nonextension

end HBL.TypeIIDynamicSelection.QuadraticTypeII
