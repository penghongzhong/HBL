import HBL.WeightedVolterraProfileBridge
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! Smallness of a spreading fixed terminal energy on a positive observation
annulus. The energy coordinates are precisely q=(r f)' in half-line L². -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.AnnularTerminalEnergy
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

/-- The canonical representative at positive radius. -/
def trace (q : RadialDotH1) (r : ℝ) : ℝ := (∫ x in Ioc (0:ℝ) r, q x) / r

private def mass (q : RadialDotH1) (r : ℝ) : ℝ := ∫ x in Ioc (0:ℝ) r, (q x)^2

private theorem sqint (q : RadialDotH1) : Integrable (fun x => (q x)^2) halfLineMeasure :=
  (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable q)).1 (Lp.memLp q)

private theorem total (q : RadialDotH1) : (∫ x in Ioi (0:ℝ), (q x)^2) = ‖q‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  change (q x)^2 = q x * q x
  ring

private theorem mass_le_total (q : RadialDotH1) (r : ℝ) : mass q r ≤ ‖q‖^2 := by
  rw [← total]
  exact setIntegral_mono_set (sqint q) (.of_forall fun x => sq_nonneg _) (ae_of_all _ fun x hx => hx.1)

private theorem mass_mono (q : RadialDotH1) {a b : ℝ} (h : a ≤ b) : mass q a ≤ mass q b := by
  have hi : IntegrableOn (fun x => (q x)^2) (Ioi (0:ℝ)) := sqint q
  have hi' : IntegrableOn (fun x => (q x)^2) (Ioc (0:ℝ) b) := hi.mono_set Ioc_subset_Ioi_self
  apply setIntegral_mono_set hi' (.of_forall fun x => sq_nonneg _)
  exact ae_of_all _ fun _ hx => ⟨hx.1,hx.2.trans h⟩

private theorem prefix_positive (r : ℝ) : Ioc (0:ℝ) r ⊆ Ioi 0 := fun _ hr => hr.1

private theorem mass_tendsto (q : RadialDotH1) {x : ℝ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun s => mass q (x s)) atTop (𝓝 0) := by
  have hm : Tendsto (fun s => halfLineMeasure (Ioc (0:ℝ) (x s))) atTop (𝓝 0) := by
    have hfun (t : ℝ) : halfLineMeasure (Ioc (0:ℝ) t) = ENNReal.ofReal t := by
      rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
        Real.volume_Ioc, sub_zero]
    simpa only [hfun, ENNReal.ofReal_zero, Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx)
  have ht := (sqint q).tendsto_setIntegral_nhds_zero (s := fun t => Ioc (0:ℝ) (x t)) hm
  simpa only [Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, mass] using ht

private theorem primitive_sq (q : RadialDotH1) {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioc (0:ℝ) r, q x)^2 ≤ r * mass q r := by
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) r)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hme : MemLp (fun x => q x) 2 μ :=
    (Lp.memLp q).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  let p := hme.toLp _
  let v := (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _
  have hi : inner ℝ v p = ∫ x in Ioc (0:ℝ) r, q x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hme.coeFn_toLp, (memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp] with x hx hy
    change inner ℝ (v x) (p x) = q x
    rw [hx,hy]
    change q x * 1 = q x
    ring
  have hp : ‖p‖^2 = mass q r := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hme.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖^2 = r := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ x, (1:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [(memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp] with x hx
        rw [hx,real_inner_self_eq_norm_sq]
        norm_num
      _ = r := by
        change (∫ _ in Ioc (0:ℝ) r, (1:ℝ)) = r
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hr.le,sub_zero,smul_eq_mul,mul_one]
  have H := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v p) 2
  rw [sq_abs,hi,mul_pow,hv,hp] at H
  exact H

private theorem trace_sq (q : RadialDotH1) {r : ℝ} (hr : 0 < r) :
    r*(trace q r)^2 ≤ mass q r := by
  have h := primitive_sq q hr
  unfold trace
  rw [div_pow]
  rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hr)]
  nlinarith only [mul_le_mul_of_nonneg_left h hr.le]


private theorem dilation_mem (ell : ℝ) (he : 0 < ell) (q : RadialDotH1) :
    MemLp (fun x => Real.sqrt ell * q (ell*x)) 2 halfLineMeasure := by
  have hm : Measurable (fun x : ℝ => q (ell*x)) :=
    (Lp.stronglyMeasurable q).measurable.comp (measurable_const.mul measurable_id)
  have hi := (integrableOn_Ioi_comp_mul_left_iff (fun x => (q x)^2) 0 he).2
    (by rw [mul_zero]; exact sqint q)
  apply (memLp_two_iff_integrable_sq (measurable_const.mul hm).aestronglyMeasurable).2
  change Integrable (fun x => (Real.sqrt ell * q (ell*x))^2) (volume.restrict (Ioi 0))
  simpa only [mul_pow,Real.sq_sqrt he.le] using hi.const_mul ell

/-- Critical spreading by ell = 1/λ on the actual energy coordinate. -/
def spread (ell : ℝ) (he : 0 < ell) (q : RadialDotH1) : RadialDotH1 :=
  (dilation_mem ell he q).toLp _

private theorem spread_ae {ell : ℝ} (he : 0 < ell) (q : RadialDotH1) :
    (spread ell he q : ℝ → ℝ) =ᵐ[halfLineMeasure] fun x => Real.sqrt ell*q (ell*x) :=
  (dilation_mem ell he q).coeFn_toLp

theorem spread_norm (ell : ℝ) (he : 0 < ell) (q : RadialDotH1) :
    ‖spread ell he q‖ = ‖q‖ := by
  have eq : ‖spread ell he q‖^2 = ‖q‖^2 := by
    rw [← total, ← total]
    calc
      _ = ∫ x in Ioi (0:ℝ), ell * (q (ell*x)) ^2 := by
        apply integral_congr_ae
        filter_upwards [spread_ae he q] with x hx
        rw [hx,mul_pow,Real.sq_sqrt he.le]
      _ = _ := by
        rw [integral_const_mul,integral_comp_mul_left_Ioi (fun x => (q x)^2) 0 he]
        simp [he.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

private theorem mass_spread (ell : ℝ) (he : 0 < ell) (q : RadialDotH1) (r : ℝ) (hr : 0 ≤ r) :
    mass (spread ell he q) r = mass q (ell*r) := by
  have ha := ae_restrict_of_ae_restrict_of_subset (prefix_positive r)
    (spread_ae he q)
  unfold mass
  calc
    _ = ∫ x in Ioc (0:ℝ) r, ell*(q (ell*x))^2 := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [hx,mul_pow,Real.sq_sqrt he.le]
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hr,
        ← intervalIntegral.integral_of_le (mul_nonneg he.le hr)]
      simpa only [smul_eq_mul,mul_zero] using
        (intervalIntegral.smul_integral_comp_mul_left (fun x => (q x)^2) ell (a := 0) (b := r))

theorem trace_spread (ell : ℝ) (he : 0 < ell) (q : RadialDotH1) (r : ℝ) (hr : 0 < r) :
    trace (spread ell he q) r = Real.sqrt ell * trace q (ell*r) := by
  have ha := ae_restrict_of_ae_restrict_of_subset (prefix_positive r)
    (spread_ae he q)
  unfold trace
  rw [integral_congr_ae ha, integral_const_mul, ← intervalIntegral.integral_of_le hr.le,
    ← intervalIntegral.integral_of_le (mul_nonneg he.le hr.le)]
  rw [intervalIntegral.integral_comp_mul_left _ he.ne',mul_zero,smul_eq_mul]
  ring

theorem trace_smooth (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hmem : MemLp (deriv (radialU f)) 2 halfLineMeasure) {r : ℝ} (hr : 0 < r) :
    trace (smoothToRadialDotH1 f hmem) r = f r := by
  rw [trace,integral_Ioc_eq_integral_Ioo,smoothToRadialDotH1_integral_Ioo f hf hmem r hr.le]
  change r*f r/r = f r
  exact mul_div_cancel_left₀ _ hr.ne'

/-- For an actual smooth finite-energy orbit the trace and radial derivative
identifications used below follow from the project's concrete coordinate. -/
theorem smooth_annulus_jets (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hmem : MemLp (deriv (radialU f)) 2 halfLineMeasure) :
    ∀ᵐ r ∂volume.restrict (Ioc (1:ℝ) 2),
      f r = trace (smoothToRadialDotH1 f hmem) r ∧
      smoothToRadialDotH1 f hmem r = f r + r * deriv f r := by
  have hs : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun r hr => zero_lt_one.trans hr.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (smoothToRadialDotH1_ae f hmem),
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hq hr
  exact ⟨(trace_smooth f hf hmem (hs hr)).symm,hq.trans (radialU_deriv f hf r)⟩

private theorem local_int (q : RadialDotH1) (r : ℝ) :
    IntegrableOn (fun x => q x) (Ioc (0:ℝ) r) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) r)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hm : MemLp (fun x => q x) 2 μ :=
    (Lp.memLp q).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  exact hm.integrable (by norm_num)

private theorem trace_add (p q : RadialDotH1) (r : ℝ) :
    trace (p+q) r = trace p r + trace q r := by
  unfold trace
  have h := ae_restrict_of_ae_restrict_of_subset (prefix_positive r)
    (Lp.coeFn_add p q)
  rw [integral_congr_ae h]
  change (∫ x in Ioc (0:ℝ) r, p x + q x) / r = _
  rw [integral_add (local_int p r) (local_int q r),add_div]

private theorem trace_bound (q : RadialDotH1) {r : ℝ} (hr : 1 ≤ r) :
    |trace q r| ≤ ‖q‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  have H := (trace_sq q (zero_lt_one.trans_le hr)).trans (mass_le_total q r)
  exact (le_mul_of_one_le_left (sq_nonneg _) hr).trans H

/-- Convergence of the genuine error coordinate of §2.14 forces local uniform
convergence even when the fixed terminal component is an arbitrary nonzero
radial energy object. The second conclusion bounds the actual full energy
coordinate, hence also the gradient on each subannulus. -/
theorem terminal_recovery (V : ℝ → RadialDotH1) (W eta : RadialDotH1)
    (ell : ℝ → ℝ) (he : ∀ s, 0 < ell s) (hlim : Tendsto ell atTop (𝓝 0))
    (henergy : Tendsto (fun s => V s - W - spread (ell s) (he s) eta) atTop (𝓝 0)) :
    (∀ eps : ℝ, 0 < eps → ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2,
      |trace (V s) r - trace W r| < eps) ∧
    (∀ᶠ s in atTop, ‖V s‖ ≤ 1+‖W‖+‖eta‖) := by
  let E := fun s => V s - W - spread (ell s) (he s) eta
  have hE : Tendsto (fun s => ‖E s‖) atTop (𝓝 0) := by simpa using henergy.norm
  have hid (s) : V s = E s + spread (ell s) (he s) eta + W := by dsimp [E]; abel
  constructor
  · intro eps hp
    have hm := mass_tendsto eta (x := fun s => ell s * 2) (by simpa using hlim.mul_const 2)
    have hsmall : 0 < (eps/2)^2 := sq_pos_of_pos (by positivity)
    filter_upwards [hE.eventually_lt_const (by positivity : 0 < eps/2),
      hm.eventually_lt_const hsmall] with s hs hmass
    intro r hr
    have htrace := trace_sq (spread (ell s) (he s) eta) (zero_lt_one.trans_le hr.1)
    have hloc := (mass_mono (spread (ell s) (he s) eta) hr.2).trans_eq
      (mass_spread (ell s) (he s) eta 2 (by norm_num))
    have hsp : |trace (spread (ell s) (he s) eta) r| < eps/2 := by
      apply (sq_lt_sq₀ (abs_nonneg _) (by positivity : 0 ≤ eps/2)).mp
      rw [sq_abs]
      exact ((le_mul_of_one_le_left (sq_nonneg _) hr.1).trans (htrace.trans hloc)).trans_lt hmass
    rw [hid s,trace_add,trace_add,add_sub_cancel_right]
    exact (abs_add_le _ _).trans_lt (by linarith [trace_bound (E s) hr.1])
  · filter_upwards [hE.eventually_lt_const zero_lt_one] with s hs
    rw [hid s]
    have H := (norm_add_le (E s + spread (ell s) (he s) eta) W).trans
      (add_le_add (norm_add_le (E s) (spread (ell s) (he s) eta)) (le_refl ‖W‖))
    rw [spread_norm] at H
    linarith


/-- An energy representative gives a quantitative shell bound for the
physical radial derivative r f', using only its genuine local defining jet. -/
theorem shell_gradient_le (q : RadialDotH1) (f : ℝ → ℝ)
    (hjet : ∀ᵐ r ∂volume.restrict (Ioc (1:ℝ) 2),
      f r = trace q r ∧ q r = f r + r * deriv f r) :
    (∫ r in Ioc (1:ℝ) 2, r^2*(deriv f r)^2) ≤ 4*‖q‖^2 := by
  let μ : Measure ℝ := volume.restrict (Ioc (1:ℝ) 2)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hsub : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun _ h => zero_lt_one.trans h.1
  have ha : IntegrableOn (fun r => (q r)^2) (Ioi (0:ℝ)) := sqint q
  have hsq : Integrable (fun r => (q r)^2) μ := ha.mono_set hsub
  have hf : (∫ r, (q r)^2 ∂μ) ≤ ‖q‖^2 := by
    rw [← total]; exact setIntegral_mono_set ha (.of_forall fun x => sq_nonneg _) (ae_of_all _ hsub)
  have hp : ∀ᵐ r ∂μ, r^2 * (deriv f r)^2 ≤ 2*(q r)^2 + 2*‖q‖^2 := by
    filter_upwards [hjet,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r h hr
    have hv := pow_le_pow_left₀ (abs_nonneg _) (trace_bound q hr.1.le) 2
    rw [sq_abs, ← h.1] at hv
    have iden : r*deriv f r = q r - f r := by linarith [h.2]
    rw [← mul_pow,iden]
    nlinarith only [hv,sq_nonneg (q r + f r)]
  have hi : Integrable (fun r => 2*(q r)^2 + 2*‖q‖^2) μ :=
    (hsq.const_mul 2).add (integrable_const _)
  calc
    _ ≤ ∫ r, (2*(q r)^2 + 2*‖q‖^2) ∂μ :=
      integral_mono_of_nonneg (.of_forall fun _ => by positivity) hi hp
    _ = 2*(∫ r, (q r)^2 ∂μ) + 2*‖q‖^2 := by
      rw [integral_add (hsq.const_mul 2) (integrable_const _), integral_const_mul]
      change _ + (∫ _ in Ioc (1:ℝ) 2, 2 * ‖q‖ ^ 2) = _
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num),smul_eq_mul]
      ring
    _ ≤ _ := by linarith

/-- On the shorter cutoff interval, the physical derivative has an L¹ bound
entirely in terms of the given radial Dirichlet energy coordinate. -/
theorem inner_shell_variation_le (q : RadialDotH1) (f : ℝ → ℝ)
    (hjet : ∀ᵐ r ∂volume.restrict (Ioc (1:ℝ) 2),
      f r = trace q r ∧ q r = f r + r * deriv f r) :
    (∫ r in Ioc (5/4:ℝ) (7/4), |deriv f r|) ≤ 2*‖q‖ := by
  let J := Ioc (5/4:ℝ) (7/4)
  let μ := volume.restrict J
  have : IsFiniteMeasure μ := by dsimp [μ,J]; infer_instance
  have hsub : J ⊆ Ioc (1:ℝ) 2 := by intro r hr; exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hsub' : J ⊆ Ioi 0 := fun r hr => zero_lt_one.trans (hsub hr).1
  have qmem : MemLp (fun r => q r) 2 μ :=
    (Lp.memLp q).mono_measure (Measure.restrict_mono hsub' le_rfl)
  have hi : Integrable (fun r => |q r|) μ := (qmem.integrable (by norm_num)).abs
  have hmass : (∫ r, (q r)^2 ∂μ) ≤ ‖q‖^2 := by
    rw [← total]; exact setIntegral_mono_set (sqint q) (.of_forall fun x => sq_nonneg _) (ae_of_all _ hsub')
  have hlen (C : ℝ) : (∫ _, C ∂μ) = C/2 := by
    change (∫ _ in Ioc (5/4:ℝ) (7/4), C) = _
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num),smul_eq_mul]
    ring
  have hq : (∫ r, |q r| ∂μ) ≤ ‖q‖ := by
    have hc := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
      (f := fun _ : ℝ => (1:ℝ)) (g := fun x => q x) (by simpa using (memLp_const (μ := μ) (p := 2) (1:ℝ)))
      (by simpa using qmem)
    simp only [norm_one,one_mul,Real.rpow_two,one_pow,Real.norm_eq_abs,sq_abs] at hc
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,hlen] at hc
    have hc1 : Real.sqrt (1/2) ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
    have hc2 := Real.sqrt_le_sqrt hmass
    rw [Real.sqrt_sq (norm_nonneg _)] at hc2
    exact hc.trans ((mul_le_mul hc1 hc2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hpt : ∀ᵐ r ∂μ, |deriv f r| ≤ |q r| + ‖q‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hjet,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (5/4:ℝ)) (b := 7/4))] with r hr hJ
    have h1 := (hsub hJ).1.le
    have heq : r * deriv f r = q r - f r := by linarith [hr.2]
    calc
      _ ≤ r * |deriv f r| := le_mul_of_one_le_left (abs_nonneg _) h1
      _ = |q r - f r| := by rw [← heq, abs_mul,abs_of_nonneg (zero_le_one.trans h1)]
      _ ≤ |q r| + |f r| := abs_sub _ _
      _ ≤ _ := by rw [hr.1]; exact add_le_add le_rfl (trace_bound q h1)
  calc
    _ ≤ ∫ r, (|q r| + ‖q‖) ∂μ := integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hi.add (integrable_const _)) hpt
    _ = (∫ r, |q r| ∂μ) + ‖q‖/2 := by rw [integral_add hi (integrable_const _),hlen]
    _ ≤ _ := by linarith [norm_nonneg q]

/-- Direct specialization to the zero-regular-radiation energy conclusion
of revised §2.14, allowing a nonzero fixed complex terminal algebraic term.
The two components converge uniformly to the actual bubble and zero on
[1,2]; the physical radial gradient of each component is bounded there. -/
theorem terminal_bubble_annulus (V : ℝ → ComplexRadialDotH1)
    (eta : ComplexRadialDotH1) (ell : ℝ → ℝ) (he : ∀ s, 0 < ell s)
    (hlim : Tendsto ell atTop (𝓝 0))
    (henergy : Tendsto (fun s => V s - (fullBubbleRadialEnergyL2,0) -
        (spread (ell s) (he s) eta.1,spread (ell s) (he s) eta.2)) atTop (𝓝 0))
    (u v : ℝ → ℝ → ℝ)
    (hu : ∀ s r, r ∈ Icc (1:ℝ) 2 → u s r = trace (V s).1 r)
    (hv : ∀ s r, r ∈ Icc (1:ℝ) 2 → v s r = trace (V s).2 r)
    (hdu : ∀ s, ∀ᵐ r ∂volume.restrict (Ioc (1:ℝ) 2), (V s).1 r = u s r + r*deriv (u s) r)
    (hdv : ∀ s, ∀ᵐ r ∂volume.restrict (Ioc (1:ℝ) 2), (V s).2 r = v s r + r*deriv (v s) r) :
    (∀ eps : ℝ, 0 < eps → ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2,
      |u s r - bubble r| < eps ∧ |v s r| < eps) ∧
    (∃ C : ℝ, ∀ᶠ s in atTop,
      (∫ r in Ioc (1:ℝ) 2, r^2*(deriv (u s) r)^2) +
      (∫ r in Ioc (1:ℝ) 2, r^2*(deriv (v s) r)^2) ≤ C) := by
  have hr0 : Tendsto (fun s => (V s).1 - fullBubbleRadialEnergyL2 - spread (ell s) (he s) eta.1) atTop (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.comp henergy
  have hi0 : Tendsto (fun s => (V s).2 - 0 - spread (ell s) (he s) eta.2) atTop (𝓝 0) :=
    continuous_snd.continuousAt.tendsto.comp henergy
  have h1 := terminal_recovery (fun s => (V s).1) fullBubbleRadialEnergyL2 eta.1 ell he hlim hr0
  have h2 := terminal_recovery (fun s => (V s).2) 0 eta.2 ell he hlim hi0
  constructor
  · intro eps hp
    filter_upwards [h1.1 eps hp,h2.1 eps hp] with s hR hI
    intro r hr
    have hb : trace fullBubbleRadialEnergyL2 r = bubble r := by
      rw [← smoothBubbleToRadialDotH1_eq]
      exact trace_smooth _ bubble_contDiff _ (zero_lt_one.trans_le hr.1)
    have hz : trace 0 r = 0 := by
      unfold trace
      have ha := ae_restrict_of_ae_restrict_of_subset
        (prefix_positive r) (Lp.coeFn_zero ℝ 2 halfLineMeasure)
      rw [integral_congr_ae ha]
      simp
    rw [hu s r hr,hv s r hr,← hb]
    exact ⟨hR r hr,by simpa only [hz,sub_zero] using hI r hr⟩
  · refine ⟨4*(1+‖fullBubbleRadialEnergyL2‖+‖eta.1‖)^2 + 4*(1+‖(0:RadialDotH1)‖+‖eta.2‖)^2,?_⟩
    filter_upwards [h1.2,h2.2] with s hR hI
    have hp (f : ℝ → ℝ) (q : RadialDotH1)
        (h : ∀ r ∈ Icc (1:ℝ) 2, f r = trace q r)
        (hj : ∀ᵐ r ∂volume.restrict (Ioc (1:ℝ) 2), q r = f r + r*deriv f r) :
        (∫ r in Ioc (1:ℝ) 2, r^2*(deriv f r)^2) ≤ 4*‖q‖^2 := by
      apply shell_gradient_le
      filter_upwards [hj,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hjet hr
      exact ⟨h r ⟨hr.1.le,hr.2⟩,hjet⟩
    exact add_le_add ((hp _ _ (hu s) (hdu s)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hR 2) (by norm_num)))
      ((hp _ _ (hv s) (hdv s)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hI 2) (by norm_num)))

#print axioms spread_norm
#print axioms trace_spread
#print axioms trace_smooth
#print axioms smooth_annulus_jets
#print axioms terminal_recovery
#print axioms inner_shell_variation_le
#print axioms shell_gradient_le
#print axioms terminal_bubble_annulus
end HBL.TypeIIDynamicSelection.AnnularTerminalEnergy
