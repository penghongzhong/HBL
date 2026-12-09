import HBL.TypeIIDynamicSelection.GaugedBubbleFarField
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Energy-space source estimate for the uncropped phased core up to the
parabolic matching radius in renormalized variables. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace HBL.TypeIIDynamicSelection.GaugedBubbleEnergySource
open HBL.Modulation HBL.Modulation.Monopole GaugedBubbleCore GaugePhysical GaugedBubbleFarField

private theorem bubble_jet (r : ℝ) :
    HasDerivAt bubble (-(r/(1+r^2))*bubble r) r := by
  have d : 0<1+r^2 := by positivity
  have ds : 0<Real.sqrt (1+r^2) := Real.sqrt_pos.mpr d
  have hj : HasDerivAt (fun x : ℝ => 1+x^2) (2*r) r := by
    convert ((hasDerivAt_id' r).pow 2).const_add 1 using 1
    norm_num
  have h := (hj.sqrt d.ne').inv ds.ne'
  apply h.congr_deriv
  dsimp [bubble]
  field_simp
  nlinarith only [congrArg (fun x : ℝ => r*x) (Real.sq_sqrt d.le)]

private theorem velocity_jet {r : ℝ} (hr : 0<r) : HasDerivAt coreVelocity (acceleration r) r := by
  have x := hasDerivAt_id' r
  have a := Real.hasDerivAt_arctan r
  apply ((((x.div_const 2).sub a).add ((hasDerivAt_const r (1:ℝ)).div x hr.ne')).sub
    (a.div (x.pow 2) (pow_ne_zero 2 hr.ne'))).congr_deriv
  dsimp [acceleration]
  field_simp
  ring

private theorem coefficient_jet (β : ℝ) {r : ℝ} (hr : 0<r) :
    HasDerivAt (coefficient β)
      (-(r^2/(1+r^2))*(coefficient β r/r) + (r*bubble r)*
       (β*(coreVelocity r/r)-β^2*(2*(coreVelocity r/r)*acceleration r+
        coreVelocity r/r+acceleration r))) r := by
  have d := velocity_jet hr
  have c := (bubble_jet r).mul (((core_phase_hasDerivAt hr).const_mul β).sub
    (((d.pow 2).add ((hasDerivAt_id' r).mul d)).const_mul (β^2)))
  apply c.congr_deriv
  dsimp [coefficient]
  field_simp
  ring

private theorem acceleration_limit :
    Tendsto acceleration atTop (𝓝 (1/2)) := by
  have a := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have z := tendsto_inv_atTop_zero (𝕜:=ℝ)
  have h := ((tendsto_const_nhds (x:=(1/2:ℝ)) (f:=atTop)).sub
    ((z.pow 2).const_mul 2)).add ((a.mul (z.pow 3)).const_mul 2)
  apply (show Tendsto _ atTop (𝓝 (1/2:ℝ)) from by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  dsimp only [acceleration]
  field_simp
  ring

/-- The signed first spatial derivative tends to the same coefficient as
the signed residual divided by radius. -/
theorem coefficient_deriv_limit (β : ℝ) :
    Tendsto (deriv (coefficient β)) atTop (𝓝 (β*(1-3*β)/4)) := by
  have a := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have u : Tendsto (fun r : ℝ => r*bubble r) atTop (𝓝 1) := by
    have h := Real.continuous_sin.continuousAt.tendsto.comp a
    rw [Real.sin_pi_div_two] at h
    simpa only [Function.comp_def,Real.sin_arctan,bubble,div_eq_mul_inv] using h
  have q : Tendsto (fun r : ℝ => r^2/(1+r^2)) atTop (𝓝 1) := by
    apply (show Tendsto _ atTop (𝓝 (1:ℝ)) from by simpa using u.pow 2).congr'
    filter_upwards with r
    simp only [bubble,mul_pow,inv_pow,Real.sq_sqrt (by positivity : 0≤1+r^2),div_eq_mul_inv]
  have h := (q.neg.mul (coefficient_limit β)).add
    (u.mul ((velocity_limit.const_mul β).sub
      (((((velocity_limit.const_mul 2).mul acceleration_limit).add velocity_limit).add
        acceleration_limit).const_mul (β^2))))
  convert h.congr' (f₂:=deriv (coefficient β)) (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (coefficient_jet β hr).deriv.symm) using 2
  ring

def matchedPhase (β t r : ℝ) : ℝ := (β/t)*corePhase r

theorem force_value (β : ℝ) {s r : ℝ} (hs : 0<s) (hr : 0<r) :
    phasedResidual (matchedPhase β) β s r =
      unitPhase (matchedPhase β s r) * ((coefficient β r/s^2 : ℝ):ℂ) := by
  have hb : HasDerivAt (fun t : ℝ => β/t) (-β/s^2) s := by
    apply ((hasDerivAt_const s β).div (hasDerivAt_id' s) hs.ne').congr_deriv
    ring
  unfold phasedResidual matchedPhase
  rw [gauged_bubble_residual _ hr hb]
  congr 2
  unfold coefficient
  field_simp
  ring

private theorem phase_deriv {p : ℝ → ℝ} {x a : ℝ} (h : HasDerivAt p a x) :
    HasDerivAt (fun y => unitPhase (p y)) (unitPhase (p x) * Complex.I * (a:ℂ)) x := by
  have H := (Complex.hasDerivAt_exp _).comp x (h.ofReal_comp.mul_const Complex.I)
  exact H.congr_deriv (by dsimp [unitPhase]; ring)

theorem force_deriv_le (β : ℝ) {s r : ℝ} (hs : 0<s) (hr : 0<r) :
    s^2*‖deriv (phasedResidual (matchedPhase β) β s) r‖ ≤
      |β/s*coreVelocity r| * |coefficient β r| + |deriv (coefficient β) r| := by
  have hg := phase_deriv ((core_phase_hasDerivAt hr).const_mul (β/s))
  have hc := (coefficient_jet β hr).differentiableAt.hasDerivAt
  have hf := (hg.mul ((hc.div_const (s^2)).ofReal_comp)).congr_of_eventuallyEq
    (f₁:=phasedResidual (matchedPhase β) β s) (by
      filter_upwards [Ioi_mem_nhds hr] with x hx using force_value β hs hx)
  rw [hf.deriv]
  calc
    _ ≤ s^2*(‖unitPhase (β/s*corePhase r)*Complex.I*((β/s*coreVelocity r:ℝ):ℂ)*
        ((coefficient β r/s^2:ℝ):ℂ)‖ +
        ‖unitPhase (β/s*corePhase r)*((deriv (coefficient β) r/s^2:ℝ):ℂ)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le ..) (sq_nonneg s)
    _ = _ := by
      simp only [norm_mul,unitPhase,Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,
        neg_zero,Real.exp_zero,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_mul,abs_div,abs_of_pos hs,abs_of_nonneg (sq_nonneg s)]
      field_simp

/-- The scaled gradient of the genuine Hartree residual stays uniformly
bounded throughout the matching region r² ≤ s, away from a fixed ball. -/
theorem matching_gradient_bound :
    ∃ R : ℝ, 0<R ∧ ∀ {r s : ℝ}, R≤r → r^2≤s →
      s^2*‖deriv (phasedResidual (matchedPhase (2/3)) (2/3) s) r‖ ≤ 2 := by
  have dv := velocity_limit.abs
  have cf := (coefficient_limit (2/3)).abs
  have dc := (coefficient_deriv_limit (2/3)).abs
  norm_num at dv cf dc
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((((tendsto_order.1 dv).2 1 (by norm_num)).and ((tendsto_order.1 cf).2 1 (by norm_num))).and
      ((tendsto_order.1 dc).2 1 (by norm_num)))
  refine ⟨max L 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro r s hr hrs
  have rp : 0<r := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hr)
  have sp : 0<s := (sq_pos_of_pos rp).trans_le hrs
  obtain ⟨⟨hD,hC⟩,hdC⟩ := hL r ((le_max_left _ _).trans hr)
  change |coreVelocity r/r|<1 at hD
  change |coefficient (2/3) r/r|<1 at hC
  rw [abs_div,abs_of_pos rp,div_lt_one rp] at hD hC
  apply (force_deriv_le (2/3) sp rp).trans
  rw [abs_mul,abs_of_pos (by positivity : 0<2/3/s)]
  have prod := mul_le_mul hD.le hC.le (abs_nonneg _) rp.le
  have weighted := mul_le_mul_of_nonneg_left prod (show 0≤2/3/s by positivity)
  have hs' : (2/3/s)*(r*r)≤1 := by
    rw [div_mul_eq_mul_div,div_le_one sp]
    nlinarith [sq_nonneg r]
  change |deriv (coefficient (2/3)) r|<1 at hdC
  linarith [mul_assoc (2/3/s) |coreVelocity r| |coefficient (2/3) r|]

def gradientDensity (s r : ℝ) : ℝ :=
  (r*‖deriv (phasedResidual (matchedPhase (2/3)) (2/3) s) r‖)^2

/-- A time-integrable envelope for the genuine radial gradient norm over
the growing region between a fixed radius and sqrt(s). The numerator
and derivatives are those of the original renormalized Hartree residual. -/
theorem matching_energy_source :
    ∃ R : ℝ, 0<R ∧
      IntegrableOn (fun s : ℝ => 2*s^(-(5/4):ℝ)) (Ioi (R^2)) ∧
      ∀ s : ℝ, R^2≤s →
        IntervalIntegrable (gradientDensity s) volume R (Real.sqrt s) ∧
        Real.sqrt (∫ r in R..Real.sqrt s, gradientDensity s r) ≤ 2*s^(-(5/4):ℝ) := by
  obtain ⟨R,rp,bound⟩ := matching_gradient_bound
  refine ⟨R,rp,(integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/4:ℝ)< -1)
    (sq_pos_of_pos rp)).const_mul 2,?_⟩
  intro s hs
  have sp := (sq_pos_of_pos rp).trans_le hs
  have order : R≤Real.sqrt s := (Real.le_sqrt (by positivity : 0≤R) sp.le).2 hs
  have bm (r : ℝ) (hr : r∈Icc R (Real.sqrt s)) : gradientDensity s r ≤ 4/s^3 := by
    have rr := rp.trans_le hr.1
    have rs : r^2≤s := (Real.le_sqrt rr.le sp.le).1 hr.2
    have g := bound hr.1 rs
    let d := ‖deriv (phasedResidual (matchedPhase (2/3)) (2/3) s) r‖
    have gd : d≤2/s^2 := (le_div_iff₀ (sq_pos_of_pos sp)).2 (by simpa only [mul_comm] using g)
    have d0 : 0≤d := norm_nonneg _
    change (r*d)^2≤_
    calc
      _ = r^2*d^2 := mul_pow _ _ _
      _ ≤ s*(2/s^2)^2 := mul_le_mul rs (pow_le_pow_left₀ d0 gd 2)
        (sq_nonneg d) sp.le
      _ = _ := by field_simp; norm_num
  have hi : IntervalIntegrable (gradientDensity s) volume R (Real.sqrt s) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le order]
    have hm : Measurable (gradientDensity s) := by unfold gradientDensity; fun_prop
    apply IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable (4/s^3)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤gradientDensity s r from sq_nonneg _)]
    exact bm r (Ioc_subset_Icc_self hr)
  refine ⟨hi,?_⟩
  have h := intervalIntegral.integral_mono_on order hi
    (g:=fun _ : ℝ => 4/s^3) intervalIntegrable_const bm
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  have hpow : Real.sqrt s/s^3 = (s^(-(5/4):ℝ))^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast s 3,← Real.rpow_sub sp,
      ← Real.rpow_natCast (s^(-(5/4):ℝ)) 2,← Real.rpow_mul sp.le]
    norm_num
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · calc
      _ ≤ (Real.sqrt s-R)*(4/s^3) := h
      _ ≤ Real.sqrt s*(4/s^3) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ rp.le) (by positivity)
      _ = (2*s^(-(5/4):ℝ))^2 := by rw [mul_pow,← hpow]; ring

#print axioms matching_energy_source
#print axioms coefficient_deriv_limit
#print axioms matching_gradient_bound
end HBL.TypeIIDynamicSelection.GaugedBubbleEnergySource
