import Mathlib

/-! R28: exact numerical spectral bounds, the revised exponent ledger,
and the relative-rate inference on actual normed spaces. This is not
the existence theorem. The analytic construction and its interfaces
must be supplied by M1--M5; no new axiom is introduced. -/

open Filter MeasureTheory
open scoped Topology

namespace HBL.V7.R28
noncomputable section

def plusEigen (n : ℕ) : ℝ :=
  4*(n:ℝ)*((n:ℝ)+2)-6-12/((n:ℝ)+1)

def minusEigen (n : ℕ) : ℝ := 4*(n:ℝ)*((n:ℝ)+2)

def dirichletEigen (n : ℕ) : ℝ := 4*(n:ℝ)*((n:ℝ)+2)+3

theorem plus_modes : plusEigen 0 = -18 ∧ plusEigen 1 = 0 := by
  norm_num [plusEigen]

theorem plus_gap (n : ℕ) (hn : 2 ≤ n) :
    (22/35:ℝ)*dirichletEigen n ≤ plusEigen n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)+1 := by positivity
  have hrec : 12/((n:ℝ)+1) ≤ (4:ℝ) := by
    apply (div_le_iff₀ hd).2
    linarith
  have hprod : (8:ℝ) ≤ (n:ℝ)*((n:ℝ)+2) := by
    nlinarith [sq_nonneg ((n:ℝ)-2)]
  unfold dirichletEigen plusEigen
  nlinarith

theorem minus_gap (n : ℕ) (hn : 1 ≤ n) :
    (4/5:ℝ)*dirichletEigen n ≤ minusEigen n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hprod : (3:ℝ) ≤ (n:ℝ)*((n:ℝ)+2) := by
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  unfold dirichletEigen minusEigen
  nlinarith

theorem exponent_ledger :
    (27/25:ℝ)-3/4 > 0 ∧
    2*(27/25:ℝ)-3/2 > 0 ∧
    (25/12:ℝ)-1-27/25 > 0 ∧
    (5/4:ℝ)-27/25 > 0 ∧
    (83/100:ℝ)+1/2-5/4 > 0 ∧
    2*(83/100:ℝ)-5/4 > 0 ∧
    (83/100:ℝ)+1/2-27/25 > 0 ∧
    2*(83/100:ℝ)-27/25 > 0 ∧
    (1001/1000:ℝ)-2/3 > 0 ∧
    2*(1001/1000:ℝ)-1-1001/1000 > 0 ∧
    (5/4:ℝ)+83/100-1-1001/1000 > 0 ∧
    (5/4:ℝ)-1 > 0 ∧
    (83/100:ℝ)+(79/500)*(8-1/2)-1-1001/1000 > 0 ∧
    (27/25:ℝ)+(79/500)/2-1001/1000 > 0 ∧
    (25/12:ℝ)-1-1001/1000 > 0 ∧
    (83/100:ℝ) > 0 ∧
    2*(27/25:ℝ)-79/500 = 2*(1001/1000:ℝ) := by
  norm_num

def rateConstant : ℝ := 3 * Real.sqrt 5 * Real.pi / 8

theorem rateConstant_pos : 0 < rateConstant := by
  unfold rateConstant
  positivity

theorem rateConstant_sq : rateConstant^2 = 45*Real.pi^2/64 := by
  unfold rateConstant
  calc
    _ = (9/64:ℝ) * (Real.sqrt 5)^2 * Real.pi^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]; ring

/-- Actual three-dimensional Haar scaling of the squared L2 norm of
a rescaled Laplacian. For a smooth spatial field the relation between
the two Laplacians is proved by Item14CartesianScaling.lap_scale;
weak Sobolev extension is a separate analytic task. -/
abbrev X := EuclideanSpace ℝ (Fin 3)

theorem lap_energy_scale (l : ℝ) (hl : 0 < l) (f : X → ℂ) :
    (∫ x : X, ‖(Real.sqrt l : ℂ) * (l : ℂ)^2 * f (l • x)‖^2) =
      l^2 * (∫ x : X, ‖f x‖^2) := by
  have hs : ∀ x : X, ‖(Real.sqrt l : ℂ) * (l : ℂ)^2 * f (l • x)‖^2 =
      l^5 * ‖f (l • x)‖^2 := by
    intro x
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg l), abs_of_pos hl, mul_pow]
    rw [Real.sq_sqrt hl.le]
    ring
  simp_rw [hs]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg
    (volume : Measure X) (fun x : X => ‖f x‖^2) l (hR := hl.le)]
  have hd : Module.finrank ℝ X = 3 := by simp [X]
  rw [hd, smul_eq_mul]
  field_simp [hl.ne']

/-- M6 terminal inference: once the scaled Laplacian relation and
convergence are supplied, no absolute second-order trace is needed. -/
theorem relative_rate {α E : Type*} [NormedAddCommGroup E] {L : Filter α}
    (w : E) (q : α → E) (τ n : α → ℝ)
    (hw : ‖w‖ = rateConstant)
    (hq : Tendsto q L (𝓝 0))
    (hscale : ∀ᶠ i in L, τ i ^ 2 * n i = ‖w + q i‖) :
    Tendsto (fun i => τ i ^ 2 * n i) L (𝓝 rateConstant) := by
  have h : Tendsto (fun i => ‖w + q i‖) L (𝓝 ‖w‖) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hq).norm
  rw [hw] at h
  exact h.congr' (hscale.mono fun i hi => hi.symm)

#print axioms plus_modes
#print axioms plus_gap
#print axioms minus_gap
#print axioms exponent_ledger
#print axioms rateConstant_pos
#print axioms rateConstant_sq
#print axioms lap_energy_scale
#print axioms relative_rate
end
end HBL.V7.R28


/-! R29: independently evaluate the actual ground-state Laplacian
profile's L2 integral, with no premise giving the numerical integral.
The identification with the distributional Laplacian of the bubble
and physical Sobolev pullback are separate from this integral certificate. -/
open Set
open scoped RealInnerProductSpace
namespace HBL.V7.R28
noncomputable section

def rationalTerm (n : ℕ) (x : ℝ) : ℝ := x / (1 + x^2)^n

private theorem rationalTerm_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (rationalTerm n)
      ((1 * (1+x^2)^n - x*((n:ℝ)*(1+x^2)^(n-1)*(2*x))) /
        ((1+x^2)^n)^2) x := by
  have hq : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    convert (hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2) using 1
    · funext y
      simp
    · norm_num
  have hp : (1+x^2:ℝ) ≠ 0 := by positivity
  exact (hasDerivAt_id x).div (hq.pow n) (pow_ne_zero n hp)

def radialDensity (x : ℝ) : ℝ := x^2/(1+x^2)^5

def radialPrimitive (x : ℝ) : ℝ :=
  (5/128)*Real.arctan x + (5/128)*rationalTerm 1 x +
    (5/192)*rationalTerm 2 x + (1/48)*rationalTerm 3 x -
    (1/8)*rationalTerm 4 x

theorem radialPrimitive_deriv (x : ℝ) :
    HasDerivAt radialPrimitive (radialDensity x) x := by
  have h := (((((Real.hasDerivAt_arctan' x).const_mul (5/128:ℝ)).add
    ((rationalTerm_deriv 1 x).const_mul (5/128:ℝ))).add
    ((rationalTerm_deriv 2 x).const_mul (5/192:ℝ))).add
    ((rationalTerm_deriv 3 x).const_mul (1/48:ℝ))).sub
    ((rationalTerm_deriv 4 x).const_mul (1/8:ℝ))
  have hp : (1+x^2:ℝ) ≠ 0 := by positivity
  convert h using 1
  · rfl
  · unfold radialDensity
    norm_num
    field_simp [hp]
    ring

theorem radialDensity_integrable : Integrable radialDensity := by
  have hc : Continuous radialDensity := by
    unfold radialDensity
    exact (continuous_id.pow 2).div ((continuous_const.add (continuous_id.pow 2)).pow 5)
      (fun x => by positivity)
  apply Integrable.mono' integrable_inv_one_add_sq hc.aestronglyMeasurable
  filter_upwards [] with x
  have hp : 0 < (1+x^2:ℝ) := by positivity
  have hb : (1:ℝ) ≤ 1+x^2 := by nlinarith [sq_nonneg x]
  have hpow : (1:ℝ) ≤ (1+x^2)^3 := one_le_pow₀ hb
  have hle : x^2 ≤ (1+x^2)^4 := by
    calc
      x^2 ≤ 1+x^2 := by linarith
      _ = 1*(1+x^2) := by ring
      _ ≤ (1+x^2)^3*(1+x^2) := mul_le_mul_of_nonneg_right hpow hp.le
      _ = _ := by ring
  rw [Real.norm_of_nonneg (by unfold radialDensity; positivity)]
  unfold radialDensity
  apply (div_le_iff₀ (pow_pos hp 5)).2
  rw [show (1+x^2)⁻¹ * (1+x^2)^5 = (1+x^2)^4 by
    field_simp [hp.ne']]
  exact hle

private theorem rationalTerm_tendsto (n : ℕ) :
    Tendsto (rationalTerm (n+1)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ tendsto_inv_atTop_zero
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    unfold rationalTerm
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hp : (0:ℝ) < 1+x^2 := by positivity
    have hb : (1:ℝ) ≤ 1+x^2 := by nlinarith [sq_nonneg x]
    have hpow : (1:ℝ) ≤ (1+x^2)^n := one_le_pow₀ hb
    have hden : x^2 ≤ (1+x^2)^(n+1) := by
      rw [pow_succ]
      calc
        x^2 ≤ 1+x^2 := by linarith
        _ = 1*(1+x^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow hp.le
    unfold rationalTerm
    calc
      _ ≤ x / x^2 := div_le_div_of_nonneg_left hx0.le (sq_pos_of_pos hx0) hden
      _ = _ := by field_simp [hx0.ne']

theorem radialPrimitive_limit :
    Tendsto radialPrimitive atTop (𝓝 (5*Real.pi/256)) := by
  have ha : Tendsto Real.arctan atTop (𝓝 (Real.pi/2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have h1 := (ha.const_mul (5/128:ℝ)).add ((rationalTerm_tendsto 0).const_mul (5/128:ℝ))
  have h2 := h1.add ((rationalTerm_tendsto 1).const_mul (5/192:ℝ))
  have h3 := h2.add ((rationalTerm_tendsto 2).const_mul (1/48:ℝ))
  have h := h3.sub ((rationalTerm_tendsto 3).const_mul (1/8:ℝ))
  convert h using 1
  · rfl
  · ring

theorem radialDensity_integral :
    (∫ r in Ioi (0:ℝ), radialDensity r) = 5*Real.pi/256 := by
  have h : (∫ r in Ioi (0:ℝ), radialDensity r) =
      5*Real.pi/256 - radialPrimitive 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ => radialPrimitive_deriv x)
      radialDensity_integrable.integrableOn radialPrimitive_limit
  simpa [radialPrimitive, rationalTerm] using h

private theorem polarIntegral (F : ℝ → ℝ) :
    (∫ x : X, F ‖x‖) =
      (4*Real.pi)*(∫ r in Ioi (0:ℝ), r^2 * F r) := by
  have hd : Module.finrank ℝ X = 3 := by simp [X]
  have hv : (volume : Measure X).real (Metric.ball (0:X) 1) = Real.pi*4/3 := by
    simp [measureReal_def, EuclideanSpace.volume_ball_fin_three,
      (by positivity : 0 ≤ Real.pi*4/3)]
  have hp := MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure X)) F
  have h : (∫ x : X, F ‖x‖) =
      (3:ℝ) * (volume : Measure X).real (Metric.ball (0:X) 1) *
        (∫ r in Ioi (0:ℝ), r^2 * F r) := by
    simpa [hd, smul_eq_mul, nsmul_eq_mul, mul_assoc] using hp
  rw [h,hv]
  ring

def bubbleLapProfile (x : X) : ℂ :=
  ((-3 / (Real.sqrt (1+‖x‖^2))^5 : ℝ) : ℂ)

theorem bubbleLapProfile_sq (x : X) :
    ‖bubbleLapProfile x‖^2 = 9/(1+‖x‖^2)^5 := by
  rw [bubbleLapProfile, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    show (Real.sqrt (1+‖x‖^2)^5)^2 = (1+‖x‖^2)^5 by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]]
  norm_num

private theorem radialFactor (r : ℝ) :
    r^2 * (9/(1+r^2)^5) = 9 * radialDensity r := by
  unfold radialDensity
  ring

theorem bubbleLapProfile_energy :
    (∫ x : X, ‖bubbleLapProfile x‖^2) = rateConstant^2 := by
  simp_rw [bubbleLapProfile_sq]
  rw [polarIntegral (fun r => 9/(1+r^2)^5)]
  simp_rw [radialFactor]
  rw [integral_const_mul, radialDensity_integral, rateConstant_sq]
  ring

theorem bubbleLapProfile_memLp : MemLp bubbleLapProfile 2 (volume : Measure X) := by
  have hc : Continuous bubbleLapProfile := by
    unfold bubbleLapProfile
    fun_prop (disch := intro x; positivity)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  simp_rw [bubbleLapProfile_sq]
  have hd : Module.finrank ℝ X = 3 := by simp [X]
  have h : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ X - 1) • (9 / (1+y^2)^5))
      (Ioi (0:ℝ)) := by
    simp only [hd, Nat.reduceSub, smul_eq_mul]
    simp_rw [radialFactor]
    exact radialDensity_integrable.integrableOn.const_mul 9
  exact (integrable_fun_norm_addHaar (volume : Measure X)).2 h

def bubbleLapL2 : Lp ℂ 2 (volume : Measure X) :=
  bubbleLapProfile_memLp.toLp bubbleLapProfile

theorem bubbleLapL2_norm : ‖bubbleLapL2‖ = rateConstant := by
  have h : (∫ x : X, ‖bubbleLapL2 x‖^2) = ‖bubbleLapL2‖^2 := by
    rw [← real_inner_self_eq_norm_sq bubbleLapL2, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have he : (∫ x : X, ‖bubbleLapL2 x‖^2) =
      ∫ x : X, ‖bubbleLapProfile x‖^2 := by
    apply integral_congr_ae
    filter_upwards [bubbleLapProfile_memLp.coeFn_toLp] with x hx
    rw [show bubbleLapL2 x = bubbleLapProfile x from hx]
  rw [he,bubbleLapProfile_energy] at h
  nlinarith [norm_nonneg bubbleLapL2,rateConstant_pos]

/-- Same relative-rate conclusion with the numerical norm supplied
by the genuine explicit L2 Laplacian profile, not as an input. -/
theorem explicit_profile_relative_rate {α : Type*} {l : Filter α}
    (q : α → Lp ℂ 2 (volume : Measure X)) (τ n : α → ℝ)
    (hq : Tendsto q l (𝓝 0))
    (hscale : ∀ᶠ i in l, τ i ^ 2 * n i = ‖bubbleLapL2 + q i‖) :
    Tendsto (fun i => τ i ^ 2 * n i) l (𝓝 rateConstant) :=
  relative_rate bubbleLapL2 q τ n bubbleLapL2_norm hq hscale

#print axioms radialPrimitive_deriv
#print axioms radialDensity_integrable
#print axioms radialPrimitive_limit
#print axioms radialDensity_integral
#print axioms bubbleLapProfile_sq
#print axioms bubbleLapProfile_energy
#print axioms bubbleLapProfile_memLp
#print axioms bubbleLapL2_norm
#print axioms explicit_profile_relative_rate
end
end HBL.V7.R28


/-! R30: remove the scalar norm equality from the terminal rate
interface. The premise is the actual a.e. dilation law for the two L2
Laplacian fields, not a postulated norm-scaling identity. -/
namespace HBL.V7.R28
noncomputable section
open scoped RealInnerProductSpace

abbrev LapSpace := Lp ℂ 2 (volume : Measure X)

theorem lapL2_energy (f : LapSpace) :
    (∫ x : X, ‖f x‖^2) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem lapL2_scale (l : ℝ) (hl : 0 < l) (f g : LapSpace)
    (hcov : ∀ᵐ x : X, g x =
      (Real.sqrt l : ℂ) * (l : ℂ)^2 * f (l • x)) :
    ‖g‖ = l * ‖f‖ := by
  have h : (∫ x : X, ‖g x‖^2) =
      ∫ x : X, ‖(Real.sqrt l : ℂ) * (l : ℂ)^2 * f (l • x)‖^2 := by
    apply integral_congr_ae
    filter_upwards [hcov] with x hx
    rw [hx]
  rw [lapL2_energy, lap_energy_scale l hl, lapL2_energy] at h
  have hs : ‖g‖^2 = (l * ‖f‖)^2 := h.trans (by ring)
  simpa only [Real.sqrt_sq (norm_nonneg g),
    Real.sqrt_sq (mul_nonneg hl.le (norm_nonneg f))] using congrArg Real.sqrt hs

theorem actual_lap_fields_relative_rate {α : Type*} {l : Filter α}
    (g q : α → LapSpace) (τ : α → ℝ)
    (hτ : ∀ᶠ i in l, 0 < τ i)
    (hq : Tendsto q l (𝓝 0))
    (hcov : ∀ᶠ i in l, ∀ᵐ x : X,
      g i x = (Real.sqrt ((τ i^2)⁻¹) : ℂ) * (((τ i^2)⁻¹ : ℝ) : ℂ)^2 *
        (bubbleLapL2 + q i) ((τ i^2)⁻¹ • x)) :
    Tendsto (fun i => τ i^2 * ‖g i‖) l (𝓝 rateConstant) := by
  refine explicit_profile_relative_rate q τ (fun i => ‖g i‖) hq ?_
  filter_upwards [hτ,hcov] with i hi hc
  have h := lapL2_scale ((τ i^2)⁻¹) (inv_pos.mpr (sq_pos_of_pos hi))
    (bubbleLapL2 + q i) (g i) hc
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hi.ne'), one_mul]

theorem rate_implies_divergence {α : Type*} {l : Filter α} (τ n : α → ℝ)
    (hτ : Tendsto τ l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < τ i)
    (hlim : Tendsto (fun i => τ i^2 * n i) l (𝓝 rateConstant)) :
    Tendsto n l atTop := by
  apply tendsto_atTop.2
  intro b
  have hb : 0 < max b 1 := zero_lt_one.trans_le (le_max_right b 1)
  have hc : 0 < rateConstant/2 := by linarith [rateConstant_pos]
  have ht : Tendsto (fun i => τ i^2) l (𝓝 (0:ℝ)) := by
    simpa using hτ.pow 2
  have hsmall : ∀ᶠ i in l, τ i^2 < (rateConstant/2)/(max b 1) :=
    ht.eventually (gt_mem_nhds (div_pos hc hb))
  have hlarge : ∀ᶠ i in l, rateConstant/2 < τ i^2 * n i :=
    hlim.eventually (lt_mem_nhds (by linarith [rateConstant_pos]))
  filter_upwards [hpos,hsmall,hlarge] with i hi hs hg
  have hm : τ i^2 * max b 1 < rateConstant/2 := (lt_div_iff₀ hb).mp hs
  exact (le_max_left b 1).trans
    (le_of_lt ((mul_lt_mul_left (sq_pos_of_pos hi)).mp (hm.trans hg)))

#print axioms lapL2_energy
#print axioms lapL2_scale
#print axioms actual_lap_fields_relative_rate
#print axioms rate_implies_divergence
end
end HBL.V7.R28
