module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
Environment 32. Remote-to-inner finite-moment expansion. The source is a radial profile supported outside
the ball of radius b, absolutely integrable with respect to dρ there. This covers both
real and complex profiles. Original32Join instantiates the kernel with the actual sphere in three dimensions.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace HBL.V7.Original32

def coeff (n : ℕ) : ℝ := 1/(2*(n:ℝ)+1)

def weight (N J : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  (2*((k+N+2 : ℕ):ℝ))^J * θ^(2*k)

theorem weight_nonneg (N J : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (k : ℕ) :
    0 ≤ weight N J θ k := by
  unfold weight
  positivity

set_option maxHeartbeats 1500000 in
theorem weight_summable (N J : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    Summable (weight N J θ) := by
  let q := θ^2
  have hq : 0 < q := by unfold q; positivity
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hq]
    unfold q
    nlinarith
  have hb := summable_pow_mul_geometric_of_norm_lt_one J hq1
  have hs : Summable (fun k : ℕ => ((k+(N+2):ℕ):ℝ)^J*q^(k+(N+2))) :=
    (summable_nat_add_iff (N+2)).2 hb
  have h := hs.mul_left ((2:ℝ)^J/q^(N+2))
  apply h.congr
  intro k
  unfold weight q
  rw [show k+N+2 = k+(N+2) by omega, mul_pow,pow_add,← pow_mul]
  have hn : θ^(2*(N+2)) ≠ 0 := pow_ne_zero _ hθ.ne'
  field_simp [hθ.ne',hn]
  ring

def nIndex (N k : ℕ) : ℕ := N+1+k

/-- The sole input from the separated-radii theorem, provided by Original32Join. -/
structure Modes where
  kernel : ℝ → ℝ → ℝ
  series : ∀ r ρ : ℝ, |r| < ρ →
    HasSum (fun n : ℕ => (4*Real.pi)*(ρ⁻¹)^2* (coeff n*(r/ρ)^(2*n))) (kernel r ρ)

variable (A : Modes)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def moment (b : ℝ) (f : ℝ → E) (n : ℕ) : E :=
  ∫ ρ in Ioi b, ((ρ⁻¹)^(2*n)) • f ρ

def absoluteMoment (J : ℕ) (b : ℝ) (f : ℝ → E) : ℝ :=
  ∫ ρ in Ioi b, (ρ⁻¹)^(2*J+2) * ‖f ρ‖

def row (f : ℝ → E) (r ρ : ℝ) : E :=
  (A.kernel r ρ * ρ^2) • f ρ

def radialRiesz (f : ℝ → E) (r : ℝ) : E :=
  ∫ ρ in Ioi 0, row A f r ρ

def mode (n : ℕ) (r : ℝ) : ℝ := 4*Real.pi * coeff n * r^(2*n)

def polynomial (J : ℕ) (b : ℝ) (f : ℝ → E) (r : ℝ) : E :=
  (4*Real.pi) • ∑ n ∈ Finset.range (J+1), (coeff n * r^(2*n)) • moment b f n

/-- Defined as the difference of the actual integrals and finite sum, also for signed r. -/
def remainder (J : ℕ) (b : ℝ) (f : ℝ → E) (r : ℝ) : E :=
  radialRiesz A f r - polynomial J b f r

theorem coeff_bounds (n : ℕ) : 0 ≤ coeff n ∧ coeff n ≤ 1 := by
  unfold coeff
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem moment_integrable {b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (n : ℕ) :
    IntegrableOn (fun ρ : ℝ => ((ρ⁻¹)^(2*n)) • f ρ) (Ioi b) := by
  have hm : Measurable (fun ρ : ℝ => (ρ⁻¹)^(2*n)) := by fun_prop
  refine (hf.norm.const_mul ((b⁻¹)^(2*n))).mono'
    (hm.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  have hp := hb.trans (mem_Ioi.mp hρ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (ρ⁻¹)^(2*n))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((inv_le_inv₀ hp hb).2 hρ.le) _) (norm_nonneg _)

omit [NormedSpace ℝ E] in
theorem absoluteMoment_integrable {b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (J : ℕ) :
    IntegrableOn (fun ρ : ℝ => (ρ⁻¹)^(2*J+2) * ‖f ρ‖) (Ioi b) := by
  simpa only [smul_eq_mul, mul_add, mul_one] using moment_integrable hb hf.norm (J+1)

omit [NormedSpace ℝ E] in
theorem absoluteMoment_nonneg (J : ℕ) (b : ℝ) (f : ℝ → E) :
    0 ≤ absoluteMoment J b f := by
  apply integral_nonneg
  intro ρ
  change 0 ≤ (ρ⁻¹)^(2*J+2) * ‖f ρ‖
  rw [show 2*J+2 = 2*(J+1) by omega, pow_mul]
  positivity

theorem moment_shift_bound {b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (J k : ℕ) :
    ‖moment b f (nIndex J k)‖ ≤ (b⁻¹)^(2*k) * absoluteMoment J b f := by
  unfold moment absoluteMoment
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (moment_integrable hb hf _).norm
    ((absoluteMoment_integrable hb hf J).const_mul _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  have hp := hb.trans (mem_Ioi.mp hρ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (ρ⁻¹)^(2*nIndex J k)),
    show 2*nIndex J k = 2*k+(2*J+2) by unfold nIndex; omega, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((inv_le_inv₀ hp hb).2 hρ.le) _) (by positivity)

def modeRow (r : ℝ) (f : ℝ → E) (n : ℕ) (ρ : ℝ) : E :=
  mode n r • (((ρ⁻¹)^(2*n)) • f ρ)

theorem row_hasSum {r ρ : ℝ} (hlt : |r| < ρ) (f : ℝ → E) :
    HasSum (fun n => modeRow r f n ρ) (row A f r ρ) := by
  have hp : 0 < ρ := (abs_nonneg r).trans_lt hlt
  unfold row
  have ht := ((A.series r ρ hlt).mul_right (ρ^2)).smul_const (f ρ)
  refine ht.congr_fun ?_
  intro n
  unfold modeRow mode
  rw [smul_smul,div_eq_mul_inv,mul_pow r (ρ⁻¹)]
  congr 1
  field_simp [hp.ne']

def envelope (n : ℕ) : ℝ := 4*Real.pi * (1/2:ℝ)^(2*n)

theorem envelope_summable : Summable envelope := by
  have hs := summable_geometric_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)^2) (by norm_num : (1/2:ℝ)^2 < 1)
  unfold envelope
  simp_rw [pow_mul]
  exact hs.mul_left (4*Real.pi)

theorem modeRow_bound {r ρ : ℝ} (hp : 0 < ρ) (hr : |r| < ρ/2) (f : ℝ → E) (n : ℕ) :
    ‖modeRow r f n ρ‖ ≤ envelope n * ‖f ρ‖ := by
  have hd : |r| / ρ ≤ 1/2 := (div_le_iff₀ hp).2 (by linarith)
  have hc := coeff_bounds n
  unfold modeRow mode envelope
  rw [smul_smul, norm_smul,Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 4*Real.pi) hc.1),
    abs_of_nonneg (by positivity : 0 ≤ (ρ⁻¹)^(2*n)),
    mul_assoc (4*Real.pi * coeff n) (|r|^(2*n)) ((ρ⁻¹)^(2*n)), ← mul_pow, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_of_le_one_right (by positivity) hc.2)
    (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (by positivity)) (norm_nonneg _)

section Exterior

theorem exterior_series {r b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hr : |r| < b/2) :
    IntegrableOn (row A f r) (Ioi b) ∧
    HasSum (fun n => mode n r • moment b f n) (∫ ρ in Ioi b, row A f r ρ) := by
  let μ : Measure ℝ := volume.restrict (Ioi b)
  let g := modeRow r f
  let B := fun (n : ℕ) (ρ : ℝ) => envelope n * ‖f ρ‖
  have hg (n : ℕ) : Integrable (g n) μ :=
    (moment_integrable hb hf n).smul (mode n r)
  have hB (n : ℕ) : ∀ᵐ ρ ∂μ, ‖g n ρ‖ ≤ B n ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ' := mem_Ioi.mp hρ
    exact modeRow_bound (hb.trans hρ') (by linarith : |r| < ρ/2) f n
  have hs (ρ : ℝ) : Summable (fun n => B n ρ) := envelope_summable.mul_right _
  have hi : Integrable (fun ρ => ∑' n, B n ρ) μ := by
    simp only [B,tsum_mul_right]
    exact hf.norm.const_mul _
  have hlim : ∀ᵐ ρ ∂μ, HasSum (fun n => g n ρ) (row A f r ρ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ' := mem_Ioi.mp hρ
    exact row_hasSum A (by linarith : |r| < ρ) f
  constructor
  · have hm : AEStronglyMeasurable (row A f r) μ := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N ρ => ∑ n ∈ Finset.range N, g n ρ) ?_ ?_
      · intro N
        exact (integrable_finsetSum _ (fun n _ => hg n)).aestronglyMeasurable
      · filter_upwards [hlim] with ρ hρ using hρ.tendsto_sum_nat
    refine hi.mono' hm ?_
    filter_upwards [hlim, ae_all_iff.2 hB] with ρ hρ hh
    exact hρ.norm_le_of_bounded (hs ρ).hasSum hh
  · have h := hasSum_integral_of_dominated_convergence (F := g) B
      (fun n => (hg n).aestronglyMeasurable) hB (ae_of_all μ hs) hi hlim
    refine h.congr_fun ?_
    intro n
    unfold g modeRow moment μ
    rw [integral_smul]

/-- Integrability and expansion of the full radial integral, with the actual support condition. -/
theorem radial_series {r b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, f ρ = 0) (hr : |r| < b/2) :
    IntegrableOn (row A f r) (Ioi 0) ∧
    HasSum (fun n => mode n r • moment b f n) (radialRiesz A f r) := by
  obtain ⟨hI,hS⟩ := exterior_series A hb hf hr
  have he : ∀ ρ ∈ Ioo 0 b, row A f r ρ = 0 := by
    intro ρ hρ
    simp only [row, hsupp ρ hρ, smul_zero]
  have hz : IntegrableOn (row A f r) (Ioo 0 b) :=
    (integrable_zero ℝ E volume).integrableOn.congr_fun (fun ρ hρ => (he ρ hρ).symm)
      measurableSet_Ioo
  have hI' : IntegrableOn (row A f r) (Ici b) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hI
  have hd : Disjoint (Ioo 0 b) (Ici b) :=
    disjoint_left.mpr (fun _ h₁ h₂ => (not_le.mpr h₁.2) h₂)
  unfold radialRiesz
  rw [← Ioo_union_Ici_eq_Ioi hb, setIntegral_union hd measurableSet_Ici hz hI',
    setIntegral_eq_zero_of_forall_eq_zero he, zero_add, integral_Ici_eq_integral_Ioi]
  exact ⟨hz.union hI',hS⟩

/-- Actual value of the signed radial integral at zero. -/
theorem origin_value {b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, f ρ = 0) :
    radialRiesz A f 0 = (4*Real.pi) • ∫ ρ in Ioi b, f ρ := by
  have h := (radial_series A hb hf hsupp (by simpa using half_pos hb : |(0:ℝ)| < b/2)).2
  have hs : HasSum (fun n => mode n 0 • moment b f n) (mode 0 0 • moment b f 0) := by
    refine hasSum_single (f := fun n => mode n 0 • moment b f n) 0 ?_
    intro n hn
    simp [mode,zero_pow (show 2*n ≠ 0 by omega)]
  simpa [mode, coeff, moment] using h.unique hs

#print axioms radial_series
#print axioms moment_shift_bound
end Exterior

/-! Ordinary derivatives are estimated throughout the signed interval (-b/2,b/2).
This supplies actual derivatives at r = 0 without any division by the radius. -/

def falling (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => falling n j * ((2*n-j : ℕ) : ℝ)

def jetTerm (J j : ℕ) (b : ℝ) (f : ℝ → E) (k : ℕ) (r : ℝ) : E :=
  let n := nIndex J k
  (4*Real.pi * coeff n * falling n j * r^(2*n-j)) • moment b f n

def jet (J j : ℕ) (b : ℝ) (f : ℝ → E) (r : ℝ) : E :=
  ∑' k, jetTerm J j b f k r

def errorConstant (J j : ℕ) : ℝ :=
  4*Real.pi*(1 + ∑' k, weight J j (1/2) k)

theorem errorConstant_pos (J j : ℕ) : 0 < errorConstant J j := by
  have hw : 0 ≤ ∑' k, weight J j (1/2) k :=
    tsum_nonneg (weight_nonneg J j (1/2) (by norm_num))
  unfold errorConstant
  positivity

theorem falling_bound (J j k : ℕ) : 0 ≤ falling (nIndex J k) j ∧
    falling (nIndex J k) j ≤ (2*((k+J+2:ℕ):ℝ))^j := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    have he : ((2*nIndex J k-j : ℕ) : ℝ) ≤ 2*((k+J+2:ℕ):ℝ) := by
      exact_mod_cast (show 2*nIndex J k-j ≤ 2*(k+J+2) by unfold nIndex; omega)
    rw [falling, pow_succ]
    exact ⟨mul_nonneg ih.1 (by positivity),mul_le_mul ih.2 he (by positivity) (by positivity)⟩

theorem jetTerm_derivative (J j : ℕ) (b : ℝ) (f : ℝ → E) (k : ℕ) (r : ℝ) :
    HasDerivAt (jetTerm J j b f k) (jetTerm J (j+1) b f k r) r := by
  let n := nIndex J k
  let c := 4*Real.pi * coeff n
  have h := ((hasDerivAt_pow (2*n-j) r).const_mul (c * falling n j)).smul_const (moment b f n)
  change HasDerivAt (fun x : ℝ => (c * falling n j * x^(2*n-j)) • moment b f n)
    ((c * falling n (j+1) * r^(2*n-(j+1))) • moment b f n) r
  rw [falling, show 2*n-(j+1) = 2*n-j-1 by omega]
  convert h using 1
  congr 1
  ring

theorem jetTerm_bound {r b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hr : |r| < b/2) (J j k : ℕ) (hj : j ≤ 2) :
    ‖jetTerm J j b f k r‖ ≤
      (4*Real.pi * |r|^(2*J+2-j) * absoluteMoment J b f) * weight J j (1/2) k := by
  let n := nIndex J k
  have hc := coeff_bounds n
  have hh := falling_bound J j k
  have hfn : 0 ≤ falling n j := hh.1
  have hcoe : 4*Real.pi * coeff n * falling n j ≤
      4*Real.pi * (2*((k+J+2:ℕ):ℝ))^j :=
    mul_le_mul (mul_le_of_le_one_right (by positivity) hc.2) hh.2 hfn (by positivity)
  have hm := moment_shift_bound hb hf J k
  have hn := absoluteMoment_nonneg J b f
  have hd : |r| / b ≤ 1/2 := (div_le_iff₀ hb).2 (by linarith)
  have hp : (|r| / b)^(2*k) ≤ (1/2:ℝ)^(2*k) := pow_le_pow_left₀ (by positivity) hd _
  change ‖(4*Real.pi * coeff n * falling n j * r^(2*n-j)) • moment b f n‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4*Real.pi) hc.1) hfn)]
  calc
    _ ≤ 4*Real.pi * (2*((k+J+2:ℕ):ℝ))^j * |r|^(2*n-j) *
        ((b⁻¹)^(2*k) * absoluteMoment J b f) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hcoe (by positivity)) hm
        (norm_nonneg _) (by positivity)
    _ = (4*Real.pi * |r|^(2*J+2-j) * absoluteMoment J b f) *
        ((2*((k+J+2:ℕ):ℝ))^j * (|r| / b)^(2*k)) := by
      rw [show 2*n-j = 2*J+2-j + 2*k by unfold n nIndex; omega, pow_add,
        div_eq_mul_inv, mul_pow |r| (b⁻¹)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity))
      (by positivity)

theorem jet_bound {r b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hr : |r| < b/2) (J j : ℕ) (hj : j ≤ 2) :
    Summable (fun k => ‖jetTerm J j b f k r‖) ∧
    ‖jet J j b f r‖ ≤ errorConstant J j * |r|^(2*J+2-j) * absoluteMoment J b f := by
  let D := 4*Real.pi * |r|^(2*J+2-j) * absoluteMoment J b f
  have hw := (weight_summable J j (1/2) (by norm_num) (by norm_num)).mul_left D
  have hB := fun k => jetTerm_bound hb hf hr J j k hj
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg (jetTerm J j b f k r)) hB hw
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∑' k, ‖jetTerm J j b f k r‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, D * weight J j (1/2) k := hs.tsum_le_tsum hB hw
    _ = D * (∑' k, weight J j (1/2) k) := tsum_mul_left
    _ ≤ D * (1 + ∑' k, weight J j (1/2) k) := by
      have hn := absoluteMoment_nonneg J b f
      exact mul_le_mul_of_nonneg_left (by linarith) (by unfold D; positivity)
    _ = _ := by unfold D errorConstant; ring

section Derivatives
variable [CompleteSpace E]

theorem jet_derivative {r b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hr : |r| < b/2) (J j : ℕ) (hj : j < 2) :
    HasDerivAt (jet J j b f) (jet J (j+1) b f r) r := by
  let D := 4*Real.pi * (b/2)^(2*J+2-(j+1)) * absoluteMoment J b f
  have hu := (weight_summable J (j+1) (1/2) (by norm_num) (by norm_num)).mul_left D
  have hs := (jet_bound hb hf hr J j hj.le).1.of_norm
  unfold jet
  refine hasDerivAt_tsum_of_isPreconnected (u := fun k => D * weight J (j+1) (1/2) k)
    (t := Ioo (-(b/2)) (b/2)) (y₀ := r) hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => jetTerm_derivative J j b f k y) ?_ (abs_lt.mp hr) hs (abs_lt.mp hr)
  intro k y hy
  have hp := abs_lt.mpr hy
  have hn := absoluteMoment_nonneg J b f
  refine (jetTerm_bound hb hf hp J (j+1) k hj).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp.le _) (by positivity)) hn)
    (weight_nonneg _ _ _ (by norm_num) _)

omit [CompleteSpace E] in
theorem remainder_eq_jet {r b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, f ρ = 0)
    (hr : |r| < b/2) (J : ℕ) :
    remainder A J b f r = jet J 0 b f r := by
  have h := (radial_series A hb hf hsupp hr).2
  have he := h.summable.sum_add_tsum_nat_add (J+1)
  rw [h.tsum_eq] at he
  have hp : (∑ n ∈ Finset.range (J+1), mode n r • moment b f n) =
      polynomial J b f r := by
    unfold polynomial
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [smul_smul,mode,mul_assoc]
  have ht : (∑' k : ℕ, mode (k+(J+1)) r • moment b f (k+(J+1))) =
      jet J 0 b f r := by
    apply tsum_congr
    intro k
    simp only [jetTerm,falling,mode,nIndex,show k+(J+1) = J+1+k by omega,
      mul_one,Nat.sub_zero]
  rw [hp,ht] at he
  unfold remainder
  rw [← he,add_sub_cancel_left]

theorem remainder_iterated {b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, f ρ = 0)
    (J j : ℕ) (hj : j ≤ 2) {r : ℝ} (hr : |r| < b/2) :
    iteratedDeriv j (remainder A J b f) r = jet J j b f r := by
  induction j generalizing r with
  | zero =>
    rw [iteratedDeriv_zero]
    exact remainder_eq_jet A hb hf hsupp hr J
  | succ j ih =>
    rw [iteratedDeriv_succ]
    refine ((jet_derivative hb hf hr J j hj).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hr).1 (abs_lt.mp hr).2] with y hy
    exact ih (by omega) (abs_lt.mpr hy)

theorem remainder_hasDerivAt {b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, f ρ = 0)
    (J j : ℕ) (hj : j < 2) {r : ℝ} (hr : |r| < b/2) :
    HasDerivAt (iteratedDeriv j (remainder A J b f))
      (iteratedDeriv (j+1) (remainder A J b f) r) r := by
  rw [remainder_iterated A hb hf hsupp J (j+1) hj hr]
  apply (jet_derivative hb hf hr J j hj).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hr).1 (abs_lt.mp hr).2] with y hy
  exact remainder_iterated A hb hf hsupp J j hj.le (abs_lt.mpr hy)

#print axioms remainder_iterated
#print axioms remainder_hasDerivAt
#print axioms jet_bound
end Derivatives

/-! The two constants can be taken equal for all nonnegative weight exponents. -/

def weightedValues (M : ℝ) (f : ℝ → E) : Set ℝ :=
  (fun ρ : ℝ => (1+ρ^2)^(M/2) * ‖f ρ‖) '' Ioi 0

def weightedSup (M : ℝ) (f : ℝ → E) : ℝ := sSup (weightedValues M f)

omit [NormedSpace ℝ E] in
theorem norm_le_weightedSup {M : ℝ} {f : ℝ → E} (hM : 0 ≤ M)
    (hw : BddAbove (weightedValues M f)) {ρ : ℝ} (hp : 0 < ρ) :
    ‖f ρ‖ ≤ weightedSup M f := by
  have hl := Real.one_le_rpow (by linarith [sq_nonneg ρ] : 1 ≤ 1+ρ^2)
    (by linarith : 0 ≤ M/2)
  exact (le_mul_of_one_le_left (norm_nonneg _) hl).trans (le_csSup hw ⟨ρ,hp,rfl⟩)

omit [NormedSpace ℝ E] in
/-- A single integrable majorant on the full exterior interval works for every b > 0. -/
theorem absoluteMoment_weighted {M b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hM : 0 ≤ M)
    (hw : BddAbove (weightedValues M f)) (J : ℕ) :
    absoluteMoment J b f ≤ (b⁻¹)^(2*J+1) * weightedSup M f := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hb
  have he : (∫ ρ : ℝ in Ioi b, ρ ^ (-2:ℝ)) = b⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hb]
    norm_num
    rw [Real.rpow_neg_one]
  calc
    _ ≤ ∫ ρ : ℝ in Ioi b, ((b⁻¹)^(2*J) * weightedSup M f) * ρ^(-2:ℝ) := by
      apply integral_mono_ae (absoluteMoment_integrable hb hf J) (hi.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hp := hb.trans (mem_Ioi.mp hρ)
      rw [Real.rpow_neg hp.le,Real.rpow_two, ← inv_pow,pow_add,mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hp hb).2 hρ.le) _)
          (norm_le_weightedSup hM hw hp) (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [integral_const_mul, he, pow_succ]; ring

theorem rescale (J j : ℕ) (hj : j ≤ 2) (a b : ℝ) (hb : 0 < b) :
    a^(2*J+2-j) * (b⁻¹)^(2*J+1) =
      b^((1:ℤ)-(j:ℤ)) * (a/b)^(2*J+2-j) := by
  rw [zpow_sub₀ hb.ne', zpow_one, zpow_natCast, div_eq_mul_inv, ← inv_pow,
    div_eq_mul_inv, mul_pow]
  symm
  calc
    _ = a^(2*J+2-j) * (b * ((b⁻¹)^j * (b⁻¹)^(2*J+2-j))) := by ring
    _ = _ := by
      rw [← pow_add, show j+(2*J+2-j) = 2*J+1+1 by omega, pow_succ,
        mul_comm ((b⁻¹)^(2*J+1)), ← mul_assoc b, mul_inv_cancel₀ hb.ne',one_mul]

variable [CompleteSpace E]

theorem derivative_bound {b : ℝ} {f : ℝ → E} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, f ρ = 0)
    (J j : ℕ) (hj : j ≤ 2) {r : ℝ} (hr : |r| < b/2) :
    ‖iteratedDeriv j (remainder A J b f) r‖ ≤
      errorConstant J j * |r|^(2*J+2-j) * absoluteMoment J b f := by
  rw [remainder_iterated A hb hf hsupp J j hj hr]
  exact (jet_bound hb hf hr J j hj).2

theorem weighted_derivative_bound {a b r M : ℝ} {f : ℝ → E}
    (hb : 0 < b) (hab : a < b/2) (hr : 0 ≤ r) (hra : r ≤ a)
    (hf : IntegrableOn f (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, f ρ = 0)
    (J j : ℕ) (hj : j ≤ 2) (hM : 0 ≤ M) (hw : BddAbove (weightedValues M f)) :
    ‖iteratedDeriv j (remainder A J b f) r‖ ≤
      errorConstant J j * b^((1:ℤ)-(j:ℤ)) * (a/b)^(2*J+2-j) * weightedSup M f := by
  have h := derivative_bound A hb hf hsupp J j hj
    (show |r| < b/2 by rw [abs_of_nonneg hr]; exact hra.trans_lt hab)
  rw [abs_of_nonneg hr] at h
  have hc := errorConstant_pos J j
  have ha := hr.trans hra
  refine h.trans ?_
  calc
    _ ≤ errorConstant J j * a^(2*J+2-j) * ((b⁻¹)^(2*J+1) * weightedSup M f) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hra _) hc.le)
        (absoluteMoment_weighted hb hf hM hw J) (absoluteMoment_nonneg J b f) (by positivity)
    _ = errorConstant J j * (a^(2*J+2-j) * (b⁻¹)^(2*J+1)) * weightedSup M f := by ring
    _ = _ := by rw [rescale J j hj a b hb]; ring

/-- Both estimates for all orders 0,1,2 with no singular derivative convention at 0.
The normed-space statement includes E = ℝ and E = ℂ. -/
theorem remote_to_inner_core (J : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b/2) (f : ℝ → E)
    (hf : IntegrableOn f (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, f ρ = 0) :
    (∀ j, 0 < errorConstant J j) ∧
    (∀ n : ℕ, IntegrableOn (fun ρ : ℝ => ((ρ⁻¹)^(2*n)) • f ρ) (Ioi b)) ∧
    IntegrableOn (fun ρ : ℝ => (ρ⁻¹)^(2*J+2) * ‖f ρ‖) (Ioi b) ∧
    radialRiesz A f 0 = (4*Real.pi) • (∫ ρ in Ioi b, f ρ) ∧
    ∀ r ∈ Icc 0 a,
      IntegrableOn (row A f r) (Ioi 0) ∧
      radialRiesz A f r = (4*Real.pi) •
        (∑ n ∈ Finset.range (J+1), (coeff n * r^(2*n)) • moment b f n) + remainder A J b f r ∧
      remainder A J b f r = jet J 0 b f r ∧
      (∀ j : ℕ, j < 2 → HasDerivAt (iteratedDeriv j (remainder A J b f))
        (iteratedDeriv (j+1) (remainder A J b f) r) r) ∧
      ∀ j : ℕ, j ≤ 2 →
        ‖iteratedDeriv j (remainder A J b f) r‖ ≤
          errorConstant J j * r^(2*J+2-j) * (∫ ρ in Ioi b, (ρ⁻¹)^(2*J+2) * ‖f ρ‖) ∧
        ∀ M : ℝ, 0 ≤ M → BddAbove (weightedValues M f) →
          ‖iteratedDeriv j (remainder A J b f) r‖ ≤
            errorConstant J j * b^((1:ℤ)-(j:ℤ)) * (a/b)^(2*J+2-j) * weightedSup M f := by
  have hb : 0 < b := by linarith
  refine ⟨errorConstant_pos J, moment_integrable hb hf, absoluteMoment_integrable hb hf J,
    origin_value A hb hf hsupp, ?_⟩
  intro r hr
  have ht : |r| < b/2 := by rw [abs_of_nonneg hr.1]; exact hr.2.trans_lt hab
  refine ⟨(radial_series A hb hf hsupp ht).1, ?_, remainder_eq_jet A hb hf hsupp ht J,
    fun j hj => remainder_hasDerivAt A hb hf hsupp J j hj ht, ?_⟩
  · change radialRiesz A f r = polynomial J b f r + (radialRiesz A f r - polynomial J b f r)
    abel
  · intro j hj
    have h := derivative_bound A hb hf hsupp J j hj ht
    rw [abs_of_nonneg hr.1] at h
    exact ⟨h,fun _ hM hw => weighted_derivative_bound A hb hab hr.1 hr.2 hf hsupp J j hj hM hw⟩

#print axioms origin_value
#print axioms remote_to_inner_core
end HBL.V7.Original32
