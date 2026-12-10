module
public import HBL.V7.Original32LogKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.RealDeriv

/-!
Item 38, exterior radiation. The gap b can depend on time. L is the physical length
λ⁻¹. All three estimates are for ordinary derivatives in R of the actual radial integral
minus its constant term. There is no assumption of a multipole expansion on the rescaled
radiation. A nonzero monopole at one time does not imply a uniform lower bound in time.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Original38
open HBL.V7.Original32

def exponent (ν : ℝ) : ℝ := (1+2*ν)/(4*ν)
def lengthScale (ν s : ℝ) : ℝ := (2*ν*s)^(-exponent ν)
def fourth (z : ℝ → ℂ) (ρ : ℝ) : ℝ := ‖z ρ‖^4
def moment0 (z : ℝ → ℂ) : ℝ := 4*Real.pi * ∫ ρ in Ioi (0:ℝ), fourth z ρ
def moment2 (z : ℝ → ℂ) : ℝ := 4*Real.pi * ∫ ρ in Ioi (0:ℝ), (ρ⁻¹)^2 * fourth z ρ
def rescaled (L : ℝ) (z : ℝ → ℂ) (R : ℝ) : ℂ := Real.sqrt L • z (L*R)
def potential (L : ℝ) (z : ℝ → ℂ) (R : ℝ) : ℝ :=
  radialRiesz logModes (fourth (rescaled L z)) R
def error (L : ℝ) (z : ℝ → ℂ) (R : ℝ) : ℝ := potential L z R - L * moment0 z

theorem fourth_rescaled {L : ℝ} (hL : 0 < L) (z : ℝ → ℂ) (R : ℝ) :
    fourth (rescaled L z) R = L^2 * fourth z (L*R) := by
  rw [fourth, rescaled, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, show Real.sqrt L ^ 4 = L^2 by rw [show 4 = 2 * 2 from rfl,pow_mul,Real.sq_sqrt hL.le]]
  rfl

theorem fourth_integral {L b : ℝ} (hL : 0 < L) (z : ℝ → ℂ)
    (hf : IntegrableOn (fourth z) (Ioi b)) :
    IntegrableOn (fourth (rescaled L z)) (Ioi (b/L)) := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff (fourth z) (b/L) hL).2
    (by rwa [mul_div_cancel₀ b hL.ne'])
  rw [show fourth (rescaled L z) = fun R => L^2 * fourth z (L*R) from
    funext (fourth_rescaled hL z)]
  exact hi.const_mul (L^2)

theorem scaling0 {L : ℝ} (hL : 0 < L) (z : ℝ → ℂ) :
    moment0 (rescaled L z) = L * moment0 z := by
  unfold moment0
  simp_rw [fourth_rescaled hL]
  rw [integral_const_mul, integral_comp_mul_left_Ioi _ 0 hL, mul_zero, smul_eq_mul]
  field_simp

theorem scaling2 {L : ℝ} (hL : 0 < L) (z : ℝ → ℂ) :
    moment2 (rescaled L z) = L^3 * moment2 z := by
  let f := fun ρ : ℝ => (ρ⁻¹)^2 * fourth z ρ
  have he (R : ℝ) : (R⁻¹)^2 * fourth (rescaled L z) R = L^4 * f (L*R) := by
    unfold f
    rw [fourth_rescaled hL, mul_inv_rev,mul_pow]
    field_simp
  unfold moment2
  simp_rw [he]
  rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 hL, mul_zero, smul_eq_mul]
  unfold f
  field_simp

theorem exterior_integral {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi b))
    (hsupp : ∀ ρ ∈ Ioo 0 b, f ρ = 0) :
    IntegrableOn f (Ioi 0) ∧ (∫ ρ in Ioi (0:ℝ), f ρ) = ∫ ρ in Ioi b, f ρ := by
  have hz : IntegrableOn f (Ioo 0 b) := (integrable_zero ℝ ℝ volume).integrableOn.congr_fun
    (fun ρ hρ => (hsupp ρ hρ).symm) measurableSet_Ioo
  have hi : IntegrableOn f (Ici b) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hf
  have hd : Disjoint (Ioo 0 b) (Ici b) :=
    disjoint_left.mpr (fun _ h₁ h₂ => (not_le.mpr h₁.2) h₂)
  rw [← Ioo_union_Ici_eq_Ioi hb, setIntegral_union hd measurableSet_Ici hz hi,
    setIntegral_eq_zero_of_forall_eq_zero hsupp, zero_add, integral_Ici_eq_integral_Ioi]
  exact ⟨hz.union hi,rfl⟩

theorem exterior_moments {b : ℝ} (hb : 0 < b) {z : ℝ → ℂ}
    (hf : IntegrableOn (fourth z) (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, z ρ = 0) :
    IntegrableOn (fourth z) (Ioi 0) ∧
    IntegrableOn (fun ρ => (ρ⁻¹)^2 * fourth z ρ) (Ioi 0) ∧
    moment0 z = 4*Real.pi * (∫ ρ in Ioi b, fourth z ρ) ∧
    moment2 z = 4*Real.pi * absoluteMoment 0 b (fourth z) ∧
    (0 < moment0 z ↔ 0 < volume (Function.support z ∩ Ioi (0:ℝ))) := by
  have h0 := exterior_integral hb hf (fun ρ hρ => by simp [fourth, hsupp ρ hρ])
  have hi : IntegrableOn (fun ρ => (ρ⁻¹)^2 * fourth z ρ) (Ioi b) :=
    moment_integrable hb hf 1
  have h2 := exterior_integral hb hi (fun ρ hρ => by simp [fourth, hsupp ρ hρ])
  refine ⟨h0.1, h2.1, congrArg (4*Real.pi * ·) h0.2, ?_, ?_⟩
  · have he (ρ : ℝ) : ‖fourth z ρ‖ = fourth z ρ :=
      Real.norm_of_nonneg (by unfold fourth; positivity)
    unfold moment2 absoluteMoment
    simp_rw [he]
    exact congrArg (4*Real.pi * ·) h2.2
  · have he : Function.support (fourth z) = Function.support z := by
      ext ρ
      simp [Function.mem_support, fourth]
    unfold moment0
    rw [mul_pos_iff_of_pos_left (by positivity : 0 < 4*Real.pi),
      setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun ρ => by
        change 0 ≤ fourth z ρ
        unfold fourth
        positivity)) h0.1, he]

#print axioms scaling0
#print axioms scaling2
#print axioms exterior_moments

def derivativeConstant (j : ℕ) : ℝ := errorConstant 0 j / (4*Real.pi)

theorem exterior_expansion {L A b : ℝ} (hL : 0 < L) (hA : 0 < A) (hsep : A < b/L/2)
    {z : ℝ → ℂ} (hf : IntegrableOn (fourth z) (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, z ρ = 0) :
    potential L z 0 = L * moment0 z ∧
    (∀ j, 0 < derivativeConstant j) ∧
    ∀ R ∈ Icc 0 A,
      IntegrableOn (row logModes (fourth (rescaled L z)) R) (Ioi 0) ∧
      potential L z R = L * moment0 z + error L z R ∧
      (∀ j : ℕ, j < 2 → HasDerivAt (iteratedDeriv j (error L z))
        (iteratedDeriv (j+1) (error L z) R) R) ∧
      ∀ j : ℕ, j ≤ 2 →
        ‖iteratedDeriv j (error L z) R‖ ≤
          derivativeConstant j * L^3 * R^(2-j) * moment2 z := by
  have hb : 0 < b/L := by linarith
  have hi := fourth_integral hL z hf
  have hg : ∀ R ∈ Ioo 0 (b/L), rescaled L z R = 0 := by
    intro R hR
    have he := hsupp (L*R) ⟨mul_pos hL hR.1, by
      rw [mul_comm]; exact (lt_div_iff₀ hL).mp hR.2⟩
    simp [rescaled, he]
  have hgf : ∀ R ∈ Ioo 0 (b/L), fourth (rescaled L z) R = 0 := by
    intro R hR
    simp [fourth,hg R hR]
  obtain ⟨_,_,h0,h2,_⟩ := exterior_moments hb hi hg
  rw [scaling0 hL] at h0
  rw [scaling2 hL] at h2
  have hp (R : ℝ) :
      polynomial 0 (b/L) (fourth (rescaled L z)) R = L * moment0 z := by
    rw [h0]
    simp [polynomial, coeff, moment]
  have he : error L z = remainder logModes 0 (b/L) (fourth (rescaled L z)) := by
    funext R
    unfold error remainder potential
    rw [hp]
  obtain ⟨_,_,_,horigin,hjet⟩ := log_remote_to_inner 0 hA hsep _ hi hgf
  rw [he]
  refine ⟨horigin.trans h0.symm,fun j => div_pos (errorConstant_pos 0 j) (by positivity),?_⟩
  intro R hR
  obtain ⟨hr,_,_,hd,hbnd⟩ := hjet R hR
  refine ⟨hr,?_,hd,?_⟩
  · rw [← he, error]
    ring
  intro j hj
  refine (hbnd j hj).1.trans_eq ?_
  change errorConstant 0 j * R^(2-j) * absoluteMoment 0 (b/L) (fourth (rescaled L z)) =
    derivativeConstant j * L^3 * R^(2-j) * moment2 z
  rw [show derivativeConstant j * L^3 * R^(2-j) * moment2 z =
      derivativeConstant j * R^(2-j) * (L^3 * moment2 z) by ring,h2]
  unfold derivativeConstant
  field_simp [Real.pi_ne_zero]

#print axioms exterior_expansion

theorem exponent_range {ν : ℝ} (hν : 1 < ν) :
    exponent ν = 1/2 + 1/(4*ν) ∧ 1/2 < exponent ν ∧ exponent ν < 3/4 := by
  have hp : 0 < ν := by linarith
  unfold exponent
  refine ⟨by field_simp; ring, (lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem physical_scale {ν s : ℝ} (hν : 1 < ν) (hs : 0 < s) :
    let τ := (2*ν*s)^(-(1:ℝ)/(2*ν))
    0 < lengthScale ν s ∧ (τ ^ (-(1:ℝ)/2-ν))⁻¹ = lengthScale ν s := by
  have hp : 0 < ν := by linarith
  dsimp only
  unfold lengthScale exponent
  refine ⟨by positivity, ?_⟩
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1
  field_simp
  ring

theorem length_factor {ν s : ℝ} (hν : 1 < ν) (hs : 0 < s) :
    lengthScale ν s = (2*ν)^(-exponent ν) * s^(-exponent ν) := by
  have hp : 0 < ν := by linarith
  exact Real.mul_rpow (by positivity) hs.le

theorem slow_lower {ν d S : ℝ} (hν : 1 < ν) (hd : 0 < d) (hS : 0 < S)
    (m : ℝ → ℝ) (hl : ∀ s ∈ Ioi S, d ≤ m s) :
    Tendsto (fun s => s * (lengthScale ν s * m s)) atTop atTop ∧
    ¬ IntegrableOn (fun s => lengthScale ν s * m s) (Ioi S) := by
  have hp : 0 < ν := by linarith
  have hb := (exponent_range hν).2.2
  let c := (2*ν)^(-exponent ν)*d
  have hc : 0 < c := by unfold c; positivity
  have ht (s : ℝ) (hs : S < s) :
      c * s^(-exponent ν) ≤ lengthScale ν s * m s := by
    have hsp := hS.trans hs
    rw [length_factor hν hsp]
    calc
      _ = (2*ν)^(-exponent ν) * s^(-exponent ν) * d := by unfold c; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl s hs) (by positivity)
  constructor
  · have h := (tendsto_rpow_atTop (show 0 < 1-exponent ν by linarith)).const_mul_atTop hc
    apply tendsto_atTop_mono' _ _ h
    filter_upwards [eventually_gt_atTop S] with s hs
    have hsp := hS.trans hs
    rw [sub_eq_add_neg,Real.rpow_add hsp,Real.rpow_one,← mul_assoc,mul_comm c,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht s hs) hsp.le
  · intro hi
    apply not_integrableOn_Ioi_rpow_of_neg_one_le (a := S)
        (show -1 ≤ -exponent ν by linarith)
    apply (hi.const_mul c⁻¹).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hsp := hS.trans (mem_Ioi.mp hs)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ s^(-exponent ν))]
    exact (le_inv_mul_iff₀ hc).mpr (ht s hs)

theorem slow_upper {ν M S : ℝ} (hν : 1 < ν) (hS : 0 < S)
    (m : ℝ → ℝ) (hm : AEStronglyMeasurable m (volume.restrict (Ioi S)))
    (hu : ∀ s ∈ Ioi S, |m s| ≤ M) (n : ℕ) (hn : 2 ≤ n) :
    IntegrableOn (fun s => (lengthScale ν s * m s)^n) (Ioi S) := by
  have hp : 0 < ν := by linarith
  have hb := (exponent_range hν).2.1
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he : -exponent ν * (n:ℝ) < -1 := by nlinarith
  have hi := (integrableOn_Ioi_rpow_of_lt he hS).const_mul (((2*ν)^(-exponent ν)*M)^n)
  have hme : Measurable (lengthScale ν) := by unfold lengthScale; fun_prop
  apply hi.mono' ((hme.aestronglyMeasurable.mul hm).pow n)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hsp := hS.trans (mem_Ioi.mp hs)
  have hL := (physical_scale hν hsp).1
  rw [Pi.pow_apply, Pi.mul_apply, norm_pow, norm_mul, Real.norm_of_nonneg hL.le, Real.norm_eq_abs,
    Real.rpow_mul_natCast hsp.le, ← mul_pow, length_factor hν hsp, mul_right_comm _ M]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (hu s hs) (by positivity)) _

#print axioms physical_scale
#print axioms slow_lower
#print axioms slow_upper

/-- The local cubic factor of the radiation term in real/imaginary coordinates. -/
def localTerm (κ I x y : ℝ) : ℝ × ℝ :=
  (-κ*I*(x^2+y^2)*x, -κ*I*(x^2+y^2)*y)

def hessianTerm (c W u v : ℝ) : ℝ × ℝ := (-c*(3*W^2)*u, -c*W^2*v)

theorem local_derivative (κ I W u v : ℝ) :
    HasDerivAt (fun t : ℝ => localTerm κ I (W+t*u) (t*v))
      (hessianTerm (κ*I) W u v) 0 := by
  have hx := ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add W
  have hy := (hasDerivAt_id' (0:ℝ)).mul_const v
  have ha := ((hx.pow 2).add (hy.pow 2)).const_mul (-κ*I)
  convert (ha.mul hx).prodMk (ha.mul hy) using 1
  · rfl
  ext <;> simp [hessianTerm]
  ring

theorem split_derivative (κ W u v L R : ℝ) (z : ℝ → ℂ) :
    HasDerivAt (fun t : ℝ => localTerm κ (potential L z R) (W+t*u) (t*v))
      (hessianTerm (κ*(L*moment0 z)) W u v + hessianTerm (κ*error L z R) W u v) 0 := by
  convert local_derivative κ (potential L z R) W u v using 1
  unfold hessianTerm error
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

#print axioms split_derivative

def innerRadius (s : ℝ) : ℝ := s ^ ((1:ℝ)/4)
def timeGap (ν s : ℝ) : ℝ := (2*ν*s)^(-(1:ℝ)/(2*ν))
def exteriorRadius (ν θ s : ℝ) : ℝ := (timeGap ν s)^((1:ℝ)/2) * s^θ / 2

theorem separated_radii {ν θ s : ℝ} (hν : 1 < ν) (hθ : 0 < θ) (hs : 256 ≤ s) :
    0 < innerRadius s ∧ innerRadius s < exteriorRadius ν θ s / lengthScale ν s / 2 := by
  have hp : 0 < ν := by linarith
  have hsp : 0 < s := by linarith
  have hx : 0 < 2*ν*s := by positivity
  have ha : 0 < innerRadius s := by unfold innerRadius; positivity
  have ha4 : innerRadius s ^ 4 = s := by
    unfold innerRadius
    rw [← Real.rpow_mul_natCast hsp.le]
    norm_num
  have ha2 : innerRadius s ^ 2 = s ^ ((1:ℝ)/2) := by
    unfold innerRadius
    rw [← Real.rpow_mul_natCast hsp.le]
    norm_num
  have ha4' : 4 ≤ innerRadius s := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h ha.le (show 4 ≠ 0 by decide : (4:ℕ) ≠ 0)
    rw [ha4] at hh
    linarith
  have hx1 : (timeGap ν s)^((1:ℝ)/2) / lengthScale ν s = (2*ν*s)^((1:ℝ)/2) := by
    unfold timeGap lengthScale exponent
    rw [← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    congr 1
    field_simp
    ring
  have hcomp : s^((1:ℝ)/2) < (2*ν*s)^((1:ℝ)/2) :=
    Real.rpow_lt_rpow hsp.le (by nlinarith) (by norm_num)
  refine ⟨ha, ?_⟩
  rw [show exteriorRadius ν θ s / lengthScale ν s / 2 =
      (timeGap ν s)^((1:ℝ)/2) / lengthScale ν s * s^θ / 4 by
      unfold exteriorRadius; ring,hx1]
  apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
  calc
    _ ≤ innerRadius s ^ 2 := by nlinarith
    _ = _ := ha2
    _ < (2*ν*s)^((1:ℝ)/2) := hcomp
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by linarith) hθ.le)

#print axioms separated_radii

/-- An exterior truncation taking values in [0,1], zero up to b and one past 2b.
The transition region can have any shape. -/
def cut (η : ℝ → ℝ) (z : ℝ → ℂ) (ρ : ℝ) : ℂ := η ρ • z ρ

theorem cut_moments {b : ℝ} (hb : 0 < b) {z : ℝ → ℂ} {η : ℝ → ℝ}
    (hη : Measurable η) (hrange : ∀ ρ > 0, η ρ ∈ Icc (0:ℝ) 1)
    (hzero : ∀ ρ ∈ Ioo 0 b, η ρ = 0) (hone : ∀ ρ ≥ 2*b, η ρ = 1)
    (hf : IntegrableOn (fourth z) (Ioi 0))
    (hg : IntegrableOn (fun ρ => (ρ⁻¹)^2 * fourth z ρ) (Ioi 0)) :
    IntegrableOn (fourth (cut η z)) (Ioi b) ∧ (∀ ρ ∈ Ioo 0 b, cut η z ρ = 0) ∧
    moment2 (cut η z) ≤ moment2 z ∧
    0 ≤ moment0 z - moment0 (cut η z) ∧
    moment0 z - moment0 (cut η z) ≤ 4*b^2*moment2 z := by
  have hη4 : Measurable (fun ρ => ‖η ρ‖^4) := hη.norm.pow_const _
  have he : fourth (cut η z) = fun ρ => ‖η ρ‖^4 * fourth z ρ := by
    funext ρ
    simp only [fourth, cut, norm_smul, mul_pow]
  have hle (ρ : ℝ) (hp : 0 < ρ) : fourth (cut η z) ρ ≤ fourth z ρ := by
    rw [he]
    dsimp only
    have hc := hrange ρ hp
    rw [Real.norm_of_nonneg hc.1]
    exact mul_le_of_le_one_left (by unfold fourth; positivity)
      (pow_le_one₀ hc.1 hc.2)
  have hi : IntegrableOn (fourth (cut η z)) (Ioi 0) := by
    apply hf.mono'
    · rw [he]
      exact hη4.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      rw [Real.norm_of_nonneg (by unfold fourth; positivity : 0 ≤ fourth (cut η z) ρ)]
      exact hle ρ hρ
  have hz : ∀ ρ ∈ Ioo 0 b, cut η z ρ = 0 := by
    intro ρ hρ
    simp [cut,hzero ρ hρ]
  have hib := hi.mono_set (Ioi_subset_Ioi hb.le)
  have hi₂ := (exterior_moments hb hib hz).2.1
  refine ⟨hib,hz,?_,sub_nonneg.mpr ?_,?_⟩
  · apply mul_le_mul_of_nonneg_left (integral_mono_ae hi₂ hg ?_) (by positivity : 0 ≤ 4*Real.pi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    exact mul_le_mul_of_nonneg_left (hle ρ hρ) (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_left (integral_mono_ae hi hf ?_) (by positivity : 0 ≤ 4*Real.pi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    exact hle ρ hρ
  · unfold moment0 moment2
    rw [← mul_sub,mul_left_comm (4*b^2),← integral_sub hf hi,← integral_const_mul (4*b^2)]
    apply mul_le_mul_of_nonneg_left (integral_mono_ae (hf.sub hi) (hg.const_mul _) ?_)
      (by positivity)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hp : 0 < ρ := hρ
    have h0 : 0 ≤ fourth z ρ := by unfold fourth; positivity
    by_cases h : 2*b ≤ ρ
    · rw [Pi.sub_apply,show fourth (cut η z) ρ = fourth z ρ by simp [fourth,cut,hone ρ h], sub_self]
      positivity
    calc
      _ ≤ fourth z ρ := sub_le_self _ (by unfold fourth; positivity)
      _ = ρ^2 * ((ρ⁻¹)^2 * fourth z ρ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

#print axioms cut_moments

/-- A higher weighted moment permits use of the *uncut* monopole after the moving
cutoff, with a time-integrable difference. This addresses only a scalar coefficient. -/
def powerMoment (p : ℝ) (z : ℝ → ℂ) : ℝ :=
  4 * Real.pi * ∫ ρ in Ioi (0:ℝ), ρ^(-p) * fourth z ρ

theorem cut_power_loss {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {z : ℝ → ℂ} {η : ℝ → ℝ}
    (hη : Measurable η) (hrange : ∀ ρ > 0, η ρ ∈ Icc (0:ℝ) 1)
    (hzero : ∀ ρ ∈ Ioo 0 b, η ρ = 0) (hone : ∀ ρ ≥ 2*b, η ρ = 1)
    (hf : IntegrableOn (fourth z) (Ioi 0))
    (hg : IntegrableOn (fun ρ => (ρ⁻¹)^2 * fourth z ρ) (Ioi 0))
    (hw : IntegrableOn (fun ρ : ℝ => ρ^(-p) * fourth z ρ) (Ioi 0)) :
    |moment0 z - moment0 (cut η z)| ≤ (2*b)^p * powerMoment p z := by
  obtain ⟨hib,hz,_,hle,_⟩ := cut_moments hb hη hrange hzero hone hf hg
  have hi := (exterior_moments hb hib hz).1
  rw [abs_of_nonneg hle]
  unfold moment0 powerMoment
  rw [← mul_sub, mul_left_comm ((2*b)^p), ← integral_sub hf hi, ← integral_const_mul ((2*b)^p)]
  apply mul_le_mul_of_nonneg_left (integral_mono_ae (hf.sub hi) (hw.const_mul _) ?_)
    (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  have hr : 0 < ρ := hρ
  have h0 : 0 ≤ fourth z ρ := by unfold fourth; positivity
  by_cases h : 2*b ≤ ρ
  · rw [Pi.sub_apply,show fourth (cut η z) ρ = fourth z ρ by simp [fourth,cut,hone ρ h],
      sub_self]
    positivity
  calc
    _ ≤ fourth z ρ := sub_le_self _ (by unfold fourth; positivity)
    _ = ρ^p * (ρ^(-p) * fourth z ρ) := by rw [← mul_assoc,← Real.rpow_add hr]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le (le_of_not_ge h) hp.le)
      (by positivity)

def gain (ν θ : ℝ) : ℝ := 1/(4*ν)-2*ν*θ

theorem exact_loss_scale {ν s : ℝ} (θ : ℝ) (hν : 1 < ν) (hs : 0 < s) :
    lengthScale ν s * (2*exteriorRadius ν θ s)^(2*ν) =
      (2*ν)^(-exponent ν-1/2) * s^(-1-gain ν θ) := by
  have hp : 0 < ν := by linarith
  have hx : 0 < 2*ν*s := by positivity
  rw [exteriorRadius, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold lengthScale timeGap
  rw [Real.mul_rpow (z := 2*ν) (by positivity) (by positivity),
    ← Real.rpow_mul (z := 2*ν) (by positivity),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hs.le,
    ← mul_assoc, ← Real.rpow_add hx]
  rw [show -exponent ν + (-(1:ℝ)/(2*ν)) * (1/2 * (2*ν)) = -exponent ν - 1/2 by
    field_simp; ring]
  rw [Real.mul_rpow (by positivity) hs.le, mul_assoc, ← Real.rpow_add hs]
  congr 2
  rw [(exponent_range hν).1]
  unfold gain
  ring

theorem loss_integrable {ν θ S : ℝ} (hν : 1 < ν) (hθ : θ < 1/(8*ν^2)) (hS : 0 < S) :
    0 < gain ν θ ∧ IntegrableOn (fun s =>
      lengthScale ν s * (2*exteriorRadius ν θ s)^(2*ν)) (Ioi S) := by
  have hp : 0 < ν := by linarith
  have hg : 0 < gain ν θ := by
    unfold gain
    apply sub_pos.mpr
    refine (mul_lt_mul_of_pos_left hθ (show 0 < 2*ν by positivity)).trans_eq ?_
    field_simp
    norm_num
  refine ⟨hg,?_⟩
  have hi := (integrableOn_Ioi_rpow_of_lt (show -1-gain ν θ < -1 by linarith) hS).const_mul
    ((2*ν)^(-exponent ν-1/2))
  exact hi.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (exact_loss_scale θ hν (hS.trans (mem_Ioi.mp hs))).symm)

#print axioms cut_power_loss
#print axioms exact_loss_scale
#print axioms loss_integrable

def coefficient (ν : ℝ) (m : ℝ → ℝ) (s : ℝ) : ℝ := lengthScale ν s * m s

theorem cut_coefficient_difference {ν θ S M : ℝ} (hν : 1 < ν) (hθ : θ < 1/(8*ν^2))
    (hS : 0 < S) (η : ℝ → ℝ → ℝ) (z : ℝ → ℝ → ℂ)
    (hc : AEStronglyMeasurable (fun s =>
      coefficient ν (fun t => moment0 (z t)) s -
      coefficient ν (fun t => moment0 (cut (η t) (z t))) s) (volume.restrict (Ioi S)))
    (hdata : ∀ s ∈ Ioi S, Measurable (η s) ∧ (∀ ρ > 0, η s ρ ∈ Icc (0:ℝ) 1) ∧
      (∀ ρ ∈ Ioo 0 (exteriorRadius ν θ s), η s ρ = 0) ∧
      (∀ ρ ≥ 2*exteriorRadius ν θ s, η s ρ = 1) ∧
      IntegrableOn (fourth (z s)) (Ioi 0) ∧
      IntegrableOn (fun ρ => (ρ⁻¹)^2 * fourth (z s) ρ) (Ioi 0) ∧
      IntegrableOn (fun ρ : ℝ => ρ^(-(2*ν)) * fourth (z s) ρ) (Ioi 0) ∧
      powerMoment (2*ν) (z s) ≤ M) :
    IntegrableOn (fun s => coefficient ν (fun t => moment0 (z t)) s -
      coefficient ν (fun t => moment0 (cut (η t) (z t))) s) (Ioi S) := by
  apply ((loss_integrable hν hθ hS).2.mul_const M).mono' hc
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  obtain ⟨hη,hr,hz,ho,hf,hg,hw,hm⟩ := hdata s hs
  have hp : 0 < ν := by linarith
  have hsp := hS.trans (mem_Ioi.mp hs)
  have hL := (physical_scale hν hsp).1
  have hb : 0 < exteriorRadius ν θ s := by unfold exteriorRadius timeGap; positivity
  have hl := cut_power_loss hb (show 0 < 2*ν by positivity) hη hr hz ho hf hg hw
  unfold coefficient
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg hL.le, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_left hm (by positivity))) hL.le

theorem coefficient_derivative {ν s m' C : ℝ} {m : ℝ → ℝ} (hν : 1 < ν) (hs : 0 < s)
    (hm : HasDerivAt m m' s) (h0 : 0 ≤ m s) (hbound : |s*m'| ≤ C * m s) :
    HasDerivAt (coefficient ν m) (lengthScale ν s * (m' - exponent ν * m s / s)) s ∧
    |s * deriv (coefficient ν m) s| ≤ (C + exponent ν) * coefficient ν m s := by
  have hp : 0 < ν := by linarith
  have hx : 0 < 2*ν*s := by positivity
  have he : 0 < exponent ν := by unfold exponent; positivity
  have hL := (physical_scale hν hs).1
  have ht : HasDerivAt (coefficient ν m) (lengthScale ν s * (m' - exponent ν * m s / s)) s := by
    have hd := (((hasDerivAt_id' s).const_mul (2*ν)).rpow_const
      (p := -exponent ν) (Or.inl hx.ne')).mul hm
    convert hd using 1
    · rfl
    unfold lengthScale
    rw [Real.rpow_sub hx,Real.rpow_one]
    field_simp
    ring
  refine ⟨ht,?_⟩
  rw [ht.deriv, show s*(lengthScale ν s * (m'-exponent ν*m s/s)) =
      lengthScale ν s*(s*m'-exponent ν*m s) by field_simp, abs_mul,abs_of_pos hL]
  calc
    _ ≤ lengthScale ν s * (|s*m'| + |exponent ν*m s|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hL.le
    _ ≤ lengthScale ν s * (C*m s + exponent ν*m s) := by
      rw [abs_of_nonneg (mul_nonneg he.le h0)]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hbound _) hL.le
    _ = _ := by unfold coefficient; ring

#print axioms cut_coefficient_difference
#print axioms coefficient_derivative

/-- The full exterior assertion for each time, with a time-dependent support gap.
At R = 0 only the positive-ray representative matters for the integral.
The last two implications state separately the mass conditions for the long-time claims. -/
theorem original38_exterior_monopole {ν θ : ℝ} (hν : 1 < ν) (hθ : 0 < θ) :
    (exponent ν = 1/2 + 1/(4*ν) ∧ 1/2 < exponent ν ∧ exponent ν < 3/4) ∧
    (∀ s : ℝ, 256 ≤ s → ∀ z : ℝ → ℂ,
      IntegrableOn (fourth z) (Ioi (exteriorRadius ν θ s)) →
      (∀ ρ ∈ Ioo 0 (exteriorRadius ν θ s), z ρ = 0) →
      let L := lengthScale ν s
      0 < L ∧ ((timeGap ν s)^(-(1:ℝ)/2-ν))⁻¹ = L ∧
      innerRadius s < exteriorRadius ν θ s / L / 2 ∧
      IntegrableOn (fourth z) (Ioi 0) ∧
      IntegrableOn (fun ρ => (ρ⁻¹)^2 * fourth z ρ) (Ioi 0) ∧
      (0 < moment0 z ↔ 0 < volume (Function.support z ∩ Ioi (0:ℝ))) ∧
      moment0 (rescaled L z) = L * moment0 z ∧
      moment2 (rescaled L z) = L^3 * moment2 z ∧
      potential L z 0 = L * moment0 z ∧
      (∀ j, 0 < derivativeConstant j) ∧
      ∀ R ∈ Icc 0 (innerRadius s),
        IntegrableOn (row logModes (fourth (rescaled L z)) R) (Ioi 0) ∧
        potential L z R = L * moment0 z + error L z R ∧
        (∀ j : ℕ, j < 2 → HasDerivAt (iteratedDeriv j (error L z))
          (iteratedDeriv (j+1) (error L z) R) R) ∧
        (∀ j : ℕ, j ≤ 2 →
          ‖iteratedDeriv j (error L z) R‖ ≤
            derivativeConstant j * L^3 * R^(2-j) * moment2 z) ∧
        ∀ κ W u v : ℝ,
          HasDerivAt (fun t : ℝ => localTerm κ (potential L z R) (W+t*u) (t*v))
            (hessianTerm (κ*(L*moment0 z)) W u v + hessianTerm (κ*error L z R) W u v) 0) ∧
    (∀ (m : ℝ → ℝ) (d S : ℝ), 0 < d → 0 < S → (∀ s ∈ Ioi S, d ≤ m s) →
      Tendsto (fun s => s * coefficient ν m s) atTop atTop ∧
      ¬ IntegrableOn (coefficient ν m) (Ioi S)) ∧
    (∀ (m : ℝ → ℝ) (M S : ℝ), 0 < S → AEStronglyMeasurable m (volume.restrict (Ioi S)) →
      (∀ s ∈ Ioi S, |m s| ≤ M) → ∀ n : ℕ, 2 ≤ n →
      IntegrableOn (fun s => (coefficient ν m s)^n) (Ioi S)) := by
  refine ⟨exponent_range hν, ?_, fun m _ _ hd hS hl => slow_lower hν hd hS m hl,
    fun m _ _ hS hm hu => slow_upper hν hS m hm hu⟩
  intro s hs z hf hz
  have hsp : 0 < s := by linarith
  have hp : 0 < ν := by linarith
  have hb : 0 < exteriorRadius ν θ s := by unfold exteriorRadius timeGap; positivity
  obtain ⟨hL,ht⟩ := physical_scale hν hsp
  obtain ⟨hA,hsep⟩ := separated_radii hν hθ hs
  obtain ⟨hi,hj,_,_,hm⟩ := exterior_moments hb hf hz
  obtain ⟨h0,hc,he⟩ := exterior_expansion hL hA hsep hf hz
  refine ⟨hL,ht,hsep,hi,hj,hm,scaling0 hL z,scaling2 hL z,h0,hc,?_⟩
  intro R hR
  obtain ⟨hr,hv,hd,hd2⟩ := he R hR
  exact ⟨hr,hv,hd,hd2,fun κ W u v => split_derivative κ W u v _ R z⟩

#print axioms original38_exterior_monopole
end HBL.V7.Original38
