import HBL.TypeIIDynamicSelection.QuadraticLensDynamics
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Local multiplication part of the real linearization of the original
Hartree force. Its time derivative includes the full rotating lens phase. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticLocalHessian
open HBL.Modulation.Monopole HBL.TypeIIDynamicSelection.QuadraticLensDynamics

def multiplier (U : ℝ → ℝ → ℂ) (s r : ℝ) :=
  radialHartreePotential (fun y => ‖U s y‖^4) r

def form (U : ℝ → ℝ → ℂ) (s r : ℝ) (g : ℂ) :=
  let V := rotate clockB U s r
  multiplier U s r * (‖V‖^2*‖g‖^2+2*⟪V,g⟫_ℝ^2)

def weight (r : ℝ) := 1/(1+r^2)

private theorem pure_bound (v dv g : ℂ) :
    |2*⟪v,dv⟫_ℝ*‖g‖^2+4*⟪v,g⟫_ℝ*⟪dv,g⟫_ℝ| ≤ 6*‖v‖*‖dv‖*‖g‖^2 := by
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_nonneg (sq_nonneg ‖g‖)]
  nlinarith only [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v dv) (sq_nonneg ‖g‖),
    mul_le_mul (abs_real_inner_le_norm v g) (abs_real_inner_le_norm dv g)
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

private theorem form_jet {P : ℝ → ℝ} {V : ℝ → ℂ} {s DP : ℝ} {DV : ℂ}
    (hP : HasDerivAt P DP s) (hV : HasDerivAt V DV s) (g : ℂ) :
    |deriv (fun t => P t * (‖V t‖^2*‖g‖^2+2*⟪V t,g⟫_ℝ^2)) s| ≤
      (3*|DP| *‖V s‖^2 + 6*|P s| *(‖V s‖*‖DV‖))*‖g‖^2 := by
  let b := ⟪DV,g⟫_ℝ
  have hI : HasDerivAt (fun t => ⟪V t,g⟫_ℝ) b s := by
    simpa [b] using hV.inner ℝ (hasDerivAt_const s g)
  have hd := hP.mul ((hV.norm_sq.mul_const (‖g‖^2)).add ((hI.pow 2).const_mul 2))
  have hd' : HasDerivAt (fun t => P t*(‖V t‖^2*‖g‖^2+2*⟪V t,g⟫_ℝ^2))
      (DP*(‖V s‖^2*‖g‖^2+2*⟪V s,g⟫_ℝ^2)+P s*(2*⟪V s,DV⟫_ℝ*‖g‖^2+2*(2*⟪V s,g⟫_ℝ*b))) s := by
    convert hd using 1
    simp only [Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [hd'.deriv]
  have hmain : |‖V s‖^2*‖g‖^2+2*⟪V s,g⟫_ℝ^2| ≤ 3*‖V s‖^2*‖g‖^2 := by
    rw [abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (V s) g) 2
    rw [sq_abs,mul_pow] at h
    linarith
  apply (abs_add_le _ _).trans
  simp only [abs_mul DP,abs_mul (P s)]
  have he : 2*⟪V s,DV⟫_ℝ*‖g‖^2+2*(2*⟪V s,g⟫_ℝ*b) =
      2*⟪V s,DV⟫_ℝ*‖g‖^2+4*⟪V s,g⟫_ℝ*⟪DV,g⟫_ℝ := by dsimp [b]; ring
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hmain (abs_nonneg DP),
    mul_le_mul_of_nonneg_left (pure_bound (V s) DV g) (abs_nonneg (P s))]

/-- Physical field and density-potential bounds suffice to control the local
Hessian drift. The chirp derivative is computed from the exact quadratic clock. -/
theorem physical_local_hessian_drift (U : ℝ → ℝ → ℂ) (g : ℂ) {s r l C : ℝ}
    (hs : 0 < s) (hl : 0 ≤ l) (hb : clockB s ≤ l) (hC : 0 ≤ C)
    (hU : DifferentiableAt ℝ (fun t => U t r) s)
    (hP : DifferentiableAt ℝ (fun t => multiplier U t r) s)
    (hu : ‖U s r‖^2 ≤ C*(weight r+l))
    (hdu : s*‖U s r‖*‖deriv (fun t => U t r) s‖ ≤ C*l)
    (hpv : |multiplier U s r| ≤ C*(weight r+l))
    (hdp : s*|deriv (fun t => multiplier U t r) s| ≤ C*l) :
    |s*deriv (fun t => form U t r g) s| ≤
      24*C^2*(l*weight r+l^2+clockB s*l^2*r^2)*‖g‖^2 := by
  let u := U s r
  let du := deriv (fun t => U t r) s
  let p := phase (clockB s) r
  let db := -2/(3*s^2)
  let D := (p*(Complex.I*(db:ℂ)*(r:ℂ)^2/4))*u+p*du
  let V := fun t => rotate clockB U t r
  have vjet : HasDerivAt V D s := (time_phase (clock_jet hs).1 r).mul hU.hasDerivAt
  have vp : ‖V s‖ = ‖u‖ := by dsimp only [V,rotate,u]; rw [norm_mul,phase_norm,one_mul]
  have bp : 0 ≤ clockB s := by unfold clockB; positivity
  have wp : 0 ≤ weight r := by unfold weight; positivity
  have wle : r^2*weight r ≤ 1 := by
    unfold weight
    rw [mul_one_div]
    apply (div_le_one (by positivity)).2
    linarith
  have hdb : s*|db| = clockB s := by
    unfold db clockB
    rw [abs_of_nonpos (show -2/(3*s^2) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))]
    field_simp
  have nd : ‖D‖ ≤ (|db| *r^2/4)*‖u‖+‖du‖ := by
    dsimp only [D]
    apply (norm_add_le _ _).trans_eq
    simp [p,norm_pow,phase_norm,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have kj : s*(‖V s‖*‖D‖) ≤ C*l+clockB s*r^2*(C*(weight r+l)) := by
    rw [vp]
    have hb' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ clockB s*r^2)
    change ‖u‖^2 ≤ _ at hu
    change s*‖u‖*‖du‖ ≤ _ at hdu
    have hmain := mul_le_mul_of_nonneg_left nd (mul_nonneg hs.le (norm_nonneg u))
    have hscale : s*‖u‖*((|db| *r^2/4)*‖u‖+‖du‖) =
        clockB s*r^2*‖u‖^2/4+s*‖u‖*‖du‖ := by rw [← hdb]; ring
    rw [hscale] at hmain
    change clockB s*r^2*‖u‖^2 ≤ _ at hb'
    nlinarith only [hb',hmain,hdu,show 0 ≤ clockB s*r^2*‖u‖^2 by positivity]
  have est := form_jet hP.hasDerivAt vjet g
  rw [vp] at est
  have hA := mul_le_mul hdp hu (sq_nonneg _) (mul_nonneg hC hl)
  have hB := mul_le_mul hpv kj (mul_nonneg hs.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg hC (add_nonneg wp hl))
  rw [vp] at hB
  have alg : clockB s*r^2*(weight r+l)^2 ≤ l*weight r+2*l^2+clockB s*l^2*r^2 := by
    have h₁ := mul_le_mul_of_nonneg_right wle (mul_nonneg bp wp)
    have h₂ := mul_le_mul_of_nonneg_right wle (mul_nonneg bp hl)
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hb wp,mul_le_mul_of_nonneg_right hb hl]
  have coef : s*(3*|deriv (fun t => multiplier U t r) s| *‖u‖^2+
       6*|multiplier U s r| *(‖u‖*‖D‖)) ≤ 24*C^2*(l*weight r+l^2+clockB s*l^2*r^2) := by
    change s*|_| *‖u‖^2 ≤ _ at hA
    nlinarith only [hA,hB,mul_le_mul_of_nonneg_left alg (sq_nonneg C),
      mul_nonneg (sq_nonneg C) (mul_nonneg hl wp),mul_nonneg (sq_nonneg C) (sq_nonneg l),
      mul_nonneg (sq_nonneg C) (mul_nonneg (mul_nonneg bp (sq_nonneg l)) (sq_nonneg r))]
  rw [abs_mul,abs_of_pos hs]
  change s*|deriv (fun t => multiplier U t r*(‖V t‖^2*‖g‖^2+2*⟪V t,g⟫_ℝ^2)) s| ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left est hs.le,mul_le_mul_of_nonneg_right coef (sq_nonneg ‖g‖)]

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)

/-- The full local Hessian term gains s^(-1/6) after radial integration.
The three input norms are the Hardy, mass and variance estimates on g. -/
theorem integrated_local_hessian_drift (U : ℝ → ℝ → ℂ) (g : ℝ → ℂ) {s l C E : ℝ}
    (hs : 1 ≤ s) (hl : 0 ≤ l) (hls : l ≤ s^(-(2/3):ℝ)) (hb : clockB s ≤ l)
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hjet : ∀ r, 0 < r → DifferentiableAt ℝ (fun t => U t r) s ∧
      DifferentiableAt ℝ (fun t => multiplier U t r) s ∧
      ‖U s r‖^2 ≤ C*(weight r+l) ∧ s*‖U s r‖*‖deriv (fun t => U t r) s‖ ≤ C*l ∧
      |multiplier U s r| ≤ C*(weight r+l) ∧ s*|deriv (fun t => multiplier U t r) s| ≤ C*l)
    (meas : AEStronglyMeasurable (fun r => r^2*|s*deriv (fun t => form U t r (g r)) s|) μ)
    (i₀ : Integrable (fun r => ‖g r‖^2) μ)
    (i₂ : Integrable (fun r => r^2*‖g r‖^2) μ)
    (i₄ : Integrable (fun r => r^4*‖g r‖^2) μ)
    (n₀ : (∫ r, ‖g r‖^2 ∂μ) ≤ s^(1/2:ℝ)*E)
    (n₂ : (∫ r, r^2*‖g r‖^2 ∂μ) ≤ s*E)
    (n₄ : (∫ r, r^4*‖g r‖^2 ∂μ) ≤ s^2*E) :
    Integrable (fun r => r^2*|s*deriv (fun t => form U t r (g r)) s|) μ ∧
      (∫ r, r^2*|s*deriv (fun t => form U t r (g r)) s| ∂μ) ≤ 72*C^2*s^(-(1/6):ℝ)*E := by
  have sp : 0 < s := zero_lt_one.trans_le hs
  have bp : 0 ≤ clockB s := by unfold clockB; positivity
  let B := fun r : ℝ => 24*C^2*(l*‖g r‖^2+l^2*(r^2*‖g r‖^2)+(clockB s*l^2)*(r^4*‖g r‖^2))
  have iB : Integrable B μ := (((i₀.const_mul l).add (i₂.const_mul (l^2))).add
    (i₄.const_mul (clockB s*l^2))).const_mul (24*C^2)
  have major : ∀ᵐ r ∂μ, |r^2*(|s*deriv (fun t => form U t r (g r)) s|)| ≤ B r := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
    obtain ⟨du,dp,h₁,h₂,h₃,h₄⟩ := hjet r hr
    have est := physical_local_hessian_drift U (g r) sp hl hb hC du dp h₁ h₂ h₃ h₄
    have wle : r^2*weight r ≤ 1 := by
      unfold weight
      rw [mul_one_div]
      apply (div_le_one (by positivity)).2
      linarith
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_left est (sq_nonneg r),
      mul_le_mul_of_nonneg_left wle (by positivity : 0 ≤ 24*C^2*l*‖g r‖^2)]
  have iA := iB.mono' meas (by simpa only [Real.norm_eq_abs] using major)
  refine ⟨iA,(integral_mono_ae iA iB (major.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  dsimp only [B]
  have i12 : Integrable (fun r => l*‖g r‖^2+l^2*(r^2*‖g r‖^2)) μ := (i₀.const_mul l).add (i₂.const_mul (l^2))
  rw [integral_const_mul,integral_add i12 (i₄.const_mul (clockB s*l^2)),
    integral_add (i₀.const_mul l) (i₂.const_mul (l^2)),integral_const_mul,integral_const_mul,integral_const_mul]
  have hsq : l^2 ≤ s^(-(4/3):ℝ) := by
    have h := pow_le_pow_left₀ hl hls 2
    rwa [← Real.rpow_mul_natCast sp.le,show (-(2/3):ℝ)*(2:ℕ)= -(4/3) by norm_num] at h
  have hbs : clockB s ≤ s^(-1:ℝ) := by
    rw [Real.rpow_neg_one]
    unfold clockB
    rw [← one_div]
    apply (div_le_div_iff₀ (by positivity) sp).2
    linarith
  have pp (a b : ℝ) : s^a*s^b = s^(a+b) := (Real.rpow_add sp a b).symm
  have j : s^(-(1/3):ℝ) ≤ s^(-(1/6):ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have j₀ : l*s^(1/2:ℝ) ≤ s^(-(1/6):ℝ) := by
    exact (mul_le_mul_of_nonneg_right hls (by positivity)).trans_eq (by rw [pp]; norm_num)
  have j₂ : l^2*s ≤ s^(-(1/6):ℝ) := by
    apply (mul_le_mul_of_nonneg_right hsq sp.le).trans
    calc
      s^(-(4/3):ℝ)*s = s^(-(4/3):ℝ)*s^(1:ℝ) := by rw [Real.rpow_one]
      _ = s^(-(1/3):ℝ) := by rw [pp]; norm_num
      _ ≤ _ := j
  have j₄ : (clockB s*l^2)*s^2 ≤ s^(-(1/6):ℝ) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul hbs hsq (sq_nonneg _) (by positivity)) (sq_nonneg s)).trans
    calc
      _ = (s^(-1:ℝ)*s^(-(4/3):ℝ))*s^(2:ℝ) := by simp
      _ = s^(-(1/3):ℝ) := by rw [pp,pp]; norm_num
      _ ≤ _ := j
  have h₀ := mul_le_mul_of_nonneg_left n₀ hl
  have h₂ := mul_le_mul_of_nonneg_left n₂ (sq_nonneg l)
  have h₄ := mul_le_mul_of_nonneg_left n₄ (mul_nonneg bp (sq_nonneg l))
  have ht : l*(∫ r, ‖g r‖^2 ∂μ)+l^2*(∫ r, r^2*‖g r‖^2 ∂μ)+
      clockB s*l^2*(∫ r, r^4*‖g r‖^2 ∂μ) ≤ 3*s^(-(1/6):ℝ)*E := by
    nlinarith only [h₀,h₂,h₄,mul_le_mul_of_nonneg_right j₀ hE,mul_le_mul_of_nonneg_right j₂ hE,
      mul_le_mul_of_nonneg_right j₄ hE]
  nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 24*C^2)]

#print axioms integrated_local_hessian_drift

#print axioms physical_local_hessian_drift
end HBL.TypeIIDynamicSelection.QuadraticLocalHessian
