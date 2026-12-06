import HBL.V7.SphericalSeparated
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
Ground-state transform on all real compactly supported smooth tests
in the actual three-dimensional Euclidean space (not only radial tests).
Use the divergence of x/(1+|x|²) and ordinary integration by parts.
-/
noncomputable section
open Set MeasureTheory
namespace HBL.V7.GroundState
open HBL.V7.Spherical

def basis (i : Fin 3) : E3 := EuclideanSpace.single i 1
def d (f : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ := fderiv ℝ f x (basis i)
def Q (x : E3) : ℝ := 1+‖x‖^2
def R (x : E3) : ℝ := Real.sqrt (Q x)
def W (x : E3) : ℝ := (R x)⁻¹
def V (x : E3) : ℝ := 3/(Q x)^2
def b (i : Fin 3) (x : E3) : ℝ := x i/Q x
def grad (f : E3 → ℝ) (x : E3) : E3 :=
  (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f x)

theorem grad_coord (f : E3 → ℝ) (x : E3) (i : Fin 3) :
    grad f x i = d f i x := by
  have h := InnerProductSpace.toDual_symm_apply
    (x := basis i) (y := fderiv ℝ f x)
  change inner ℝ (grad f x) (basis i) = d f i x at h
  simpa [basis,EuclideanSpace.inner_single_right] using h

theorem grad_sq (f : E3 → ℝ) (x : E3) :
    ‖grad f x‖^2 = ∑ i : Fin 3,(d f i x)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [grad_coord]

theorem Q_pos (x : E3) : 0 < Q x := by unfold Q; positivity
theorem R_pos (x : E3) : 0 < R x := Real.sqrt_pos.2 (Q_pos x)
theorem R_sq (x : E3) : R x ^ 2 = Q x := Real.sq_sqrt (Q_pos x).le

theorem Q_deriv (x : E3) :
    HasFDerivAt Q (2 • innerSL ℝ x) x := by
  have h := (hasFDerivAt_const (1:ℝ) x).add
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt Q (0 + 2 • innerSL ℝ x) x at h
  rwa [zero_add] at h

theorem inner_basis (x : E3) (i : Fin 3) :
    inner ℝ x (basis i) = x i := by
  simp [basis,EuclideanSpace.inner_single_right]

theorem R_deriv (x : E3) :
    HasFDerivAt R ((1/R x) • innerSL ℝ x) x := by
  have h := (Q_deriv x).sqrt (Q_pos x).ne'
  change HasFDerivAt R ((1/(2*R x)) • ((2:ℕ) • innerSL ℝ x)) x at h
  have he : (1/(2*R x))*(2:ℝ) = 1/R x := by
    field_simp [(R_pos x).ne']
  have he' : ((1/(2*R x)) • ((2:ℕ) • innerSL ℝ x)) =
      (1/R x) • innerSL ℝ x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat,smul_smul,he]
  rw [he'] at h
  exact h

theorem dR (x : E3) (i : Fin 3) : d R i x = x i/R x := by
  unfold d
  rw [(R_deriv x).fderiv]
  change (1/R x)*inner ℝ x (basis i) = _
  rw [inner_basis]
  ring

theorem b_diff (i : Fin 3) (x : E3) :
    DifferentiableAt ℝ (b i) x := by
  have h := (hasDerivAt_inv (Q_pos x).ne').comp_hasFDerivAt x (Q_deriv x)
  have hb := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).mul h
  exact (show DifferentiableAt ℝ (fun y : E3 => y i*(Q y)⁻¹) x from
    hb.differentiableAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun y => (div_eq_mul_inv (y i) (Q y)).symm))

theorem db (i : Fin 3) (x : E3) :
    d (b i) i x = 1/Q x-2*(x i)^2/(Q x)^2 := by
  have h := (hasDerivAt_inv (Q_pos x).ne').comp_hasFDerivAt x (Q_deriv x)
  have hb := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).mul h
  have hb' : HasFDerivAt (b i)
      ((Q x)⁻¹ • EuclideanSpace.proj i +
        x i • ((-((Q x)^2)⁻¹) • (2 • innerSL ℝ x))) x := by
    convert hb using 1
    · funext y
      change y i/Q y = y i*(Q y)⁻¹
      exact div_eq_mul_inv _ _
    · ext y
      simp only [add_apply,smul_apply,smul_eq_mul,
        innerSL_apply_apply,EuclideanSpace.coe_proj,Function.comp_apply]
      ring
  unfold d
  rw [hb'.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,EuclideanSpace.coe_proj]
  rw [inner_basis]
  have he : (basis i) i = 1 := by simp [basis]
  rw [he]
  ring

theorem R_continuous : Continuous R :=
  continuous_iff_continuousAt.mpr fun x => (R_deriv x).continuousAt
theorem Q_continuous : Continuous Q := by unfold Q; fun_prop
theorem W_continuous : Continuous W := R_continuous.inv₀ (fun x => (R_pos x).ne')
theorem b_continuous (i : Fin 3) : Continuous (b i) :=
  continuous_iff_continuousAt.mpr fun x => (b_diff i x).continuousAt
theorem db_continuous (i : Fin 3) : Continuous (d (b i) i) := by
  rw [show d (b i) i = fun x => 1/Q x-2*(x i)^2/(Q x)^2 from funext (db i)]
  have hp := Q_continuous
  have hcoord : Continuous (fun x : E3 => x i) :=
    (EuclideanSpace.proj i).continuous
  exact (continuous_const.div hp (fun x => (Q_pos x).ne')).sub
    ((continuous_const.mul (hcoord.pow 2)).div (hp.pow 2)
      (fun x => pow_ne_zero 2 (Q_pos x).ne'))

theorem d_continuous {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (d f i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem d_compact {f : E3 → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (d f i) := hf.fderiv_apply ℝ (basis i)

theorem compact_mul_integrable {f h : E3 → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hcf : HasCompactSupport f) : Integrable (fun x => f x*h x) :=
  (hf.mul hh).integrable_of_hasCompactSupport hcf.mul_right

theorem d_square {g : E3 → ℝ} (hg : Differentiable ℝ g) (i : Fin 3) (x : E3) :
    d (fun y => g y*g y) i x = 2*g x*d g i x := by
  have h := (hg x).hasFDerivAt.mul (hg x).hasFDerivAt
  change HasFDerivAt (fun y => g y*g y) (g x • fderiv ℝ g x + g x • fderiv ℝ g x) x at h
  unfold d
  rw [h.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem directional_ground_identity {g : E3 → ℝ} (hg : Differentiable ℝ g)
    (i : Fin 3) (x : E3) :
    W x^2*(d (fun y => g y*R y) i x)^2 =
      (d g i x)^2+b i x*d (fun y => g y*g y) i x+
        (x i)^2/(Q x)^2*(g x)^2 := by
  have h := (hg x).hasFDerivAt.mul (R_deriv x)
  change HasFDerivAt (fun y => g y*R y) (g x • ((1/R x) • innerSL ℝ x) + R x • fderiv ℝ g x) x at h
  have he : d (fun y => g y*R y) i x =
      g x*(x i/R x)+R x*d g i x := by
    unfold d
    rw [h.fderiv]
    simp only [add_apply,smul_apply,
      smul_eq_mul,innerSL_apply_apply,inner_basis]
    ring
  rw [he,d_square hg]
  unfold W b
  rw [← R_sq x]
  field_simp [(R_pos x).ne']
  ring

theorem ibp_b {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (i : Fin 3) :
    (∫ x, b i x*d (fun y => g y*g y) i x) =
      -(∫ x, d (b i) i x*(g x*g x)) := by
  let G : E3 → ℝ := fun x => g x*g x
  have hG : ContDiff ℝ 1 G := hg.mul hg
  have hGc : HasCompactSupport G := hc.mul_right
  have hdc := d_continuous hG i
  have hdcs := d_compact hGc i
  have h1 : Integrable (fun x => d (b i) i x*G x) := by
    have h := compact_mul_integrable hG.continuous (db_continuous i) hGc
    simpa only [mul_comm] using h
  have h2 : Integrable (fun x => b i x*d G i x) := by
    have h := compact_mul_integrable hdc (b_continuous i) hdcs
    simpa only [mul_comm] using h
  have h3 : Integrable (fun x => b i x*G x) := by
    have h := compact_mul_integrable hG.continuous (b_continuous i) hGc
    simpa only [mul_comm] using h
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := basis i) h1 h2 h3 (fun x _ => b_diff i x)
    (fun x _ => hG.differentiable (by norm_num) x)

def kinetic (g : E3 → ℝ) (x : E3) : ℝ := ∑ i : Fin 3,(d g i x)^2
def density (g : E3 → ℝ) (x : E3) : ℝ :=
  kinetic g x-V x*g x^2

theorem divergence_identity (x : E3) :
    (∑ i : Fin 3, (-(d (b i) i x)+(x i)^2/(Q x)^2)) = -V x := by
  simp_rw [db]
  rw [show (fun i : Fin 3 => -(1/Q x-2*(x i)^2/(Q x)^2)+(x i)^2/(Q x)^2) =
      fun i => -(1/Q x)+(3/(Q x)^2)*(x i)^2 by funext i; ring]
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold V Q
  field_simp [show (1+‖x‖^2:ℝ) ≠ 0 by positivity]
  ring

theorem ground_state_transform (g : E3 → ℝ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    (∫ x, density g x) =
      ∫ x, W x^2*‖grad (fun y => g y/W y) x‖^2 := by
  have hdiff := hg.differentiable (by norm_num : (1:WithTop ℕ∞) ≠ 0)
  have hGR : ContDiff ℝ 1 (fun x => g x*R x) := by
    have hQ : ContDiff ℝ 1 Q := by
      unfold Q
      exact contDiff_const.add (contDiff_norm_sq ℝ)
    exact hg.mul (hQ.sqrt (fun x => (Q_pos x).ne'))
  have hGRc : HasCompactSupport (fun x => g x*R x) := hc.mul_right
  have hratio : (fun x => g x/W x) = fun x => g x*R x := by
    funext x
    unfold W
    rw [div_inv_eq_mul]
  rw [hratio]
  have hA (i : Fin 3) : Integrable (fun x => (d g i x)^2) := by
    simpa only [pow_two] using compact_mul_integrable
      (d_continuous hg i) (d_continuous hg i) (d_compact hc i)
  have hB (i : Fin 3) : Integrable (fun x => b i x*d (fun y => g y*g y) i x) := by
    have h := compact_mul_integrable (d_continuous (hg.mul hg) i) (b_continuous i)
      (d_compact hc.mul_right i)
    simpa only [mul_comm] using h
  have hC (i : Fin 3) : Integrable (fun x => (x i)^2/(Q x)^2*(g x)^2) := by
    have hp : Continuous (fun x : E3 => (x i)^2/(Q x)^2) :=
      ((EuclideanSpace.proj i).continuous.pow 2).div (Q_continuous.pow 2)
        (fun x => pow_ne_zero 2 (Q_pos x).ne')
    have h := compact_mul_integrable (hg.continuous.mul hg.continuous) hp hc.mul_right
    apply h.congr
    exact Filter.Eventually.of_forall (fun x => by simp only [Pi.mul_apply, pow_two]; ring)
  have hD (i : Fin 3) : Integrable (fun x => d (b i) i x*(g x)^2) := by
    have h := compact_mul_integrable (hg.continuous.mul hg.continuous)
      (db_continuous i) hc.mul_right
    apply h.congr
    exact Filter.Eventually.of_forall (fun x => by simp only [Pi.mul_apply, pow_two]; ring)
  have hE (i : Fin 3) : Integrable (fun x => W x^2*(d (fun y => g y*R y) i x)^2) := by
    have h := compact_mul_integrable
      ((d_continuous hGR i).mul (d_continuous hGR i))
      (W_continuous.pow 2) (d_compact hGRc i).mul_right
    apply h.congr
    exact Filter.Eventually.of_forall (fun x => by simp only [Pi.mul_apply, Pi.pow_apply, pow_two]; ring)
  have hpoint (x : E3) : density g x =
      ∑ i : Fin 3, ((d g i x)^2-d (b i) i x*(g x)^2+
        (x i)^2/(Q x)^2*(g x)^2) := by
    unfold density kinetic
    have hdiv := divergence_identity x
    calc
      _ = (∑ i : Fin 3,(d g i x)^2) + (-V x)*g x^2 := by ring
      _ = (∑ i : Fin 3,(d g i x)^2) +
          (∑ i : Fin 3, (-(d (b i) i x)+(x i)^2/(Q x)^2))*g x^2 := by rw [hdiv]
      _ = _ := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
  simp_rw [grad_sq,Finset.mul_sum,hpoint]
  have hF (i : Fin 3) : Integrable (fun x => (d g i x)^2-d (b i) i x*(g x)^2+(x i)^2/(Q x)^2*(g x)^2) := ((hA i).sub (hD i)).add (hC i)
  rw [integral_finsetSum Finset.univ (fun i _ => hF i),
    integral_finsetSum Finset.univ (fun i _ => hE i)]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [directional_ground_identity hdiff i]
  have hAD : Integrable (fun x => (d g i x)^2-d (b i) i x*(g x)^2) := (hA i).sub (hD i)
  have hAB : Integrable (fun x => (d g i x)^2+b i x*d (fun y => g y*g y) i x) := (hA i).add (hB i)
  rw [integral_add hAD (hC i),integral_sub (hA i) (hD i),
    integral_add hAB (hC i),integral_add (hA i) (hB i)]
  have h := ibp_b hg hc i
  have h' : (∫ x, b i x*d (fun y => g y*g y) i x) =
      -(∫ x, d (b i) i x*(g x)^2) := by
    rw [h]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  linarith

theorem ground_state_nonnegative (g : E3 → ℝ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : 0 ≤ ∫ x, density g x := by
  rw [ground_state_transform g hg hc]
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)

#print axioms grad_sq
#print axioms db
#print axioms divergence_identity
#print axioms directional_ground_identity
#print axioms ibp_b
#print axioms ground_state_transform
#print axioms ground_state_nonnegative
end HBL.V7.GroundState
