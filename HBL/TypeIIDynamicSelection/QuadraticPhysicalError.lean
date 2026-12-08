import HBL.TypeIIDynamicSelection.QuadraticCriticalDilation
import HBL.TypeIIDynamicSelection.QuadraticTrapCoercivity
import HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive

/-! Return from the lens perturbation to the physical radial energy coordinate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticPhysicalError
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticCriticalDilation HBL.TypeIIDynamicSelection.QuadraticLensDynamics
open HBL.TypeIIDynamicSelection.QuadraticTrapCoercivity HBL.TypeIIDynamicSelection.QuadraticWeakTube
open HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive HBL.TypeIIDynamicSelection.QuadraticQuarticDerivative
open HBL.TypeIIDynamicSelection.HartreeThresholdCubic HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private theorem spatial_phase (b r : ℝ) :
    HasDerivAt (phase b) (phase b r * (Complex.I*b*r/2)) r := by
  have h := (((((hasDerivAt_id r).pow 2).const_mul b).div_const 4).ofReal_comp.const_mul Complex.I).cexp
  apply h.congr_deriv
  simp only [phase, Nat.cast_ofNat, Nat.reduceSub, pow_one, Complex.ofReal_div,
    Complex.ofReal_mul, Pi.pow_apply, id_eq, Complex.ofReal_ofNat, mul_one]
  push_cast
  ring

private theorem grad_bound {e : RayL2} {g : ℝ → ℂ} {b : ℝ}
    (h : ∀ r : ℝ, 0<r → energyPrimitive e r = phase b r*(r:ℂ)*g r)
    (hg : ∀ᵐ r ∂μ, DifferentiableAt ℝ g r) :
    ∀ᵐ r ∂μ, ‖e r‖^2 ≤ 3*(‖g r‖^2 + (r*‖deriv g r‖)^2 + (b^2/4)*trapDensity g r) := by
  filter_upwards [primitive_jet e,hg,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r he hd hr
  have rp : 0<r := hr
  have jet := (((spatial_phase b r).mul ((hasDerivAt_id r).ofReal_comp)).mul hd.hasDerivAt)
  have obs := he.unique (jet.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds rp] with x hx using h x hx))
  have eq : e r = (phase b r * (Complex.I * b * r / 2) * r)*g r + phase b r*g r +
      phase b r*(r:ℂ)*deriv g r := by
    rw [obs]
    simp only [id_eq,Complex.ofReal_one,mul_one,Pi.mul_apply]
    ring
  have a1 := norm_add_le (phase b r * (Complex.I*b*r/2) *r*g r) (phase b r*g r)
  have a2 := norm_add_le (phase b r * (Complex.I*b*r/2) *r*g r+phase b r*g r) (phase b r*(r:ℂ)*deriv g r)
  rw [eq]
  have bt := a2.trans (add_le_add a1 (le_refl _))
  simp only [norm_mul,norm_div,phase_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos rp,Complex.norm_ofNat,one_mul] at bt
  have q := pow_le_pow_left₀ (norm_nonneg _) bt 2
  let A := |b|/2*r^2*‖g r‖
  let B := ‖g r‖
  let C := r*‖deriv g r‖
  have j : (|b| * r/2*r*‖g r‖+‖g r‖+r*‖deriv g r‖)^2 = (A+B+C)^2 := by dsimp [A,B,C]; ring
  rw [j] at q
  have h3 : (A+B+C)^2 ≤ 3*(A^2+B^2+C^2) := by nlinarith [sq_nonneg (A-B),sq_nonneg (B-C),sq_nonneg (C-A)]
  apply q.trans (h3.trans_eq ?_)
  dsimp [A,B,C,trapDensity]
  rw [mul_pow,mul_pow,div_pow,sq_abs]
  ring

private theorem full_ae (a d : ℝ) (v : RayL2) :
    ∀ᵐ r ∂μ, DifferentiableAt ℝ (fullField a d v) r := by
  filter_upwards [ae_hasDerivAt_rayField v] with r hr
  have t : DifferentiableAt ℝ (threshold a d) r := by
    change DifferentiableAt ℝ (fun x => Complex.mk (a*((1-x^2)/(2*(1+x^2)))*(Real.sqrt 1/Real.sqrt (1^2+x^2))) (d*(Real.sqrt 1/Real.sqrt (1^2+x^2)))) r
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop (disch := positivity)
  exact t.add hr.differentiableAt

/-- The constant in the squared error estimate depends only on the explicit
radial Hardy and gradient constants in the trapped coercivity theorem. -/
def errorConstant : ℝ := 3*((2304*Real.pi+8)+(73728*Real.pi+20)+2)

/-- The differentiated quadratic phase, including its radial variance cost,
is controlled for the actual trapped perturbation. -/
theorem chirped_energy {e : RayL2} (a d : ℝ) (v : RayL2) {s : ℝ} (hs : 4≤s)
    (pos : ∀ᵐ r : ℝ, r≤0 → e r=0)
    (variance : Integrable (trapDensity (fullField a d v)) μ)
    (field : ∀ r : ℝ, 0<r → energyPrimitive e r = phase (-clockB s) r*(r:ℂ)*fullField a d v r) :
    ‖e‖^2 ≤ errorConstant*Real.sqrt s*reducedEnergy (Real.sqrt s) v (fullField a d v) := by
  let g := fullField a d v
  let M := Real.sqrt s
  let E := reducedEnergy M v g
  have sp : 0<s := by linarith
  have m2 : M^2=s := Real.sq_sqrt sp.le
  have hM : 2≤M := by nlinarith [Real.sqrt_nonneg s]
  have J0 : 0 ≤ ∫ r,trapDensity g r ∂μ := integral_nonneg (fun r => by dsimp [trapDensity]; positivity)
  have en : 0≤E := by dsimp only [E,reducedEnergy]; positivity
  obtain ⟨ig,bg⟩ := trapped_physical_gradient a d v hM variance
  obtain ⟨ih,bh⟩ := trapped_hardy a d v hM variance
  have eSq : ‖e‖^2 = ∫ r in Ioi (0:ℝ), ‖e r‖^2 := by
    rw [← real_inner_self_eq_norm_sq (x:=e),L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply (setIntegral_eq_integral_of_ae_compl_eq_zero _).symm
    filter_upwards [pos] with r hr hn
    simp [hr (le_of_not_gt hn)]
  have ie := ((Lp.memLp e).integrable_norm_pow (by norm_num : (2:ℕ) ≠0)).integrableOn (s:=Ioi 0)
  rw [eSq]
  apply (integral_mono_ae ie (((ih.add ig).add (variance.const_mul ((-clockB s)^2/4))).const_mul 3)
    (grad_bound field (full_ae a d v))).trans
  change (∫ r,3*((‖g r‖^2+(r*‖deriv g r‖)^2)+((-clockB s)^2/4)*trapDensity g r) ∂μ) ≤ _
  have hi : Integrable (fun r => ‖g r‖^2 + (r*‖deriv g r‖)^2) μ := ih.add ig
  have iv : Integrable (fun r => (-clockB s)^2/4*trapDensity g r) μ := variance.const_mul _
  have ihp : Integrable (fun r => ‖g r‖^2) μ := ih
  have igp : Integrable (fun r => (r*‖deriv g r‖)^2) μ := ig
  rw [integral_const_mul,integral_add hi iv,integral_add ihp igp,integral_const_mul]
  have var : ∫ r,trapDensity g r ∂μ ≤ 18*M^4*E := by
    dsimp [E,reducedEnergy]
    have ne : 18*M^4≠0 := by positivity
    rw [mul_add,←mul_div_assoc,mul_div_cancel_left₀ _ ne]
    nlinarith only [mul_nonneg (show 0 ≤ 18*M^4 by positivity) (sq_nonneg ‖v‖)]
  have phase : (-clockB s)^2/4 * (∫r,trapDensity g r ∂μ) ≤ 2*E := by
    apply (mul_le_mul_of_nonneg_left var (by positivity)).trans_eq
    dsimp [clockB]
    rw [show M^4=s^2 by rw [show 4=2*2 by decide,pow_mul,m2]]
    field_simp
    ring
  change _ ≤ errorConstant*M*E
  change _ ≤ (73728*Real.pi+20)*M*E at bg
  change _ ≤ (2304*Real.pi+8)*M*E at bh
  dsimp [errorConstant]
  nlinarith only [bg,bh,phase,mul_nonneg (sub_nonneg.mpr (by linarith : 1≤M)) en]

/-- Undoing the critical spatial dilation does not introduce a power of the
physical concentration scale. -/
theorem physical_energy_difference (q ref : RayL2) (a d : ℝ) (v : RayL2) {s l : ℝ}
    (hs : 4≤s) (hl : 0<l)
    (pos : ∀ᵐ r : ℝ, r≤0 → q r=0) (posRef : ∀ᵐ r : ℝ, r≤0 → ref r=0)
    (variance : Integrable (trapDensity (fullField a d v)) μ)
    (physical : ∀ r : ℝ, 0<r → rayField q r - rayField ref r =
      (Real.sqrt l : ℂ) * phase (-clockB s) (l*r) * fullField a d v (l*r)) :
    ‖q-ref‖^2 ≤ errorConstant*Real.sqrt s*reducedEnergy (Real.sqrt s) v (fullField a d v) := by
  let e := dilate l⁻¹ (inv_pos.mpr hl) (q-ref)
  have p : ∀ᵐ r : ℝ, r≤0 → (q-ref) r=0 := by
    filter_upwards [pos,posRef,Lp.coeFn_sub q ref] with r h1 h2 h3 hr
    simp only [h3,Pi.sub_apply,h1 hr,h2 hr,sub_self]
  rw [← dilate_isometry (inv_pos.mpr hl) (q-ref)]
  apply chirped_energy a d v hs (dilate_positive _ p) variance
  intro r hr
  let x := l⁻¹*r
  have xp : 0<x := mul_pos (inv_pos.mpr hl) hr
  have lx : l*x=r := by dsimp [x]; field_simp
  have id (u : RayL2) : energyPrimitive u x = (x:ℂ)*rayField u x := by
    unfold rayField; field_simp [Complex.ofReal_ne_zero.mpr xp.ne']
  have ph := physical x xp
  rw [lx] at ph
  rw [primitive_dilate _ hr.le,primitive_sub]
  change (Real.sqrt l⁻¹)⁻¹ • (energyPrimitive q x - energyPrimitive ref x) = _
  rw [id q,id ref,←mul_sub,ph,Real.sqrt_inv,inv_inv,Complex.real_smul]
  dsimp [x]
  push_cast
  have hroot : ((Real.sqrt l:ℝ):ℂ)^2 = (l:ℂ) := by exact_mod_cast Real.sq_sqrt hl.le
  field_simp [Complex.ofReal_ne_zero.mpr hl.ne']
  linear_combination (phase (-clockB s) r * (r:ℂ)*fullField a d v r) * hroot

#print axioms physical_energy_difference
end HBL.TypeIIDynamicSelection.QuadraticPhysicalError
