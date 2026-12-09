import HBL.TypeIIDynamicSelection.HartreePhaseForm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.HartreeNeutralMoments

abbrev ray : Measure ℝ := volume.restrict (Ioi 0)
def x (r : ℝ) := (1+r^2)⁻¹
def W (r : ℝ) := (Real.sqrt (1+r^2))⁻¹
def trial (r : ℝ) := -W r^3+6*W r^5-4*W r^7
def flux (r : ℝ) := r^3*(x r^2-(2/3)*x r^3)
private def j (n : ℕ) (r : ℝ) := x r ^ n
private def J (n : ℕ) := ∫ r, j n r ∂ray

theorem Wsq (r : ℝ) : W r^2=x r := by
  unfold W x
  rw [inv_pow,Real.sq_sqrt (by positivity)]

private theorem x_pos (r : ℝ) : 0 < x r := by unfold x; positivity
private theorem x_le (r : ℝ) : x r ≤ 1 := by
  unfold x
  exact inv_le_one_of_one_le₀ (by nlinarith only [sq_nonneg r])

private theorem ij (n : ℕ) : Integrable (j (n+1)) ray := by
  apply integrable_inv_one_add_sq.integrableOn.mono' ((show Measurable (j (n+1)) by unfold j x; fun_prop).aestronglyMeasurable)
  filter_upwards with r
  rw [Real.norm_of_nonneg (by unfold j; exact pow_nonneg (x_pos r).le _)]
  change x r ^ (n+1) ≤ x r
  rw [pow_succ]
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (x_pos r).le (x_le r) (n:=n)) (x_pos r).le

private theorem xjet (r : ℝ) : HasDerivAt x (-2*r*x r^2) r := by
  apply ((((hasDerivAt_id r).pow 2).const_add 1).inv (by dsimp; positivity)).congr_deriv
  dsimp [x]
  field_simp

private theorem xs (r : ℝ) : r^2*x r=1-x r := by
  unfold x
  field_simp

private theorem jRec (n : ℕ) :
    (2*((n:ℝ)+1))*J (n+2)=(2*(n:ℝ)+1)*J (n+1) := by
  let G := fun r : ℝ => r*x r^(n+1)
  have jet (r : ℝ) : HasDerivAt G
      ((2*((n:ℝ)+1))*j (n+2) r-(2*(n:ℝ)+1)*j (n+1) r) r := by
    apply ((hasDerivAt_id r).mul ((xjet r).pow (n+1))).congr_deriv
    simp only [id_eq,one_mul, Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,j,pow_succ]
    linear_combination -2*((n:ℝ)+1)*x r^n*x r*(xs r)
  have lim : Tendsto G atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_inv_atTop_zero (𝕜:=ℝ))
    · filter_upwards [Ioi_mem_atTop (0:ℝ)] with r hr
      change 0<r at hr
      exact mul_nonneg hr.le (pow_nonneg (x_pos r).le _)
    · filter_upwards [Ioi_mem_atTop (0:ℝ)] with r hr
      change 0<r at hr
      change r*((1+r^2)⁻¹)^(n+1) ≤ _
      rw [inv_pow,← div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) hr]
      have h := one_le_pow₀ (show 1 ≤ 1+r^2 by nlinarith only [sq_nonneg r]) (n:=n)
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0≤1+r^2 by positivity)]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun r _ => jet r)
      (((ij (n+1)).const_mul (2*((n:ℝ)+1))).sub ((ij n).const_mul (2*(n:ℝ)+1))) lim
  simp only [G,zero_mul,sub_zero] at h
  rw [integral_sub ((ij (n+1)).const_mul _) ((ij n).const_mul _),integral_const_mul,integral_const_mul] at h
  exact sub_eq_zero.mp h

private theorem Jone : J 1 = Real.pi/2 := by
  simp [J,j,x,ray,integral_Ioi_inv_one_add_sq]

private theorem wjet (r : ℝ) : HasDerivAt W (-r*W r^3) r := by
  have h := (Real.hasDerivAt_sqrt (by positivity : 1+r^2≠0)).comp r
    (((hasDerivAt_id r).pow 2).const_add 1)
  apply (h.inv (by dsimp; positivity)).congr_deriv
  dsimp [W]
  field_simp
  linear_combination (2*r*Real.sqrt (1+r^2))*(Real.sq_sqrt (show 0≤1+r^2 by positivity))

private theorem trialJet (r : ℝ) : HasDerivAt trial
    ((-3*W r^2+30*W r^4-28*W r^6)*(-r*W r^3)) r := by
  have hd := wjet r
  apply ((((hd.pow 3).neg.add ((hd.pow 5).const_mul 6)).sub ((hd.pow 7).const_mul 4))).congr_deriv
  dsimp
  ring

private def poly (n : ℕ) : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c::cs, r => c*j (n+1) r + poly (n+1) cs r

private def evalJ (n : ℕ) : List ℝ → ℝ
  | [] => 0
  | c::cs => c*J (n+1) + evalJ (n+1) cs

private theorem ipoly (n : ℕ) (cs : List ℝ) : Integrable (poly n cs) ray ∧
    (∫ r, poly n cs r ∂ray) = evalJ n cs := by
  induction cs generalizing n with
  | nil => simp [poly,evalJ]
  | cons c cs ih =>
    obtain ⟨hi,h⟩ := ih (n+1)
    refine ⟨((ij n).const_mul c).add hi,?_⟩
    simp only [poly,evalJ,integral_add ((ij n).const_mul c) hi,integral_const_mul,J,h]

private theorem Wpos (r : ℝ) : 0<W r := by unfold W; positivity
private theorem rrep (r : ℝ) : r^2=(1-W r^2)/W r^2 := by
  rw [eq_div_iff (pow_ne_zero _ (Wpos r).ne'),Wsq]
  exact xs r

theorem kinetic_integral : Integrable (fun r => r^2*(deriv trial r)^2) ray ∧
    (∫ r, r^2*(deriv trial r)^2 ∂ray) = 795*Real.pi/4096 := by
  have e : (fun r => r^2*(deriv trial r)^2)=poly 0 [0,0,9,-198,1437,-3996,5212,-3248,784] := by
    funext r
    rw [(trialJet r).deriv]
    dsimp [poly,j]
    simp only [←Wsq]
    rw [show ((-3*W r^2+30*W r^4-28*W r^6)*(-r*W r^3))^2 = (-3*W r^2+30*W r^4-28*W r^6)^2*r^2*W r^6 by ring,rrep r]
    field_simp [(Wpos r).ne']
    ring
  rw [e]
  obtain ⟨hi,h⟩ := ipoly 0 [0,0,9,-198,1437,-3996,5212,-3248,784]
  refine ⟨hi,h.trans ?_⟩
  norm_num [evalJ]
  have h0 := Jone
  have h1 := jRec 0
  have h2 := jRec 1
  have h3 := jRec 2
  have h4 := jRec 3
  have h5 := jRec 4
  have h6 := jRec 5
  have h7 := jRec 6
  have h8 := jRec 7
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8
  linarith

theorem mass_integral : Integrable (fun r => r^2*W r^4*trial r^2) ray ∧
    (∫ r, r^2*W r^4*trial r^2 ∂ray) = 101*Real.pi/4096 := by
  have e : (fun r => r^2*W r^4*trial r^2)=poly 0 [0,0,0,1,-13,56,-92,64,-16] := by
    funext r
    dsimp [poly,j,trial]
    simp only [←Wsq]
    rw [rrep r]
    field_simp [(Wpos r).ne']
    ring
  rw [e]
  obtain ⟨hi,h⟩ := ipoly 0 [0,0,0,1,-13,56,-92,64,-16]
  refine ⟨hi,h.trans ?_⟩
  norm_num [evalJ]
  have h0 := Jone
  have h1 := jRec 0
  have h2 := jRec 1
  have h3 := jRec 2
  have h4 := jRec 3
  have h5 := jRec 4
  have h6 := jRec 5
  have h7 := jRec 6
  have h8 := jRec 7
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8
  linarith

theorem charge_integral : Integrable (fun r => r^2*W r*trial r) ray ∧
    (∫ r, r^2*W r*trial r ∂ray) = 0 := by
  have e : (fun r => r^2*W r*trial r)=poly 0 [-1,7,-10,4] := by
    funext r
    dsimp [poly,j,trial]
    simp only [←Wsq]
    rw [rrep r]
    field_simp [(Wpos r).ne']
    ring
  rw [e]
  obtain ⟨hi,h⟩ := ipoly 0 [-1,7,-10,4]
  refine ⟨hi,h.trans ?_⟩
  norm_num [evalJ]
  have h0 := Jone
  have h1 := jRec 0
  have h2 := jRec 1
  have h3 := jRec 2
  norm_num at h1 h2 h3
  linarith

theorem mean_integral : Integrable (fun r => r^2*W r^5*trial r) ray ∧
    (∫ r, r^2*W r^5*trial r ∂ray) = 1*Real.pi/32 := by
  have e : (fun r => r^2*W r^5*trial r)=poly 0 [0,0,-1,7,-10,4] := by
    funext r
    dsimp [poly,j,trial]
    simp only [←Wsq]
    rw [rrep r]
    field_simp [(Wpos r).ne']
    ring
  rw [e]
  obtain ⟨hi,h⟩ := ipoly 0 [0,0,-1,7,-10,4]
  refine ⟨hi,h.trans ?_⟩
  norm_num [evalJ]
  have h0 := Jone
  have h1 := jRec 0
  have h2 := jRec 1
  have h3 := jRec 2
  have h4 := jRec 3
  have h5 := jRec 4
  norm_num at h1 h2 h3 h4 h5
  linarith

theorem baseMass_integral : Integrable (fun r => r^2*W r^6) ray ∧
    (∫ r, r^2*W r^6 ∂ray) = 1*Real.pi/16 := by
  have e : (fun r => r^2*W r^6)=poly 0 [0,1,-1] := by
    funext r
    dsimp [poly,j]
    simp only [←Wsq]
    rw [rrep r]
    field_simp [(Wpos r).ne']
    ring
  rw [e]
  obtain ⟨hi,h⟩ := ipoly 0 [0,1,-1]
  refine ⟨hi,h.trans ?_⟩
  norm_num [evalJ]
  have h0 := Jone
  have h1 := jRec 0
  have h2 := jRec 1
  norm_num at h1 h2
  linarith

theorem dual_integral : Integrable (fun r => r^4*x r^3*(1-(2/3)*x r)^2) ray ∧
    (∫ r, r^4*x r^3*(1-(2/3)*x r)^2 ∂ray) = 29*Real.pi/192 := by
  have e : (fun r => r^4*x r^3*(1-(2/3)*x r)^2)=poly 0 [1,-10/3,37/9,-20/9,4/9] := by
    funext r
    dsimp [poly,j]
    simp only [←Wsq]
    rw [show r^4 = (r^2)^2 by ring,rrep r]
    field_simp [(Wpos r).ne']
    ring
  rw [e]
  obtain ⟨hi,h⟩ := ipoly 0 [1,-10/3,37/9,-20/9,4/9]
  refine ⟨hi,h.trans ?_⟩
  norm_num [evalJ]
  have h0 := Jone
  have h1 := jRec 0
  have h2 := jRec 1
  have h3 := jRec 2
  have h4 := jRec 3
  norm_num at h1 h2 h3 h4
  linarith

def ratio (r : ℝ) := -x r+6*x r^2-4*x r^3
private def lower (r : ℝ) := ratio r-(ratio r)^2/2-1/4

theorem trial_eq (r : ℝ) : trial r=W r*ratio r := by
  unfold trial ratio
  rw [←Wsq]
  ring

private theorem lower_bound (r : ℝ) : |lower r| ≤ 100 := by
  have a := (x_pos r).le
  have b := x_le r
  have h2 := pow_le_one₀ a b (n:=2)
  have h3 := pow_le_one₀ a b (n:=3)
  have u : |ratio r| ≤ 11 := by
    apply abs_le.mpr
    unfold ratio
    constructor <;> nlinarith only [a,b,h2,h3,sq_nonneg (x r),pow_nonneg a 3]
  have q := pow_le_pow_left₀ (abs_nonneg (ratio r)) u 2
  rw [sq_abs] at q
  obtain ⟨l,h⟩ := abs_le.mp u
  unfold lower
  exact abs_le.mpr ⟨by linarith,by nlinarith only [h,sq_nonneg (ratio r)]⟩

private theorem lowerMean :
    (∫r, 3*(r^2*W r^6)*lower r ∂ray)=81*Real.pi/8192 := by
  have e (r : ℝ) : 3*(r^2*W r^6)*lower r=
      3*(r^2*W r^5*trial r)-(3/2)*(r^2*W r^4*trial r^2)-(3/4)*(r^2*W r^6) := by
    rw [trial_eq]
    unfold lower
    ring
  simp_rw [e]
  have im := mean_integral.1
  have iu := mass_integral.1
  have iw := baseMass_integral.1
  have idiff : Integrable (fun r : ℝ => 3*(r^2*W r^5*trial r)-(3/2)*(r^2*W r^4*trial r^2)) ray := (im.const_mul 3).sub (iu.const_mul (3/2))
  rw [integral_sub idiff (iw.const_mul (3/4)),
      integral_sub (im.const_mul 3) (iu.const_mul (3/2)),
      integral_const_mul,integral_const_mul,integral_const_mul,
      mean_integral.2,mass_integral.2,baseMass_integral.2]
  ring

/-- The normalized ground-state row and symmetry give a strictly positive
nonlocal interaction for this signed trial, without positive-definiteness
of the kernel as an operator. -/
theorem kernel_lower (D : ℝ × ℝ → ℝ)
    (hi : Integrable D (ray.prod ray))
    (hn : ∀ᵐ z ∂ray.prod ray, 0 ≤ D z)
    (hs : ∀ z, D z.swap=D z)
    (hr : ∀ᵐ r ∂ray, (∫ y, D (r,y) ∂ray)=3*(r^2*W r^6))
    (htrial : Integrable (fun z : ℝ × ℝ => D z * (ratio z.1*ratio z.2)) (ray.prod ray)) :
    81*Real.pi/4096 ≤ ∫ z, D z*(ratio z.1*ratio z.2) ∂ray.prod ray := by
  let R := fun z : ℝ × ℝ => D z * lower z.1
  have ml : Measurable lower := by unfold lower ratio x; fun_prop
  have ir : Integrable R (ray.prod ray) := by
    apply (hi.norm.const_mul 100).mono' (hi.aestronglyMeasurable.mul (ml.comp measurable_fst).aestronglyMeasurable)
    filter_upwards with z
    change ‖D z*lower z.1‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs (lower _),mul_comm (100:ℝ)]
    exact mul_le_mul_of_nonneg_left (lower_bound _) (norm_nonneg _)
  have isw : Integrable (fun z : ℝ × ℝ => R z.swap) (ray.prod ray) := integrable_swap_iff.mpr ir
  have er : (∫z, R z ∂ray.prod ray)=81*Real.pi/8192 := by
    rw [integral_prod _ ir]
    calc
      _ = ∫r, 3*(r^2*W r^6)*lower r ∂ray := by
        apply integral_congr_ae
        filter_upwards [hr] with r h
        simp [R,integral_mul_const,h]
      _ = _ := lowerMean
  have b : ∀ᵐ z ∂ray.prod ray, R z+R z.swap ≤ D z*(ratio z.1*ratio z.2) := by
    filter_upwards [hn] with z h
    dsimp [R,lower]
    rw [hs,←mul_add]
    apply mul_le_mul_of_nonneg_left _ h
    nlinarith only [sq_nonneg (ratio z.1+ratio z.2-1)]
  have h := integral_mono_ae (ir.add isw) htrial b
  simp only [Pi.add_apply] at h
  rw [integral_add ir isw,integral_prod_swap,er] at h
  linarith


private def A (r : ℝ) := r^2*W r^3*(1-(2/3)*W r^2)
private def H (r : ℝ) := r^3*W r^3*(1-(2/3)*W r^2)

private theorem Hjet (r : ℝ) : HasDerivAt H
    (r^2*trial r+r^2*x r*A r) r := by
  apply (((((hasDerivAt_id r).pow 3).mul ((wjet r).pow 3))).mul
    ((hasDerivAt_const r (1:ℝ)).sub (((wjet r).pow 2).const_mul (2/3)))).congr_deriv
  dsimp [trial,A]
  rw [←Wsq]
  have e := xs r
  rw [←Wsq] at e
  linear_combination (4*r^2*W r^3*(W r-1)*(W r+1))*e

set_option maxHeartbeats 1000000 in
/-- Every compactly supported smooth radial test obeys the same physical
dual estimate, independent of its support and of any Galerkin dimension. -/
theorem neutral_phase_dual {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) :
    (∫r, r^2*trial r*h r ∂ray)^2 ≤
      (29*Real.pi/192)*(∫r, r^2*(deriv h r+r/(1+r^2)*h r)^2 ∂ray) := by
  let B := fun r : ℝ => r*(deriv h r+r/(1+r^2)*h r)
  let L := fun r : ℝ => r^2*trial r*h r
  let S := fun r : ℝ => H r*h r
  have cw : ContDiff ℝ 1 W := by
    unfold W
    exact ((show ContDiff ℝ 1 (fun r : ℝ => 1+r^2) by fun_prop).sqrt (by intro r; positivity)).inv (by intro r; dsimp; positivity)
  have cH : ContDiff ℝ 1 H := by unfold H; fun_prop
  have cA : Continuous A := by unfold A; have := cw.continuous; fun_prop
  have cT : Continuous trial := by unfold trial; have := cw.continuous; fun_prop
  have cD := hc.continuous_deriv le_rfl
  have cB : Continuous B := by unfold B; have := hc.continuous; fun_prop (discharger := intro; positivity)
  have bS : HasCompactSupport B := by
    exact (hs.deriv.add (hs.mul_left (f:=fun r : ℝ => r/(1+r^2)))).mul_left (f:=id)
  have iB : Integrable (fun r => B r^2) ray :=
    ((cB.pow 2).integrable_of_hasCompactSupport (by simpa only [sq,Pi.mul_apply] using bS.mul_right (f':=B))).integrableOn
  have iL : Integrable L ray :=
    (((continuous_id.pow 2).mul cT |>.mul hc.continuous).integrable_of_hasCompactSupport hs.mul_left).integrableOn
  have iAB : Integrable (fun r => A r*B r) ray :=
    ((cA.mul cB).integrable_of_hasCompactSupport bS.mul_left).integrableOn
  have AS (r : ℝ) : A r^2=r^4*x r^3*(1-(2/3)*x r)^2 := by
    rw [←Wsq]
    unfold A
    ring
  have ia : Integrable (fun r => A r^2) ray := by
    simp_rw [AS]
    exact dual_integral.1
  have aval : (∫r, A r^2 ∂ray)=29*Real.pi/192 := by
    simpa only [AS] using dual_integral.2
  have sj (r : ℝ) : deriv S r=L r+A r*B r := by
    rw [show deriv S r = _ from ((Hjet r).mul ((hc.differentiable (by simp) r).hasDerivAt)).deriv]
    dsimp [L,B,H,A,x]
    ring
  have sm : ContDiff ℝ 1 S := cH.mul hc
  have ss : HasCompactSupport S := hs.mul_left
  have zz := ss.integral_Ioi_deriv_eq sm 0
  have sz : S 0=0 := by simp [S,H]
  change (∫r, deriv S r ∂ray) = -(S 0) at zz
  rw [show deriv S=(fun r => L r+A r*B r) from funext sj,sz,neg_zero,integral_add iL iAB] at zz
  let p := ∫r, L r ∂ray
  let c := 29*Real.pi/192
  let q := ∫r, B r^2 ∂ray
  have hp : 0<c := by dsimp [c]; positivity
  have i1 := ia.const_mul (p^2)
  have i2 := iAB.const_mul (2*p*c)
  have i3 := iB.const_mul (c^2)
  have isum : Integrable (fun r => p^2*A r^2+2*p*c*(A r*B r)) ray := i1.add i2
  have non : 0 ≤ ∫r, p^2*A r^2+2*p*c*(A r*B r)+c^2*B r^2 ∂ray := by
    apply integral_nonneg
    intro r
    change 0 ≤ p^2*A r^2+2*p*c*(A r*B r)+c^2*B r^2
    nlinarith only [sq_nonneg (p*A r+c*B r)]
  rw [integral_add isum i3,integral_add i1 i2,integral_const_mul,integral_const_mul,
      integral_const_mul,aval] at non
  change (∫r, L r ∂ray)+(∫r, A r*B r ∂ray)=0 at zz
  have vz : (∫r, A r*B r ∂ray) = -p := by dsimp [p]; linarith
  rw [vz] at non
  change 0 ≤ p^2*c+2*p*c*(-p)+c^2*q at non
  have est : p^2 ≤ c*q := le_of_mul_le_mul_left (a:=c) (by nlinarith only [non]) hp
  have eq (r : ℝ) : B r^2=r^2*(deriv h r+r/(1+r^2)*h r)^2 := mul_pow _ _ _
  simpa only [p,c,q,eq,L] using est

#print axioms neutral_phase_dual
end HBL.TypeIIDynamicSelection.HartreeNeutralMoments

namespace HBL.TypeIIDynamicSelection.HartreeNeutralDirection
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
open HBL.TypeIIDynamicSelection.QuadraticStaticHessian
open HBL.TypeIIDynamicSelection.HartreeNeutralMoments

private def D (z : ℝ × ℝ) := kernel z*W z.1^4*W z.2^4
private def P (g : ℝ → ℝ) (z : ℝ × ℝ) := kernel z*source g z.1*source g z.2

private theorem row (f g : ℝ → ℝ) {r : ℝ} (hr : 0<r) :
    (∫ y, kernel (r,y)*f r*g y ∂ray) = r^2*f r*radialHartreePotential g r := by
  have e (y : ℝ) : kernel (r,y)*f r*g y=(2*Real.pi*hartreeKappa*r*f r)*(y*hartreeRadialLog r y*g y) := by
    unfold kernel
    ring
  simp_rw [e,integral_const_mul]
  unfold radialHartreePotential
  unfold ray
  first | (solve | field_simp) | (field_simp; ring)

/-- A resonance-neutral physical test with quantitative negativity for
the actual nonlocal Hartree Hessian. -/
theorem neutral_negative :
    (∫ r, r^2*W r*trial r ∂ray)=0 ∧
    81*Real.pi/4096 ≤ nonlocalForm trial ∧
    realForm trial ≤ -219*Real.pi/2048 := by
  have iW : Integrable (massDensity W) ray := by
    apply baseMass_integral.1.congr
    filter_upwards with r
    change r^2*W r^6=r^2*W r^4*W r^2
    ring
  have im : Integrable (massDensity trial) ray := mass_integral.1
  have mW : Measurable W := by unfold W; fun_prop
  have mt : Measurable trial := by unfold trial; fun_prop
  have pos : ∀ᵐ r : ℝ ∂ray, 0<r := ae_restrict_mem measurableSet_Ioi
  have iD : Integrable D (ray.prod ray) := by
    apply (sharp_nonlocal_schur W mW iW).1.congr
    filter_upwards with z
    change kernel z*(W z.1^3*W z.1)*(W z.2^3*W z.2)=D z
    unfold D
    ring
  have nn : ∀ᵐ z ∂ray.prod ray, 0 ≤ D z := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ray) (ν:=ray)).ae pos,
      (Measure.quasiMeasurePreserving_snd (μ:=ray) (ν:=ray)).ae pos] with z hx hy
    have h := hartreeRadialLog_nonneg _ _ hx hy
    unfold D kernel hartreeKappa
    positivity
  have sym (z : ℝ × ℝ) : D z.swap = D z := by
    unfold D kernel hartreeRadialLog
    simp only [Prod.fst_swap,Prod.snd_swap]
    rw [abs_sub_comm z.2 z.1,add_comm z.2 z.1]
    ring
  have ground : ∀ᵐ r ∂ray, (∫y, D (r,y) ∂ray)=3*(r^2*W r^6) := by
    filter_upwards [pos] with r hr
    change (∫y, kernel (r,y)*W r^4*W y^4 ∂ray)=_
    rw [row (fun y => W y^4) (fun y => W y^4) hr]
    change r^2*W r^4*radialHartreePotential (fun y => bubble y^4) r=_
    rw [radialHartreePotential_bubble_four hr]
    change r^2*W r^4*(3*W r^2)=_
    ring
  have hP : P trial = (fun z : ℝ × ℝ => D z*(ratio z.1*ratio z.2)) := by
    funext z
    change kernel z*(W z.1^3*trial z.1)*(W z.2^3*trial z.2)=_
    rw [trial_eq,trial_eq]
    unfold D
    ring
  have iP : Integrable (P trial) (ray.prod ray) := (sharp_nonlocal_schur trial mt im).1
  have v : (∫z, P trial z ∂ray.prod ray)=nonlocalForm trial := by
    rw [integral_prod _ iP]
    apply integral_congr_ae
    filter_upwards [pos] with r hr
    exact row (source trial) (source trial) hr
  have h := kernel_lower D iD nn sym ground (hP ▸ iP)
  rw [←hP,v] at h
  refine ⟨charge_integral.2,h,?_⟩
  unfold realForm
  have k : kinetic trial=795*Real.pi/4096 := kinetic_integral.2
  have m : mass trial=101*Real.pi/4096 := mass_integral.2
  linarith

/-- The compactly supported physical phase form controls the pairing with
the same real negative direction, on every spatial support. -/
theorem neutral_imaginary_dual {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) :
    (∫r, r^2*trial r*h r ∂ray)^2 ≤ (29*Real.pi/192)*imagForm h := by
  have c := hc.continuous
  have d := hc.continuous_deriv le_rfl
  have iA : Integrable (fun r : ℝ => r^2*h r^2) ray :=
    (((continuous_id.pow 2).mul (c.pow 2)).integrable_of_hasCompactSupport
      ((show HasCompactSupport (fun r => h r^2) by simpa only [sq,Pi.mul_apply] using hs.mul_right (f':=h)).mul_left)).integrableOn
  have iK : Integrable (fun r : ℝ => r^2*(deriv h r)^2) ray :=
    (((continuous_id.pow 2).mul (d.pow 2)).integrable_of_hasCompactSupport
      ((show HasCompactSupport (fun r => (deriv h r)^2) by
        simpa only [sq,Pi.mul_apply] using hs.deriv.mul_right (f':=deriv h)).mul_left)).integrableOn
  rw [(HBL.TypeIIDynamicSelection.HartreePhaseForm.phase_square_identity hc iA iK).2.1]
  exact neutral_phase_dual hc hs

#print axioms neutral_imaginary_dual

#print axioms neutral_negative
end HBL.TypeIIDynamicSelection.HartreeNeutralDirection
