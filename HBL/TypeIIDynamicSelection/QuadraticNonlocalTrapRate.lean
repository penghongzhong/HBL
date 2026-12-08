import HBL.TypeIIDynamicSelection.QuadraticNonlocalHessian
import HBL.TypeIIDynamicSelection.QuadraticTrapCoercivity

/-! Slow-time drift of the genuine nonlocal linearized Hartree energy on
the trapped perturbation at the quadratic concentration scale. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticNonlocalTrapRate
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
open HBL.TypeIIDynamicSelection.QuadraticBubbleRadiationPotential
open HBL.TypeIIDynamicSelection.HartreeBackgroundSchur
open HBL.TypeIIDynamicSelection.QuadraticNonlocalHessian
open HBL.TypeIIDynamicSelection.QuadraticTrapCoercivity
open HBL.TypeIIDynamicSelection.QuadraticTypeII HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.TerminalMassRigidity

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private def pref := (2*Real.pi*hartreeKappa)*(5*rowMass+4)
def rateConstant (C A : ℝ) := 8*C^2*((12+4*A^2)*schurConstant+
  crossConstant*Real.sqrt Real.pi+schurConstant*A^2+crossConstant*A+pref*A^2)

private theorem powers {z X H M ML JL L A Y : ℝ} (hz : 1 ≤ z) (a0 : 0 ≤ A) (y0 : 0 ≤ Y)
    (hL : 0 ≤ L) (l2 : L ≤ A^2*z^8) (ml0 : 0 ≤ ML) (jl0 : 0 ≤ JL)
    (bx : X ≤ z^3*Y) (bh : H ≤ z^6*Y^2) (bm : M ≤ z^12*Y^2)
    (bml : ML ≤ z^12*Y^2) (bjl : JL ≤ z^24*Y^2) :
    (1/z^8)*schurConstant*(8*H+4*((1/z^12)^2*L+((1/z^12)/(1/z^8))^2)*M)+
    (1/z^12)*(crossConstant*X*Real.sqrt Real.pi*Real.sqrt ML+(1/z^12)*schurConstant*L*ML)+
    (1/z^12)*(1/z^12)*(crossConstant*X*Real.sqrt L*Real.sqrt JL+(1/z^12)*pref*L*JL) ≤
    ((12+4*A^2)*schurConstant+crossConstant*Real.sqrt Real.pi+schurConstant*A^2+crossConstant*A+pref*A^2)*Y^2/z^2 := by
  have zp : 0 < z := by linarith
  have S : 0 ≤ schurConstant := mul_nonneg (abs_nonneg _) rowMass_nonneg
  have K : 0 ≤ crossConstant := by unfold crossConstant; have := rowMass_nonneg; positivity
  have P : 0 ≤ pref := by unfold pref hartreeKappa; have := rowMass_nonneg; positivity
  have sqrt_bound {u v : ℝ} (hv : 0 ≤ v) (h : u ≤ v^2) : Real.sqrt u ≤ v :=
    (Real.sqrt_le_iff).2 ⟨hv,h⟩
  have rM : Real.sqrt ML ≤ z^6*Y := sqrt_bound (by positivity) (bml.trans_eq (by ring))
  have rJ : Real.sqrt JL ≤ z^12*Y := sqrt_bound (by positivity) (bjl.trans_eq (by ring))
  have rL : Real.sqrt L ≤ A*z^4 := sqrt_bound (by positivity) (l2.trans_eq (by ring))
  have b1 : ((1/z^12)^2*L+((1/z^12)/(1/z^8))^2)*M ≤
      ((1/z^12)^2*(A^2*z^8)+((1/z^12)/(1/z^8))^2)*(z^12*Y^2) := by
    calc
      _ ≤ ((1/z^12)^2*L+((1/z^12)/(1/z^8))^2)*(z^12*Y^2) := mul_le_mul_of_nonneg_left bm (by positivity)
      _ ≤ _ := by gcongr
  calc
    _ ≤ (1/z^8)*schurConstant*(8*(z^6*Y^2)+4*(((1/z^12)^2*(A^2*z^8)+((1/z^12)/(1/z^8))^2)*(z^12*Y^2)))+
        (1/z^12)*(crossConstant*(z^3*Y)*Real.sqrt Real.pi*(z^6*Y)+(1/z^12)*schurConstant*(A^2*z^8)*(z^12*Y^2))+
        (1/z^12)*(1/z^12)*(crossConstant*(z^3*Y)*(A*z^4)*(z^12*Y)+(1/z^12)*pref*(A^2*z^8)*(z^24*Y^2)) := by
          rw [mul_assoc 4 _ M]
          gcongr
    _ = 8*schurConstant*Y^2/z^2+4*A^2*schurConstant*Y^2/z^12+4*schurConstant*Y^2/z^4+
        crossConstant*Real.sqrt Real.pi*Y^2/z^3+schurConstant*A^2*Y^2/z^4+
        crossConstant*A*Y^2/z^5+pref*A^2*Y^2/z^4 := by field_simp; ring
    _ ≤ _ := by
      have step (c : ℝ) (n : ℕ) (hn : 2 ≤ n) (hc : 0 ≤ c) : c/z^n ≤ c/z^2 :=
        div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_right₀ hz hn)
      have h₁ := step (4*A^2*schurConstant*Y^2) 12 (by decide) (by positivity)
      have h₂ := step (4*schurConstant*Y^2) 4 (by decide) (by positivity)
      have h₃ := step (crossConstant*Real.sqrt Real.pi*Y^2) 3 (by decide) (by positivity)
      have h₄ := step (schurConstant*A^2*Y^2) 4 (by decide) (by positivity)
      have h₅ := step (crossConstant*A*Y^2) 5 (by decide) (by positivity)
      have h₆ := step (pref*A^2*Y^2) 4 (by decide) (by positivity)
      linear_combination h₁+h₂+h₃+h₄+h₅+h₆

private theorem trapped_work {s L C A : ℝ} (a d : ℝ) (v : RayL2) (hs : 4 ≤ s)
    (ha : 0 ≤ A) (hL : 0 < L) (cutoff : L ≤ A^2*s^((2/3):ℝ))
    (hI : Integrable (trapDensity (fullField a d v)) μ) :
    let g := fullField a d v
    ∃ X : ℝ, 0 ≤ X ∧ (∀ r>0, ‖g r‖ ≤ X/Real.sqrt r) ∧
      Integrable (fun r => ‖g r‖^2) μ ∧ Integrable (fun r => r^2*‖g r‖^2) μ ∧
      8*C^2*workBound g X L (s^(-(2/3):ℝ)) (1/s) (1/s) ≤
        rateConstant C A*s^(-(1/6):ℝ)*((2304*Real.pi+2324)*reducedEnergy (Real.sqrt s) v g) := by
  intro g
  let z := s^((1/12):ℝ)
  have sp : 0 < s := by linarith
  have hz : 1 ≤ z := Real.one_le_rpow (by linarith) (by norm_num)
  have zp : 0 < z := by linarith
  have zpow (n : ℕ) : z^n=s^((1/12:ℝ)*n) := by rw [←Real.rpow_natCast,←Real.rpow_mul sp.le]
  have z2 : 1/z^2=s^(-(1/6):ℝ) := by rw [one_div,zpow,←Real.rpow_neg sp.le]; norm_num
  have z6 : z^6=Real.sqrt s := by rw [zpow,Real.sqrt_eq_rpow]; norm_num
  have z8 : z^8=s^((2/3):ℝ) := by rw [zpow]; norm_num
  have neg8 : 1/z^8=s^(-(2/3):ℝ) := by rw [one_div,z8,←Real.rpow_neg sp.le]
  have z12 : z^12=s := by rw [zpow]; norm_num
  have ht : 2 ≤ z^6 := by rw [z6]; exact (Real.le_sqrt (by norm_num) sp.le).2 (by nlinarith)
  let E := reducedEnergy (z^6) v g
  let N := 2304*Real.pi+2324
  let Y := Real.sqrt (N*E)
  let X := z^3*Y
  have pI : 0 ≤ ∫r,trapDensity g r ∂μ := integral_nonneg fun r => by unfold trapDensity; positivity
  have e0 : 0 ≤ E := by dsimp [E,reducedEnergy]; positivity
  have y0 : 0 ≤ Y := Real.sqrt_nonneg _
  have y2 : Y^2=N*E := Real.sq_sqrt (by dsimp only [N]; positivity)
  have x0 : 0 ≤ X := by dsimp only [X]; positivity
  have bX : ∀ r>0, ‖g r‖ ≤ X/Real.sqrt r := by
    intro r hr
    apply (trapped_pointwise a d v ht hI hr).trans
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_iff.mpr ⟨x0,?_⟩
    change 2306*z^6*E ≤ (z^3*Y)^2
    rw [mul_pow,y2]
    dsimp only [N]
    nlinarith only [show 0 ≤ z^6*E by positivity,show 0 ≤ Real.pi*z^6*E by positivity]
  obtain ⟨iH,bH⟩ := trapped_hardy a d v ht hI
  obtain ⟨iM,bM⟩ := trapped_physical_mass a d v ht hI
  let H := ∫r, ‖g r‖^2 ∂μ
  let M := ∫r, r^2*‖g r‖^2 ∂μ
  let ML := ∫r, r^2*‖g r‖^2 ∂Far.window L
  let JL := ∫r, r^4*‖g r‖^2 ∂Far.window L
  have hp : H ≤ z^6*Y^2 := by
    change H ≤ (2304*Real.pi+8)*z^6*E at bH
    rw [y2]; dsimp only [N]; nlinarith only [bH,show 0 ≤ z^6*E by positivity]
  have mp : M ≤ z^12*Y^2 := by
    change M ≤ 2324*(z^6)^2*E at bM
    rw [y2]; dsimp only [N]; nlinarith only [bM,show 0 ≤ Real.pi*z^12*E by positivity]
  have ml : ML ≤ M := setIntegral_mono_set iM (Eventually.of_forall (fun r => by positivity)) Ioo_subset_Ioi_self.eventuallySubset
  have jl : JL ≤ ∫r, trapDensity g r ∂μ := setIntegral_mono_set hI (Eventually.of_forall (fun r => by dsimp; positivity)) Ioo_subset_Ioi_self.eventuallySubset
  have jp : JL ≤ z^24*Y^2 := by
    have raw : (∫r, trapDensity g r ∂μ) ≤ 18*(z^6)^4*E := by
      dsimp [E,reducedEnergy]
      field_simp
      nlinarith only [show 0 ≤ z^24*‖v‖^2 by positivity]
    rw [y2]; dsimp only [N]
    nlinarith only [jl,raw,show 0 ≤ Real.pi*z^24*E by positivity,show 0 ≤ z^24*E by positivity]
  have zcut : L ≤ A^2*z^8 := by rwa [z8]
  have small := powers hz ha y0 hL.le zcut
    (show 0 ≤ ML from integral_nonneg fun r => by positivity)
    (show 0 ≤ JL from integral_nonneg fun r => by positivity)
    (show X ≤ z^3*Y from le_rfl) hp mp (ml.trans mp) jp
  refine ⟨X,x0,bX,iH,iM,?_⟩
  unfold workBound
  rw [←neg8,←z12,mul_assoc (1/z^12) _ (5*rowMass+4)]
  apply (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 8*C^2)).trans_eq
  dsimp only [rateConstant]
  rw [z12,←z2,←z6,y2]
  ring

/-- For the quadratic clock, a radiation window of radius O(s^(2/3)) and finite
physical variance give the integrable s^(-7/6) bound for the actual time
derivative of the full nonlocal linearized energy with the error frozen. -/
theorem trapped_nonlocal_drift {V D : ℝ → ℝ → ℂ} {J : Set ℝ} {s L C A : ℝ}
    (a d : ℝ) (v : RayL2) (hs : 4 ≤ s) (hJ : J ∈ 𝓝 s) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hL : 0 < L) (cutoff : L ≤ A^2*s^((2/3):ℝ)) (mV : ∀ t ∈ J, Measurable (V t))
    (mD : Measurable (D s)) (diff : ∀ t ∈ J, ∀ r>0, HasDerivAt (fun τ => V τ r) (D t r) t)
    (base : ∀ t ∈ J, ∀ r>0, ‖V t r‖^3 ≤ C*(w r^3+(if r<L then 1/s else 0)))
    (speed : ∀ t ∈ J, ∀ r>0, s*(3*‖V t r‖^2*‖D t r‖) ≤
      C*(s^(-(2/3):ℝ)*w r^2+(1/s)*r^2*w r^3+(if r<L then (1/s)*(1+(1/s)*r^2) else 0)))
    (hI : Integrable (trapDensity (fullField a d v)) μ) :
    let g := fullField a d v
    |s*deriv (fun t => nonlocalBlock (V t) g) s| ≤
      rateConstant C A*s^(-(1/6):ℝ)*((2304*Real.pi+2324)*reducedEnergy (Real.sqrt s) v g) := by
  intro g
  have sp : 0 < s := by linarith
  obtain ⟨X,hx,bX,iH,iM,wb⟩ := trapped_work (C:=C) a d v hs ha hL cutoff hI
  exact (full_nonlocal_drift hJ sp hL (Real.rpow_pos_of_pos sp _) (by positivity)
    (by positivity) hc hx (measurable_fullField a d v) mV mD diff base speed bX iH iM hI).trans wb

/-- Comparison with the actual stationary bubble in the nonlocal physical Hessian. -/
theorem trapped_nonlocal_difference (V : ℝ → ℂ) {s L C A : ℝ}
    (a d : ℝ) (v : RayL2) (hs : 4 ≤ s) (hc : 1 ≤ C) (ha : 0 ≤ A) (hL : 0 < L)
    (cutoff : L ≤ A^2*s^((2/3):ℝ)) (mV : Measurable V)
    (base : ∀ r>0, ‖V r‖^3 ≤ C*(w r^3+(if r<L then 1/s else 0)))
    (delta : ∀ r>0, ‖(‖V r‖^2 : ℝ) • V r-(w r^3 : ℝ)‖ ≤ C*(s^(-(2/3):ℝ)*w r^2+
      (1/s)*r^2*w r^3+(if r<L then (1/s)*(1+(1/s)*r^2) else 0)))
    (hI : Integrable (trapDensity (fullField a d v)) μ) :
    let g := fullField a d v
    |nonlocalBlock V g-nonlocalBlock (fun r => (w r : ℂ)) g| ≤
      rateConstant C A*s^(-(1/6):ℝ)*((2304*Real.pi+2324)*reducedEnergy (Real.sqrt s) v g) := by
  intro g
  have sp : 0 < s := by linarith
  have cp : 0 ≤ C := by linarith
  obtain ⟨X,hx,bX,iH,iM,wb⟩ := trapped_work (C:=C) a d v hs ha hL cutoff hI
  have wp (r : ℝ) : 0 ≤ w r := by unfold w; positivity
  let W : ℝ → ℂ := fun r => (w r : ℂ)
  have nw (r : ℝ) : ‖W r‖=w r := by simp [W,Real.norm_of_nonneg (wp r),Complex.norm_real]
  have mw : Measurable W := by unfold W w; fun_prop
  have bw (r : ℝ) (_hr : 0 < r) : ‖W r‖^3 ≤ C*(w r^3+(if r<L then 1/s else 0)) := by
    rw [nw]
    have u := mul_le_mul_of_nonneg_right hc (pow_nonneg (wp r) 3)
    have hh : 0 ≤ (if r<L then 1/s else 0) := by split_ifs <;> positivity
    nlinarith only [u,mul_nonneg cp hh]
  have de (r : ℝ) (hr : 0 < r) : ‖(‖V r‖^2 : ℝ) • V r-(‖W r‖^2 : ℝ) • W r‖ ≤ C*(s^(-(2/3):ℝ)*w r^2+
      (1/s)*r^2*w r^3+(if r<L then (1/s)*(1+(1/s)*r^2) else 0)) := by
    have eq : (‖W r‖^2 : ℝ) • W r=(w r^3 : ℝ) := by
      rw [nw]; dsimp only [W]
      change (((w r)^2 : ℝ) : ℂ)*(w r : ℂ)=((w r^3 : ℝ) : ℂ)
      push_cast; ring
    rw [eq]
    exact delta r hr
  exact (full_nonlocal_difference V W g hL (Real.rpow_pos_of_pos sp _) (by positivity)
    (by positivity) cp hx (measurable_fullField a d v) mV mw base bw de bX iH iM hI).trans wb

#print axioms trapped_nonlocal_difference
#print axioms trapped_nonlocal_drift

end HBL.TypeIIDynamicSelection.QuadraticNonlocalTrapRate
