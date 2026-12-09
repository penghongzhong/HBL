import HBL.TypeIIDynamicSelection.GalerkinTerminalCalibration
import HBL.TypeIIDynamicSelection.QuadraticGalerkinVanishingMass
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Bounded-energy, inward-current terminal packets at every shrinking width. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.BoundedTerminalPacket
open TerminalMassRigidity QuadraticGalerkinTests QuadraticGalerkinEnergyDensity
open QuadraticCriticalDilation QuadraticGalerkinVanishingMass DynamicMassRadius

private def χ : ContDiffBump (1:ℝ) := ⟨1/16,1/8,by norm_num,by norm_num⟩
private def v (x : ℝ) : ℝ := (x-1)*χ x
private theorem testχ : Test χ := by
  refine ⟨χ.contDiff,χ.hasCompactSupport,?_⟩
  intro x hx
  rw [χ.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
  change -(1/8:ℝ) ≤ x-1 ∧ x-1 ≤ 1/8 at hx
  exact show 0<x by linarith [hx.1]
private theorem testv : Test v :=
  ⟨(contDiff_id.sub contDiff_const).mul χ.contDiff,χ.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans testχ.2.2⟩

private def density (b x : ℝ) := (χ x)^2+(b*v x)^2
private def unitMass (b : ℝ) := ∫ x in (0:ℝ)..1, density b x

private theorem unitMass_bounds {b : ℝ} (hb : |b|≤1) :
    1/16≤unitMass b ∧ unitMass b≤1/4 := by
  have hcont : Continuous (density b) := (testχ.1.continuous.pow 2).add
    ((continuous_const.mul testv.1.continuous).pow 2)
  have hi (x y : ℝ) : IntervalIntegrable (density b) volume x y := hcont.intervalIntegrable _ _
  have one {x : ℝ} (hx : x∈Icc (15/16:ℝ) 1) : χ x=1 := by
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(1/16:ℝ)≤x-1 ∧ x-1≤1/16
    constructor <;> linarith [hx.1,hx.2]
  have low := intervalIntegral.integral_mono_on (show (15/16:ℝ)≤1 by norm_num)
    (intervalIntegrable_const (c:=(1:ℝ))) (hi _ _) (fun x hx => show 1≤density b x by
      rw [density,one hx]; nlinarith only [sq_nonneg (b*v x)])
  have part := intervalIntegral.integral_mono_interval (c:=(0:ℝ)) (d:=1)
    (a:=15/16) (b:=1) (by norm_num) (by norm_num) le_rfl
    (Eventually.of_forall (fun x : ℝ => (show 0≤density b x from add_nonneg (sq_nonneg _) (sq_nonneg _)))) (hi _ _)
  have zero : (∫ x in (0:ℝ)..7/8, density b x)=0 := by
    calc
      _ = ∫ _ in (0:ℝ)..7/8,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (0:ℝ)≤7/8)] at hx
        have z : χ x=0 := by
          apply χ.zero_of_le_dist
          rw [Real.dist_eq,abs_of_nonpos (by linarith [hx.2] : x-1≤0)]
          change (1/8:ℝ)≤ -(x-1)
          linarith [hx.2]
        simp [density,v,z]
      _ = 0 := by simp
  have upper := intervalIntegral.integral_mono_on (show (7/8:ℝ)≤1 by norm_num)
    (hi _ _) (intervalIntegrable_const (c:=(2:ℝ))) (fun x hx => show density b x≤2 by
      have c : |χ x|≤1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
      have vb : |b*v x|≤1 := by
        rw [v,abs_mul,abs_mul]
        calc
          _ ≤ 1*(1*1) := mul_le_mul hb (mul_le_mul (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩) c (abs_nonneg _) zero_le_one)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
          _ = 1 := by norm_num
      rw [density,←sq_abs (χ x),←sq_abs (b*v x)]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) c 2,pow_le_pow_left₀ (abs_nonneg _) vb 2])
  have total := intervalIntegral.integral_add_adjacent_intervals (hi 0 (7/8)) (hi (7/8) 1)
  rw [zero,zero_add] at total
  rw [total] at upper
  norm_num [intervalIntegral.integral_const] at low upper
  exact ⟨low.trans part,upper⟩

private def multTest (c : ℝ) (f : ℝ → ℝ) (x : ℝ) := c*f x
private theorem mult_test (c : ℝ) {f : ℝ → ℝ} (hf : Test f) : Test (multTest c f) :=
  ⟨contDiff_const.mul hf.1,hf.2.1.mul_left,tsupport_mul_subset_right.trans hf.2.2⟩
private theorem mult_energy (c : ℝ) {f : ℝ → ℝ} (hf : Test f) :
    smoothRay (multTest c f) (mult_test c hf)=(c:ℂ) • smoothRay f hf := by
  apply Lp.ext
  filter_upwards [smoothRay_ae (multTest c f) (mult_test c hf),
    smoothRay_ae f hf,Lp.coeFn_smul (c:ℂ) (smoothRay f hf)] with r hm hr hs
  rw [hm,hs,Pi.smul_apply,hr]
  have h : deriv (multTest c f) r=c*deriv f r := ((hf.1.differentiable (by simp) r).hasDerivAt.const_mul _).deriv
  rw [h,Complex.ofReal_mul,smul_eq_mul]

private def packetRe (ℓ s : ℝ) := scaled ℓ⁻¹ (multTest s χ)
private def packetIm (ℓ s b : ℝ) := scaled ℓ⁻¹ (multTest (s*b) v)

private theorem ch_one : χ 1=1 := χ.one_of_mem_closedBall
  (by rw [Metric.mem_closedBall,dist_self]; exact χ.rIn_pos.le)

private theorem scaled_eq {ℓ : ℝ} (_h : 0<ℓ) (f : ℝ→ℝ) (r : ℝ) :
    scaled ℓ⁻¹ f r=√ℓ*f (r/ℓ) := by
  simp only [scaled,Real.sqrt_inv,inv_inv,div_eq_inv_mul]

private theorem packet_norm (ℓ s b : ℝ) (h : 0<ℓ) (r : ℝ) :
    ‖modelPair (packetRe ℓ s) (packetIm ℓ s b) r‖^2=ℓ*s^2*density b (r/ℓ) := by
  simp only [modelPair,packetRe,packetIm,scaled_eq h,multTest,density,
    Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  nlinarith only [Real.sq_sqrt h.le,
    congrArg (fun t : ℝ => t*(s*χ (r/ℓ))^2) (Real.sq_sqrt h.le),
    congrArg (fun t : ℝ => t*(s*b*v (r/ℓ))^2) (Real.sq_sqrt h.le)]

private theorem packet_mass {ℓ : ℝ} (hl : 0<ℓ) (s b : ℝ) :
    massInside (fun _ => modelPair (packetRe ℓ s) (packetIm ℓ s b)) 0 ℓ=ℓ^2*s^2*unitMass b := by
  unfold massInside
  simp only [packet_norm _ _ _ hl,div_eq_inv_mul,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left _ (inv_ne_zero hl.ne')]
  simp only [mul_zero,inv_mul_cancel₀ hl.ne',inv_inv,smul_eq_mul,unitMass]
  ring

private theorem packet_jet {ℓ : ℝ} (hl : 0<ℓ) (s b : ℝ) :
    current (fun _ => modelPair (packetRe ℓ s) (packetIm ℓ s b)) 0 ℓ=s^2*b := by
  let f := packetRe ℓ s
  let g := packetIm ℓ s b
  have hf := (scaled_test (inv_pos.mpr hl) (mult_test s testχ)).1
  have hg := (scaled_test (inv_pos.mpr hl) (mult_test (s*b) testv)).1
  have gf : g ℓ=0 := by simp [g,packetIm,scaled_eq hl,multTest,v,hl.ne']
  have ff : f ℓ=√ℓ*s := by simp [f,packetRe,scaled_eq hl,multTest,hl.ne',ch_one]
  have vt : HasDerivAt v 1 1 := by
    have d := ((hasDerivAt_id (1:ℝ)).sub_const 1).mul (testχ.1.differentiable (by simp) 1).hasDerivAt
    rw [show v = (fun x:ℝ => x-1)*(χ : ℝ→ℝ) from funext fun _ => rfl]
    simpa only [id_eq,sub_self,ch_one,mul_zero,zero_mul,one_mul,add_zero] using d
  have dg : deriv g ℓ=√ℓ*(s*b)*(1/ℓ) := by
    have scale : HasDerivAt (fun x : ℝ => x/ℓ) (1/ℓ) ℓ := (hasDerivAt_id ℓ).div_const ℓ
    have dv : HasDerivAt (fun x : ℝ => v (x/ℓ)) (1*(1/ℓ)) ℓ := (show HasDerivAt v 1 (ℓ/ℓ) by simpa only [div_self hl.ne'] using vt).comp (h:=fun x : ℝ => x/ℓ) ℓ scale
    have dex : HasDerivAt (fun x : ℝ => √ℓ*((s*b)*v (x/ℓ))) (√ℓ*((s*b)*(1*(1/ℓ)))) ℓ :=
      (dv.const_mul (s*b)).const_mul (√ℓ)
    rw [show g=(fun x : ℝ => √ℓ*((s*b)*v (x/ℓ))) from funext fun x => scaled_eq hl _ x]
    rw [dex.deriv]
    ring
  have der : deriv (modelPair f g) ℓ=((deriv f ℓ:ℝ):ℂ)+((deriv g ℓ:ℝ):ℂ)*Complex.I :=
    ((hf.differentiable (by simp) ℓ).hasDerivAt.ofReal_comp.add
      ((hg.differentiable (by simp) ℓ).hasDerivAt.ofReal_comp.mul_const Complex.I)).deriv
  change (star (modelPair f g ℓ)*deriv (modelPair f g) ℓ).im=_
  rw [der,dg]
  simp only [modelPair,ff,gf,Complex.ofReal_zero,zero_mul,add_zero,Complex.star_def,
    Complex.conj_ofReal,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
    Complex.I_im,Complex.I_re,mul_one,zero_add]
  field_simp [hl.ne']
  nlinarith only [congrArg (fun t : ℝ => t*s^2*b) (Real.sq_sqrt hl.le)]

/-- For every prescribed width below one, two compact real tests give an
exact mass crossing with a negative transverse derivative and an inward
current of the desired size. The energy bound is independent of the width. -/
theorem exists_uniform_packets :
    ∃ M : ℝ, ∀ {ℓ : ℝ}, 0<ℓ → ℓ<1 → ∃ (f g : ℝ → ℝ) (hf : Test f) (hg : Test g),
      (∀ r : ℝ, 2≤r → f r=0 ∧ g r=0) ∧
      ‖smoothRay f hf‖+‖smoothRay g hg‖<M ∧
      massInside (fun _ => modelPair f g) 0 ℓ=1*ℓ^2 ∧
      transverse 1 (fun _ => modelPair f g) 0 ℓ<0 ∧
      (1/2:ℝ)*√ℓ<current (fun _ => modelPair f g) 0 ℓ/transverse 1 (fun _ => modelPair f g) 0 ℓ ∧
      current (fun _ => modelPair f g) 0 ℓ/transverse 1 (fun _ => modelPair f g) 0 ℓ<3*√ℓ := by
  refine ⟨4*(‖smoothRay χ testχ‖+‖smoothRay v testv‖)+1,?_⟩
  intro ℓ hℓ hℓ₁
  let b := -(ℓ*√ℓ)
  have sqp := Real.sqrt_pos.mpr hℓ
  have sq := Real.sq_sqrt hℓ.le
  have ht : √ℓ≤1 := by nlinarith [hℓ₁.le]
  have hb : |b|≤1 := by
    rw [show |b|=ℓ*√ℓ from (abs_neg _).trans (abs_of_pos (mul_pos hℓ sqp))]
    exact (mul_le_of_le_one_right hℓ.le ht).trans hℓ₁.le
  let w := unitMass b
  obtain ⟨hlo,hhi⟩ := unitMass_bounds hb
  change 1/16≤w at hlo
  change w≤1/4 at hhi
  have wp : 0<w := by linarith
  let s := (√w)⁻¹
  have sp : 0<s := inv_pos.mpr (Real.sqrt_pos.mpr wp)
  have s2 : s^2=w⁻¹ := by rw [show s^2=(√w)⁻¹^2 from rfl,inv_pow,Real.sq_sqrt wp.le]
  have sb : s≤4 := by
    have sw : 1/4≤√w := by nlinarith [Real.sq_sqrt wp.le,Real.sqrt_nonneg w]
    change (√w)⁻¹≤4
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr wp) (by norm_num : (0:ℝ)<4)]
    norm_num at sw ⊢
    exact sw
  have sbb : |s*b|≤4 := by
    rw [abs_mul,abs_of_pos sp]
    exact (mul_le_of_le_one_right sp.le hb).trans sb
  let f := packetRe ℓ s
  let g := packetIm ℓ s b
  have hf : Test f := scaled_test (inv_pos.mpr hℓ) (mult_test _ testχ)
  have hg : Test g := scaled_test (inv_pos.mpr hℓ) (mult_test _ testv)
  have bd : ‖smoothRay f hf‖+‖smoothRay g hg‖≤4*(‖smoothRay χ testχ‖+‖smoothRay v testv‖) := by
    rw [show smoothRay f hf=_ from scaled_energy (inv_pos.mpr hℓ) (mult_test s testχ),
      show smoothRay g hg=_ from scaled_energy (inv_pos.mpr hℓ) (mult_test (s*b) testv),
      dilate_isometry,dilate_isometry,mult_energy s testχ,mult_energy (s*b) testv,norm_smul,norm_smul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos sp,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right sb (norm_nonneg _))
      (mul_le_mul_of_nonneg_right sbb (norm_nonneg _))
  have den : transverse 1 (fun _ => modelPair f g) 0 ℓ=ℓ*(2-s^2) := by
    unfold transverse
    rw [show ‖modelPair f g ℓ‖^2=_ from packet_norm ℓ s b hℓ ℓ]
    simp only [div_self hℓ.ne',density,ch_one,v,sub_self,mul_zero,zero_pow (by decide : 2≠0),
      one_pow,add_zero,mul_one]
    ring
  have num : current (fun _ => modelPair f g) 0 ℓ=s^2*b := packet_jet hℓ s b
  have hden : 0<1-2*w := by linarith
  have invbd : 2 < s^2 := by rw [s2,lt_inv_comm₀ (by norm_num : (0:ℝ)<2) wp]; norm_num; linarith
  have ratio : current (fun _ => modelPair f g) 0 ℓ/transverse 1 (fun _ => modelPair f g) 0 ℓ=√ℓ/(1-2*w) := by
    rw [num,den,div_eq_div_iff (mul_ne_zero hℓ.ne' (sub_neg.mpr invbd).ne) hden.ne',s2]
    dsimp only [b]
    field_simp [wp.ne']
    <;> ring
  refine ⟨f,g,hf,hg,?_,by linarith,?_,den.trans_lt (mul_neg_of_pos_of_neg hℓ (sub_neg.mpr invbd)),?_,?_⟩
  · intro r hr
    have y : 2≤r/ℓ := (le_div_iff₀ hℓ).mpr (by linarith)
    have no : χ (r/ℓ)=0 := by
      apply χ.zero_of_le_dist
      rw [Real.dist_eq,abs_of_nonneg (by linarith : 0≤r/ℓ-1)]
      change (1/8:ℝ)≤r/ℓ-1
      linarith
    simp [f,g,packetRe,packetIm,scaled_eq hℓ,multTest,v,no]
  · rw [show massInside (fun _ => modelPair f g) 0 ℓ=_ from packet_mass hℓ s b,s2]
    change (ℓ^2*w⁻¹)*w=1*ℓ^2
    rw [mul_assoc,inv_mul_cancel₀ wp.ne',mul_one,one_mul]
  · rw [ratio,lt_div_iff₀ hden]
    nlinarith only [sqp,mul_pos sqp wp]
  · rw [ratio,div_lt_iff₀ hden]
    nlinarith only [sqp,mul_le_mul_of_nonneg_left hhi sqp.le]
#print axioms exists_uniform_packets

end HBL.TypeIIDynamicSelection.BoundedTerminalPacket
