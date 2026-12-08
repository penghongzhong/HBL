import HBL.TypeIIDynamicSelection.QuadraticCorePotential
import HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity

/-! Taylor expansion at the real bubble core. All potential coefficients
and their cubic remainder use the original radial Hartree integral. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity
open HBL.TypeIIDynamicSelection.QuadraticCorePotential

structure Bound (r : ℝ) (f : ℝ → ℝ) (C : ℝ) : Prop where
  smooth : DifferentiableAt ℝ f r
  bound : firstOrder f r ≤ C

theorem Bound.nn {r A : ℝ} {f : ℝ → ℝ} (h : Bound r f A) : 0 ≤ A :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h.bound

theorem Bound.add {f g : ℝ → ℝ} {r A B : ℝ} (hf : Bound r f A) (hg : Bound r g B) :
    Bound r (f+g) (A+B) := by
  refine ⟨hf.smooth.add hg.smooth,?_⟩
  calc
    firstOrder (f+g) r ≤ firstOrder f r + firstOrder g r := by
      simp only [firstOrder,Pi.add_apply,deriv_add hf.smooth hg.smooth,mul_add]
      linarith [abs_add_le (f r) (g r),abs_add_le (r*deriv f r) (r*deriv g r)]
    _ ≤ A+B := add_le_add hf.bound hg.bound

theorem Bound.mul {f g : ℝ → ℝ} {r A B : ℝ} (hf : Bound r f A) (hg : Bound r g B) :
    Bound r (f*g) (A*B) := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  calc
    firstOrder (f*g) r ≤ firstOrder f r * firstOrder g r := by
      simp only [firstOrder,Pi.mul_apply,deriv_mul hf.smooth hg.smooth,abs_mul]
      have h := abs_add_le (deriv f r*g r) (f r*deriv g r)
      rw [abs_mul,abs_mul] at h
      nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg r),mul_nonneg (mul_nonneg (abs_nonneg r) (abs_nonneg (deriv f r)))
        (mul_nonneg (abs_nonneg r) (abs_nonneg (deriv g r)))]
    _ ≤ A*B := mul_le_mul hf.bound hg.bound (add_nonneg (abs_nonneg _) (abs_nonneg _)) hf.nn

theorem Bound.change {r a b : ℝ} {f : ℝ → ℝ} (hf : Bound r f a) (h : a ≤ b) : Bound r f b :=
  ⟨hf.smooth,hf.bound.trans h⟩
abbrev k (c : ℝ) := fun _ : ℝ => c
theorem Bconst (r c : ℝ) : Bound r (k c) |c| := by
  refine ⟨differentiableAt_const _,?_⟩
  simp [firstOrder,k]
theorem Bnat (r : ℝ) (n : ℕ) : Bound r (k n) (n:ℝ) := by simpa using Bconst r n
theorem Bound.pow {r a : ℝ} {f : ℝ → ℝ} (hf : Bound r f a) (n : ℕ) : Bound r (f^n) (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    change Bound r (k 1) 1
    simpa only [Nat.cast_one] using Bnat r 1
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hf

def amplitude (W X T : ℝ → ℝ) (m : ℝ) := W + k m*X + k (m^2)*T
def linearDensity (W X : ℝ → ℝ) := k 4*W^3*X
def quadraticDensity (W X T : ℝ → ℝ) := k 4*W^3*T + k 6*W^2*X^2
def remainder (W X T : ℝ → ℝ) (m : ℝ) :=
  amplitude W X T m ^ 4 - W^4 - k m*linearDensity W X - k (m^2)*quadraticDensity W X T

private def cubicCoeff (W X T : ℝ → ℝ) (m : ℝ) :=
  let D := X + k m*T
  k 6 * W^2 * T * (k 2*X+k m*T) + k 4*W*D^3 + k m*D^4

private theorem exact_expansion (W X T : ℝ → ℝ) (m : ℝ) :
    remainder W X T m = k (m^3)*cubicCoeff W X T m := by
  funext r
  simp only [remainder,amplitude,linearDensity,quadraticDensity,cubicCoeff,k,
    Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  ring

private theorem taylor_bound (W X T : ℝ → ℝ) {r m C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hm : |m| ≤ decay r) (hW : Bound r W (C*decay r)) (hX : Bound r X C) (hT : Bound r T C) :
    Bound r (remainder W X T m) (|m|^3*(66*C^4)*decay r) := by
  let u := decay r
  have hu : 0 ≤ u := by dsimp [u,decay]; positivity
  have h1 : u ≤ 1 := by dsimp [u,decay]; apply (div_le_one (by positivity)).2; linarith
  have M := (Bconst r m).change (hm.trans h1)
  have D := (hX.add (M.mul hT)).change (show C+1*C ≤ 2*C by linarith)
  have H := (((((Bnat r 6).mul (hW.pow 2)).mul hT).mul (((Bnat r 2).mul hX).add (M.mul hT))).add
    (((Bnat r 4).mul hW).mul (D.pow 3))).add (((Bconst r m).change hm).mul (D.pow 4))
  have Hu : (decay r)^2 ≤ decay r := by dsimp only [u] at hu h1; nlinarith [mul_nonneg hu (sub_nonneg.mpr h1)]
  have hcoef : Bound r (cubicCoeff W X T m) (66*C^4*decay r) := by
    apply H.change
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left Hu (pow_nonneg hC 4)]
  rw [exact_expansion]
  apply ((Bconst r (m^3)).mul hcoef).change
  rw [abs_pow]
  ring_nf
  rfl

private theorem remainder_off (W X T : ℝ → ℝ) {R y m : ℝ} (hy : R < y)
    (h : ∀ r, R < r → X r = 0 ∧ T r = 0) :
    remainder W X T m =ᶠ[𝓝 y] (fun _ => 0) := by
  filter_upwards [Ioi_mem_nhds hy] with r hr
  obtain ⟨hx,ht⟩ := h r hr
  simp [remainder,amplitude,linearDensity,quadraticDensity,k,hx,ht]

/-- For the cutoff corrections X,T the first unremoved term in the actual
potential costs only |m|³ log(1+R). The same estimate holds for the Euler
derivative, uniformly in the observation radius. -/
theorem cubic_potential_remainder (W X T : ℝ → ℝ) {m C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hm : |m| *(1+R) ≤ 1) (mW : Measurable W) (mX : Measurable X) (mT : Measurable T)
    (reg : ∀ y, 0 < y → DifferentiableAt ℝ W y ∧ DifferentiableAt ℝ X y ∧ DifferentiableAt ℝ T y)
    (hb : ∀ y, 0 < y → y ≤ R → firstOrder W y ≤ C*decay y ∧ firstOrder X y ≤ C ∧ firstOrder T y ≤ C)
    (hoff : ∀ y, R < y → X y = 0 ∧ T y = 0) {r : ℝ} (hr : 0 < r) :
    let p := radialHartreePotential (remainder W X T m)
    let M := |m|^3*(66*C^4)*logConstant R
    DifferentiableAt ℝ p r ∧ |p r| ≤ M ∧ |r*deriv p r| ≤ M := by
  have mt : Measurable (remainder W X T m) := by
    change Measurable (fun y => (W y+m*X y+m^2*T y)^4-W y^4-m*(4*W y^3*X y)-
      m^2*(4*W y^3*T y+6*W y^2*X y^2))
    fun_prop
  have hd (y : ℝ) (hy : 0 < y) : DifferentiableAt ℝ (remainder W X T m) y := by
    obtain ⟨dw,dx,dt⟩ := reg y hy
    unfold remainder amplitude linearDensity quadraticDensity k
    fun_prop
  apply cutoff_log_potential_jet hR.le (by positivity) hr mt hd
  intro y hy
  by_cases hyR : y ≤ R
  · rw [window,indicator_of_mem (show y ∈ Ioc (0:ℝ) R from ⟨hy,hyR⟩)]
    have hm' : |m| ≤ decay y := by
      apply (le_div_iff₀ (by positivity : 0 < 1+y)).2
      nlinarith only [hm,mul_le_mul_of_nonneg_left hyR (abs_nonneg m)]
    obtain ⟨dw,dx,dt⟩ := reg y hy
    obtain ⟨bw,bx,bt⟩ := hb y hy hyR
    exact (taylor_bound W X T hy hC hm' ⟨dw,bw⟩ ⟨dx,bx⟩ ⟨dt,bt⟩).bound
  · have H := remainder_off W X T (m:=m) (lt_of_not_ge hyR) hoff
    rw [H.eq_of_nhds,H.deriv_eq]
    simp [window,hyR]

def rowIntegrable (r : ℝ) (f : ℝ → ℝ) :=
  IntegrableOn (fun y => y*hartreeRadialLog r y*f y) (Ioi 0)

private theorem pot_add {r : ℝ} {f g : ℝ → ℝ} (hf : rowIntegrable r f) (hg : rowIntegrable r g) :
    rowIntegrable r (f+g) ∧ radialHartreePotential (f+g) r =
      radialHartreePotential f r + radialHartreePotential g r := by
  have h : (fun y => y*hartreeRadialLog r y*(f+g) y) =
      (fun y => y*hartreeRadialLog r y*f y + y*hartreeRadialLog r y*g y) := by
    funext y; simp only [Pi.add_apply,mul_add]
  refine ⟨?_,?_⟩
  · unfold rowIntegrable; rw [h]; exact hf.add hg
  unfold radialHartreePotential
  rw [h,integral_add hf hg,mul_add]

private theorem pot_scale {r : ℝ} {f : ℝ → ℝ} (hf : rowIntegrable r f) (a : ℝ) :
    rowIntegrable r (k a*f) ∧ radialHartreePotential (k a*f) r = a*radialHartreePotential f r := by
  have h : (fun y => y*hartreeRadialLog r y*(k a*f) y) =
      (fun y => a*(y*hartreeRadialLog r y*f y)) := by
    funext y; simp only [k,Pi.mul_apply]; ring
  refine ⟨?_,?_⟩
  · unfold rowIntegrable; rw [h]; exact hf.const_mul a
  unfold radialHartreePotential
  rw [h,integral_const_mul]
  ring

private theorem coeff_integrable (W X T : ℝ → ℝ) {R C r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hC : 0 ≤ C) (mW : Measurable W) (mX : Measurable X) (mT : Measurable T)
    (hb : ∀ y, 0 < y → y ≤ R → firstOrder W y ≤ C*decay y ∧ firstOrder X y ≤ C ∧ firstOrder T y ≤ C)
    (hoff : ∀ y, R < y → X y = 0 ∧ T y = 0) :
    rowIntegrable r (linearDensity W X) ∧ rowIntegrable r (quadraticDensity W X T) := by
  have m1 : Measurable (linearDensity W X) := by
    change Measurable (fun y => 4*W y^3*X y); fun_prop
  have m2 : Measurable (quadraticDensity W X T) := by
    change Measurable (fun y => 4*W y^3*T y+6*W y^2*X y^2); fun_prop
  have h (y : ℝ) (hy : 0 < y) :
      |linearDensity W X y| ≤ (10*C^4)*window R y ∧
      |quadraticDensity W X T y| ≤ (10*C^4)*window R y := by
    by_cases hR' : y ≤ R
    · rw [window,indicator_of_mem (show y ∈ Ioc (0:ℝ) R from ⟨hy,hR'⟩)]
      obtain ⟨hw,hx,ht⟩ := hb y hy hR'
      have hd : 0 ≤ decay y := by unfold decay; positivity
      have hd1 : decay y ≤ 1 := by unfold decay; apply (div_le_one (by positivity)).2; linarith
      have hw1 : |W y| ≤ C*decay y := (le_add_of_nonneg_right (abs_nonneg _)).trans hw
      have hw2 : |W y| ≤ C := hw1.trans ((mul_le_mul_of_nonneg_left hd1 hC).trans_eq (mul_one _))
      have hx1 : |X y| ≤ C := (le_add_of_nonneg_right (abs_nonneg _)).trans hx
      have ht1 : |T y| ≤ C := (le_add_of_nonneg_right (abs_nonneg _)).trans ht
      have hw3 : |W y|^3 ≤ C^3*decay y := by
        have hh := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw2 2) hw1 (abs_nonneg _) (pow_nonneg hC 2)
        nlinarith only [hh]
      have hw4 : |W y|^2 ≤ C^2*decay y := by
        have hh := mul_le_mul hw2 hw1 (abs_nonneg _) hC
        nlinarith only [hh]
      have hx3 := mul_le_mul hw3 hx1 (abs_nonneg _) (mul_nonneg (pow_nonneg hC 3) hd)
      have ht3 := mul_le_mul hw3 ht1 (abs_nonneg _) (mul_nonneg (pow_nonneg hC 3) hd)
      have hx2 := mul_le_mul hw4 (pow_le_pow_left₀ (abs_nonneg _) hx1 2) (sq_nonneg _) (mul_nonneg (sq_nonneg _) hd)
      change |4*W y^3*X y| ≤ _ ∧ |4*W y^3*T y + 6*W y^2*X y^2| ≤ _
      have hh := abs_add_le (4*W y^3*T y) (6*W y^2*X y^2)
      simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)] at hh ⊢
      exact ⟨by nlinarith only [hx3,mul_nonneg (pow_nonneg hC 4) hd],by nlinarith only [hh,ht3,hx2]⟩
    · obtain ⟨hx,ht⟩ := hoff y (lt_of_not_ge hR')
      simp [linearDensity,quadraticDensity,k,hx,ht,window,hR']
  exact ⟨(log_row hR.le hr (by positivity) m1 (fun y hy => (h y hy).1)).1,
    (log_row hR.le hr (by positivity) m2 (fun y hy => (h y hy).2)).1⟩

/-- Expansion of the true singular integral with a uniform differentiated error. -/
theorem true_potential_expansion (W X T : ℝ → ℝ) {m C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hm : |m| *(1+R) ≤ 1) (mW : Measurable W) (mX : Measurable X) (mT : Measurable T)
    (reg : ∀ y, 0 < y → DifferentiableAt ℝ W y ∧ DifferentiableAt ℝ X y ∧ DifferentiableAt ℝ T y)
    (hb : ∀ y, 0 < y → y ≤ R → firstOrder W y ≤ C*decay y ∧ firstOrder X y ≤ C ∧ firstOrder T y ≤ C)
    (hoff : ∀ y, R < y → X y = 0 ∧ T y = 0)
    (hrow : ∀ y, 0 < y → rowIntegrable y (W^4)) {r : ℝ} (hr : 0 < r) :
    let err := fun y => radialHartreePotential (amplitude W X T m^4) y -
      radialHartreePotential (W^4) y - m*radialHartreePotential (linearDensity W X) y -
      m^2*radialHartreePotential (quadraticDensity W X T) y
    let M := |m|^3*(66*C^4)*logConstant R
    DifferentiableAt ℝ err r ∧ |err r| ≤ M ∧ |r*deriv err r| ≤ M := by
  dsimp only
  have he : (fun y => radialHartreePotential (amplitude W X T m^4) y -
      radialHartreePotential (W^4) y - m*radialHartreePotential (linearDensity W X) y -
      m^2*radialHartreePotential (quadraticDensity W X T) y) =ᶠ[𝓝 r]
      radialHartreePotential (remainder W X T m) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy
    obtain ⟨i1,i2⟩ := coeff_integrable W X T hR hy hC mW mX mT hb hoff
    obtain ⟨im1,em1⟩ := pot_scale i1 m
    obtain ⟨im2,em2⟩ := pot_scale i2 (m^2)
    obtain ⟨ia,ea⟩ := pot_add (hrow y hy) im1
    obtain ⟨ib,eb⟩ := pot_add ia im2
    have mt : Measurable (remainder W X T m) := by
      change Measurable (fun y => (W y+m*X y+m^2*T y)^4-W y^4-m*(4*W y^3*X y)-
        m^2*(4*W y^3*T y+6*W y^2*X y^2))
      fun_prop
    have ir : rowIntegrable y (remainder W X T m) := by
      apply (log_row hR.le hy (show 0 ≤ |m|^3*(66*C^4) by positivity) mt _).1
      intro z hz
      by_cases hzR : z ≤ R
      · rw [window,indicator_of_mem (show z ∈ Ioc (0:ℝ) R from ⟨hz,hzR⟩)]
        obtain ⟨dw,dx,dt⟩ := reg z hz
        obtain ⟨bw,bx,bt⟩ := hb z hz hzR
        have hm' : |m| ≤ decay z := by
          apply (le_div_iff₀ (by positivity : 0 < 1+z)).2
          nlinarith only [hm,mul_le_mul_of_nonneg_left hzR (abs_nonneg m)]
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans
          (taylor_bound W X T hz hC hm' ⟨dw,bw⟩ ⟨dx,bx⟩ ⟨dt,bt⟩).bound
      · rw [(remainder_off W X T (m:=m) (lt_of_not_ge hzR) hoff).eq_of_nhds]
        simp [window,hzR]
    have ec := (pot_add ib ir).2
    have e : W^4 + k m*linearDensity W X + k (m^2)*quadraticDensity W X T + remainder W X T m =
        amplitude W X T m ^ 4 := by unfold remainder; abel
    rw [e,eb,ea,em1,em2] at ec
    linarith only [ec]
  obtain ⟨hd,hp,hj⟩ := cubic_potential_remainder W X T hC hR hm mW mX mT reg hb hoff hr
  exact ⟨hd.congr_of_eventuallyEq he,he.eq_of_nhds ▸ hp,he.deriv_eq ▸ hj⟩

#print axioms cubic_potential_remainder
#print axioms true_potential_expansion
end HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
