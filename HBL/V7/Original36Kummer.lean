module
public import HBL.V7.Original35Corrected
import all HBL.V7.Original35Corrected
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Item 36. Radial energies are exactly those of item 35. All endpoint
hypotheses are pointwise symbol estimates on the open half-line. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item36
open HBL.V7.Item35

def euler (f : ℝ → ℂ) (r : ℝ) : ℂ := (r : ℂ) * deriv f r

structure Regular (f : ℝ → ℂ) : Prop where
  d : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ f r
  dd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (deriv f) r

structure Symbol (f : ℝ → ℂ) (p C : ℝ) extends Regular f where
  cont : ContinuousOn (deriv (deriv f)) (Ioi 0)
  bound : ∀ r : ℝ, 0 < r → ‖f r‖ ≤ C*(r+1)^(-p) ∧
    ‖deriv f r‖ * (r+1) ≤ C*(r+1)^(-p) ∧
    ‖deriv (deriv f) r‖ * r ≤ C*(r+1)^(-p)

def Endpoint (f : ℝ → ℂ) : Prop :=
  ∃ p C : ℝ, 1/2 < p ∧ 0 < C ∧ Symbol f p C ∧ Symbol (euler f) p C

def radial (f : ℝ → ℂ) : Prop :=
  ∀ m : ℕ, m = 1 ∨ m = 2 → IntegrableOn (density f m) (Ioi 0)

theorem of_symbol {f : ℝ → ℂ} {p C : ℝ} (hp : 1/2 < p)
    (hf : Symbol f p C) : radial f := by
  intro m hm
  have hi := integrableOn_add_rpow_Ioi_of_lt (a := -p + -p) (m := 1) (c := 0)
    (by linarith) (by norm_num)
  have hd : ContinuousOn (deriv f) (Ioi 0) :=
    fun r hr => (hf.dd r hr).continuousAt.continuousWithinAt
  have hc : ContinuousOn (density f m) (Ioi 0) := by
    unfold density
    rcases hm with rfl | rfl
    · simp only [ite_true]
      exact (hd.norm.mul continuousOn_id).pow 2
    · simp only [show (2:ℕ) ≠ 1 by decide, ite_false]
      exact ((hf.cont.norm.mul continuousOn_id).pow 2).add (hd.norm.pow 2)
  refine (hi.const_mul (2*C^2)).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have h : 0 < r := hr
  obtain ⟨_, h1,h2⟩ := hf.bound r h
  have h3 : ‖deriv f r‖ * r ≤ C * (r+1)^(-p) := by nlinarith [norm_nonneg (deriv f r)]
  have h4 : ‖deriv f r‖ ≤ C * (r+1)^(-p) := by nlinarith [norm_nonneg (deriv f r)]
  rw [Real.rpow_add (by positivity : 0 < r+1), Real.norm_of_nonneg (by unfold density; split <;> positivity)]
  unfold density
  split
  · nlinarith only [sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ ‖deriv f r‖*r).trans h3) |>.mpr h3,
      sq_nonneg (C * (r+1)^(-p))]
  · nlinarith only [sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ ‖deriv (deriv f) r‖*r).trans h2) |>.mpr h2,
      sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h4) |>.mpr h4]

def mix (a b : ℂ) (f g : ℝ → ℂ) (r : ℝ) : ℂ := a*f r + b*g r

private theorem mix_deriv {f g : ℝ → ℂ} (a b : ℂ) {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    HasDerivAt (mix a b f g) (mix a b (deriv f) (deriv g) r) r :=
  (hf.hasDerivAt.const_mul a).add (hg.hasDerivAt.const_mul b)

private theorem mix_bound {C x : ℝ} {z w : ℂ} (a b : ℂ)
    (hx : 0 ≤ x) (hz : ‖z‖*x ≤ C) (hw : ‖w‖*x ≤ C) :
    ‖a*z + b*w‖*x ≤ (‖a‖+‖b‖)*C := by
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hx).trans ?_
  rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

theorem mix_symbol {f g : ℝ → ℂ} {p C : ℝ}
    (hf : Symbol f p C) (hg : Symbol g p C) (a b : ℂ) :
    Symbol (mix a b f g) p ((‖a‖+‖b‖)*C) := by
  have h1 (r : ℝ) (hr : 0 < r) := mix_deriv a b (hf.d r hr) (hg.d r hr)
  have h2 (r : ℝ) (hr : 0 < r) : HasDerivAt (deriv (mix a b f g))
      (mix a b (deriv (deriv f)) (deriv (deriv g)) r) r := by
    apply (mix_deriv a b (hf.dd r hr) (hg.dd r hr)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy using (h1 y hy).deriv
  refine ⟨⟨fun x hx => (h1 x hx).differentiableAt, fun x hx => (h2 x hx).differentiableAt⟩, ?_, ?_⟩
  · apply ((continuousOn_const.mul hf.cont).add (continuousOn_const.mul hg.cont) :
      ContinuousOn (mix a b (deriv (deriv f)) (deriv (deriv g))) (Ioi 0)).congr
    exact fun x hx => (h2 x hx).deriv
  intro r hr
  obtain ⟨ha,hb,hc⟩ := hf.bound r hr
  obtain ⟨hd,he,hf'⟩ := hg.bound r hr
  rw [(h2 r hr).deriv,(h1 r hr).deriv,mul_assoc]
  refine ⟨?_,mix_bound a b (by positivity) hb he, mix_bound a b hr.le hc hf'⟩
  simpa [mix] using mix_bound a b (show (0:ℝ) ≤ 1 by norm_num)
    (show ‖f r‖*1 ≤ _ by simpa using ha) (show ‖g r‖*1 ≤ C*(r+1)^(-p) by simpa using hd)

def dilate (f : ℝ → ℂ) (a b : ℝ) (r : ℝ) : ℂ := (a : ℂ) * f (b*r)

theorem dilation_derivs {f : ℝ → ℂ} {a b : ℝ} (hf : Regular f) (hb : 0 < b) :
    Regular (dilate f a b) ∧ ∀ r : ℝ, 0 < r →
      deriv (dilate f a b) r = (a:ℂ)*((b:ℂ)*deriv f (b*r)) ∧
      deriv (deriv (dilate f a b)) r = (a:ℂ)*((b:ℂ)*((b:ℂ)*deriv (deriv f) (b*r))) := by
  have h1 (r : ℝ) (hr : 0 < r) : HasDerivAt (dilate f a b)
      ((a:ℂ)*((b:ℂ)*deriv f (b*r))) r := by
    have h := (hf.d _ (mul_pos hb hr)).hasDerivAt.scomp r ((hasDerivAt_id' r).const_mul b)
    unfold dilate
    simpa only [Function.comp_def, mul_one, Complex.real_smul] using h.const_mul (a:ℂ)
  have h2 (r : ℝ) (hr : 0 < r) : HasDerivAt (deriv (dilate f a b))
      ((a:ℂ)*((b:ℂ)*((b:ℂ)*deriv (deriv f) (b*r)))) r := by
    have h := (hf.dd _ (mul_pos hb hr)).hasDerivAt.scomp r ((hasDerivAt_id' r).const_mul b)
    have hh : HasDerivAt (fun x => (a:ℂ)*((b:ℂ)*deriv f (b*x)))
        ((a:ℂ)*((b:ℂ)*((b:ℂ)*deriv (deriv f) (b*r)))) r := by
      simpa only [Function.comp_def, mul_one, Complex.real_smul] using (h.const_mul (b:ℂ)).const_mul (a:ℂ)
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy using (h1 y hy).deriv
  exact ⟨⟨fun r hr => (h1 r hr).differentiableAt, fun r hr => (h2 r hr).differentiableAt⟩,
    fun r hr => ⟨(h1 r hr).deriv, (h2 r hr).deriv⟩⟩

def tau (ν s : ℝ) := (2*ν*s)^(-(1/(2*ν)))
def profile (f : ℝ → ℂ) (q ν s : ℝ) :=
  dilate f ((tau ν s)^(q+ν/2)) ((tau ν s)^ν)
def jet (f : ℝ → ℂ) (q ν : ℝ) (j : ℕ) (s r : ℝ) :=
  if j = 0 then profile f q ν s r
  else (s:ℂ)*deriv (fun t => profile f q ν t r) s

theorem dilation_energy {f : ℝ → ℂ} {a b : ℝ} (hf : Regular f)
    (hfi : radial f) (ha : 0 < a) (hb : 0 < b) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    IntegrableOn (density (dilate f a b) m) (Ioi 0) ∧
    energy (dilate f a b) m = (if m = 1 then a^2/b else a^2*b) * energy f m := by
  let A := if m = 1 then a^2 else (a*b)^2
  have hs : EqOn (density (dilate f a b) m) (fun x => A*density f m (b*x)) (Ioi 0) := by
    intro r hr
    obtain ⟨u,v⟩ := (dilation_derivs (a := a) hf hb).2 r hr
    simp only [density, v, u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos hb, A]
    split <;> ring
  have hi := (integrableOn_Ioi_comp_mul_left_iff (density f m) 0 hb).mpr
    (by rw [mul_zero]; exact hfi m hm)
  refine ⟨IntegrableOn.congr_fun (hi.const_mul A) hs.symm measurableSet_Ioi, ?_⟩
  unfold energy
  rw [setIntegral_congr_fun measurableSet_Ioi hs, integral_const_mul,
    integral_comp_mul_left_Ioi _ _ hb, mul_zero, smul_eq_mul]
  unfold A
  split <;> field_simp

theorem scale_norm {f : ℝ → ℂ} {q ν s : ℝ} (hf : Regular f) (hfi : radial f)
    (hν : 1 < ν) (hs : 1 ≤ s) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    IntegrableOn (density (profile f q ν s) m) (Ioi 0) ∧
    hNorm (profile f q ν s) m =
      (tau ν s)^(q+((m:ℝ)-1)*ν)*hNorm f m := by
  have hn : 0 < ν := by linarith
  have hp : 0 < s := by linarith
  have ht : 0 < tau ν s := by unfold tau; positivity
  obtain ⟨hi,he⟩ := dilation_energy hf hfi
    (Real.rpow_pos_of_pos ht (q+ν/2)) (Real.rpow_pos_of_pos ht ν) m hm
  have hfactor : (if m = 1 then (tau ν s ^ (q+ν/2))^2/(tau ν s ^ ν)
        else (tau ν s ^ (q+ν/2))^2 * tau ν s^ν) =
      (tau ν s^(q+((m:ℝ)-1)*ν))^2 := by
    simp only [sq, ← Real.rpow_add ht]
    rcases hm with rfl | rfl
    · rw [ite_eq_left rfl, ← Real.rpow_sub ht]
      congr 1
      push_cast
      ring
    · rw [ite_eq_right (by decide : (2:ℕ) ≠ 1)]
      congr 1
      push_cast
      ring
  refine ⟨hi,?_⟩
  unfold profile hNorm
  rw [he,hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]


theorem profile_bound {f : ℝ → ℂ} {q ν s : ℝ} (hf : Regular f) (hfi : radial f)
    (hν : 1 < ν) (hq : 0 < q) (hs : 1 ≤ s) :
    Regular (profile f q ν s) ∧ radial (profile f q ν s) ∧
    xNorm (profile f q ν s) ≤ (hNorm f 1 + hNorm f 2) * s ^ (-(q/(2*ν))) := by
  have hn : 0 < ν := by linarith
  have hp : 0 < s := by linarith
  have ht : 0 < tau ν s := by unfold tau; positivity
  have hh : tau ν s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (neg_nonpos.mpr (by positivity))
  have hu : (tau ν s)^q ≤ s^(-(q/(2*ν))) := by
    unfold tau
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2*ν*s)]
    rw [show -(1/(2*ν))*q = -(q/(2*ν)) by ring]
    exact Real.rpow_le_rpow_of_nonpos hp (by nlinarith) (neg_nonpos.mpr (by positivity))
  have hv : (tau ν s)^(q+ν) ≤ s^(-(q/(2*ν))) := by
    rw [Real.rpow_add ht]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one ht.le hh hn.le)).trans hu
  refine ⟨(dilation_derivs hf (Real.rpow_pos_of_pos ht ν)).1,
    fun m hm => (scale_norm (q := q) hf hfi hν hs m hm).1, ?_⟩
  refine (xNorm_add _).trans ?_
  rw [(scale_norm hf hfi hν hs 1 (.inl rfl)).2, (scale_norm hf hfi hν hs 2 (.inr rfl)).2,
    show q+((↑(1:ℕ):ℝ)-1)*ν=q by push_cast; ring,
    show q+((↑(2:ℕ):ℝ)-1)*ν=q+ν by push_cast; ring,
    add_mul, mul_comm (hNorm f 1), mul_comm (hNorm f 2)]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _))

def timeRow (f : ℝ → ℂ) (q ν : ℝ) :=
  mix (-(↑(q+ν/2 : ℝ) / ↑(2*ν : ℝ) : ℂ)) (-1/2) f (euler f)

private theorem power_deriv {ν s : ℝ} (p : ℝ) (hν : 1 < ν) (hs : 0 < s) :
    HasDerivAt (fun t => (tau ν t)^p) ((-p/(2*ν)) * (tau ν s)^p / s) s := by
  have hn : 0 < ν := by linarith
  have hbase : 0 < 2*ν*s := by positivity
  have ht : 0 < tau ν s := by unfold tau; positivity
  have ht' : HasDerivAt (tau ν) ((2*ν*1) * (-(1/(2*ν))) * (2*ν*s)^(-(1/(2*ν))-1)) s :=
    ((hasDerivAt_id' s).const_mul (2*ν)).rpow_const (p := -(1/(2*ν))) (.inl hbase.ne')
  convert ht'.rpow_const (p := p) (.inl ht.ne') using 1
  rw [Real.rpow_sub_one ht.ne', Real.rpow_sub_one hbase.ne']
  unfold tau at *
  field_simp

theorem euler_time {f : ℝ → ℂ} {q ν s r : ℝ} (hf : Regular f)
    (hν : 1 < ν) (hs : 0 < s) (hr : 0 < r) :
    (s:ℂ) * deriv (fun t => profile f q ν t r) s = profile (timeRow f q ν) q ν s r := by
  have hn : 0 < ν := by linarith
  have ht : 0 < tau ν s := by unfold tau; positivity
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hn' : (ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have h := (hf.d _ (mul_pos (Real.rpow_pos_of_pos ht ν) hr)).hasDerivAt.scomp s
    ((power_deriv ν hν hs).mul_const r)
  have h' := ((power_deriv (q+ν/2) hν hs).ofReal_comp).fun_mul h
  change (s:ℂ)*deriv (fun t => ((tau ν t ^ (q+ν/2) : ℝ) : ℂ) *
      (f ∘ (fun u => (tau ν u)^ν * r)) t) s = _
  rw [h'.deriv, Complex.real_smul, Function.comp_apply]
  unfold profile dilate timeRow mix euler
  push_cast
  field_simp

private theorem transfer {f g : ℝ → ℂ} (h : EqOn f g (Ioi 0))
    (hg : Regular g) (hi : radial g) : Regular f ∧ radial f ∧ xNorm f = xNorm g := by
  have h0 (x : ℝ) (hx : 0 < x) : f =ᶠ[𝓝 x] g :=
    eventually_of_mem (Ioi_mem_nhds hx) (fun _ hy => h hy)
  have h1 (x : ℝ) (hx : 0 < x) : deriv f =ᶠ[𝓝 x] deriv g := (h0 x hx).deriv
  have he (m : ℕ) : EqOn (density f m) (density g m) (Ioi 0) := by
    intro x hx
    unfold density
    rw [(h1 x hx).deriv_eq, (h0 x hx).deriv_eq]
  refine ⟨⟨fun x hx => (hg.d x hx).congr_of_eventuallyEq (h0 x hx),
    fun x hx => (hg.dd x hx).congr_of_eventuallyEq (h1 x hx)⟩,
    fun m hm => (hi m hm).congr_fun (he m).symm measurableSet_Ioi, ?_⟩
  unfold xNorm energy
  rw [setIntegral_congr_fun measurableSet_Ioi (he 1), setIntegral_congr_fun measurableSet_Ioi (he 2)]


theorem time_diff {f : ℝ → ℂ} {q ν s : ℝ} (hν : 1 < ν)
    (hf : Endpoint f) (hs : 1 ≤ s) (r : ℝ) (hr : 0 < r) :
    DifferentiableAt ℝ (fun t => profile f q ν t r) s := by
  obtain ⟨_,_,_,_,hf,_⟩ := hf
  have hs' : 0 < s := by linarith
  have hn : 0 < ν := by linarith
  have ht : 0 < tau ν s := by unfold tau; positivity
  have h := (hf.d _ (mul_pos (Real.rpow_pos_of_pos ht ν) hr)).hasDerivAt.scomp s
    ((power_deriv ν hν hs').mul_const r)
  exact (((power_deriv (q+ν/2) hν hs').ofReal_comp).fun_mul h).differentiableAt

theorem for_filtration {f : ℝ → ℂ} {q ν : ℝ}
    (hν : 1 < ν) (hq : 0 < q) (hf : Endpoint f) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ j : ℕ, j ≤ 1 →
      (∀ r : ℝ, 0 < r → DifferentiableAt ℝ (jet f q ν j s) r ∧
        DifferentiableAt ℝ (deriv (jet f q ν j s)) r) ∧
      (∀ m : ℕ, m = 1 ∨ m = 2 → IntegrableOn (density (jet f q ν j s) m) (Ioi 0)) ∧
      xNorm (jet f q ν j s) ≤ C * s ^ (-(q/(2*ν))) := by
  obtain ⟨p,C,hp,_,hf,hd⟩ := hf
  let g := timeRow f q ν
  have hg : Symbol g p _ := mix_symbol hf hd (-(↑(q+ν/2 : ℝ) / ↑(2*ν : ℝ) : ℂ)) (-1/2)
  let A := hNorm f 1 + hNorm f 2
  let B := hNorm g 1 + hNorm g 2
  have hA : 0 ≤ A := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨1+A+B,by positivity,?_⟩
  intro s hs j hj
  have hs' : 0 < s := by linarith
  by_cases hz : j = 0
  · subst j
    obtain ⟨hr,hi,hb⟩ := profile_bound hf.toRegular (of_symbol hp hf) hν hq hs
    have he : jet f q ν 0 s = profile f q ν s := by funext x; simp [jet]
    rw [he]
    exact ⟨fun r h => ⟨hr.d r h,hr.dd r h⟩, hi,
      hb.trans (mul_le_mul_of_nonneg_right (show A ≤ 1+A+B by linarith) (by positivity))⟩
  · obtain ⟨hr,hi,hb⟩ := profile_bound hg.toRegular (of_symbol hp hg) hν hq hs
    have he : EqOn (jet f q ν j s) (profile g q ν s) (Ioi 0) := by
      intro r h
      simp only [jet,hz,ite_false]
      exact euler_time hf.toRegular hν hs' h
    obtain ⟨hr',hi',hn⟩ := transfer he hr hi
    refine ⟨fun r h => ⟨hr'.d r h,hr'.dd r h⟩,hi',?_⟩
    rw [hn]
    exact hb.trans (mul_le_mul_of_nonneg_right (show B ≤ 1+A+B by linarith) (by positivity))

/-- Only the matching complex exponent and a transported logarithm have
the claimed time-independent physical form. -/
def exponent (q γ : ℝ) : ℂ := 2*(q:ℂ)-1/2 + 2*Complex.I*(γ:ℂ)

theorem stationary_term {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (q γ : ℝ) (l : ℕ) :
    Complex.exp (Complex.I * (γ:ℂ) * (Real.log t : ℂ)) * ((t^(q-1/4) : ℝ):ℂ) *
      (((r / Real.sqrt t : ℝ):ℂ) ^ exponent q γ) *
      ((Real.log (r/Real.sqrt t) + Real.log t/2 : ℝ):ℂ)^l =
      (r:ℂ)^exponent q γ * (Real.log r : ℂ)^l := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hy := div_pos hr hs
  have he : Real.log (r/Real.sqrt t) + Real.log t/2 = Real.log r := by
    rw [Real.log_div hr.ne' hs.ne', Real.log_sqrt ht.le]
    ring
  rw [he, Complex.ofReal_cpow ht.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log ht.le, ← Complex.ofReal_log hy.le, ← Complex.ofReal_log hr.le,
    Real.log_div hr.ne' hs.ne', Real.log_sqrt ht.le, ← Complex.exp_add, ← Complex.exp_add]
  unfold exponent
  congr 2
  push_cast
  ring


/-- The endpoint-to-energy assertion is independent of the rule used to
produce the subtracted coefficient. At q ≥ ν/2 the matched power 2q is
eligible for the terminal class in item 34. -/
theorem original36_corrected {f : ℝ → ℂ} {q ν : ℝ}
    (hν : 1 < ν) (hq : 0 < q) (hf : Endpoint f) :
    radial f ∧ radial (euler f) ∧
    (∀ s : ℝ, 1 ≤ s → ∀ m : ℕ, m = 1 ∨ m = 2 →
      IntegrableOn (density (profile f q ν s) m) (Ioi 0) ∧
      hNorm (profile f q ν s) m =
        tau ν s ^ (q+((m:ℝ)-1)*ν)*hNorm f m) ∧
    (∀ s : ℝ, 1 ≤ s → ∀ r : ℝ, 0 < r →
      DifferentiableAt ℝ (fun t => profile f q ν t r) s ∧
      (s:ℂ)*deriv (fun t => profile f q ν t r) s = profile (timeRow f q ν) q ν s r) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
      radial (jet f q ν 0 s) ∧ radial (jet f q ν 1 s) ∧
      xNorm (jet f q ν 0 s) + xNorm (jet f q ν 1 s) ≤ C * s ^ (-(q/(2*ν)))) ∧
    (∀ γ r t : ℝ, 0 < r → 0 < t → ∀ l : ℕ,
      Complex.exp (Complex.I * (γ:ℂ) * (Real.log t : ℂ)) * ((t^(q-1/4) : ℝ):ℂ) *
      (((r / Real.sqrt t : ℝ):ℂ) ^ exponent q γ) *
      ((Real.log (r/Real.sqrt t) + Real.log t/2 : ℝ):ℂ)^l =
      (r:ℂ)^exponent q γ * (Real.log r : ℂ)^l) ∧
    (ν/2 ≤ q → ν ≤ 2*q) := by
  obtain ⟨C,hC,hj⟩ := for_filtration hν hq hf
  have ht {s : ℝ} := time_diff (q := q) (s := s) hν hf
  obtain ⟨_,_,hp,_,h0,h1⟩ := hf
  have hr := of_symbol hp h0
  refine ⟨hr, of_symbol hp h1, fun _ hs => scale_norm h0.toRegular hr hν hs,
    fun s hs r hr' => ⟨ht hs r hr',euler_time h0.toRegular hν (by linarith) hr'⟩,
    ⟨C+C,by positivity,?_⟩, fun γ _ _ hu hv l => stationary_term hu hv q γ l,
    fun _ => by linarith⟩
  intro s hs
  obtain ⟨_,ha,hb⟩ := hj s hs 0 (by decide)
  obtain ⟨_,hc,hd⟩ := hj s hs 1 (by decide)
  rw [add_mul]
  exact ⟨ha,hc,add_le_add hb hd⟩

#print axioms of_symbol
#print axioms mix_symbol
#print axioms dilation_derivs
#print axioms dilation_energy
#print axioms scale_norm
#print axioms profile_bound
#print axioms euler_time
#print axioms time_diff
#print axioms for_filtration
#print axioms stationary_term
#print axioms original36_corrected

end HBL.V7.Item36
