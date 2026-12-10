module
public import HBL.V7.Original27Bounds
import all HBL.V7.Original27Bounds
import all HBL.V7.Original22Frobenius

public section
noncomputable section
open Set Filter Metric Complex HBL.V7.Original22
open scoped Topology
namespace HBL.V7.Original27

/-- A triple of a function and its first two Euler derivatives. -/
structure Triple where
  f : ℂ → ℝ → ℂ
  u : ℂ → ℝ → ℂ
  v : ℂ → ℝ → ℂ

def OK (p : Triple) : Prop :=
  ∀ σ, Nonres σ → ∀ y : ℝ, 0 < y →
    HasDerivAt (p.f σ) (p.u σ y / y) y ∧ HasDerivAt (p.u σ) (p.v σ y / y) y

def Step (p r : Triple) : Prop :=
  ∀ σ, Nonres σ → ∀ y : ℝ, 0 < y →
    HasDerivAt (fun t => p.f t y) (r.f σ y) σ ∧
    HasDerivAt (fun t => p.u t y) (r.u σ y) σ ∧
    HasDerivAt (fun t => p.v t y) (r.v σ y) σ

def plus (p r : Triple) : Triple :=
  ⟨fun σ y => p.f σ y + r.f σ y, fun σ y => p.u σ y + r.u σ y,
    fun σ y => p.v σ y + r.v σ y⟩

def timesLog (p : Triple) : Triple :=
  ⟨fun σ y => (Real.log y : ℂ) * p.f σ y,
   fun σ y => (Real.log y : ℂ) * p.u σ y + p.f σ y,
   fun σ y => (Real.log y : ℂ) * p.v σ y + 2 * p.u σ y⟩

theorem plus_ok {p r : Triple} (hp : OK p) (hr : OK r) : OK (plus p r) := by
  intro σ hs y hy
  unfold plus
  dsimp only
  rw [add_div, add_div]
  exact ⟨(hp σ hs y hy).1.add (hr σ hs y hy).1, (hp σ hs y hy).2.add (hr σ hs y hy).2⟩

theorem timesLog_ok {p : Triple} (hp : OK p) : OK (timesLog p) := by
  intro σ hs y hy
  obtain ⟨h₁,h₂⟩ := hp σ hs y hy
  have hd := (Real.hasDerivAt_log hy.ne').ofReal_comp
  unfold timesLog
  dsimp only
  constructor
  · convert hd.mul h₁ using 1
    rw [ofReal_inv]
    ring
  · convert (hd.mul h₂).add h₁ using 1
    rw [ofReal_inv]
    ring

theorem plus_step {p r p' r' : Triple} (hp : Step p p') (hr : Step r r') :
    Step (plus p r) (plus p' r') := by
  intro σ hs y hy
  obtain ⟨h₀,h₁,h₂⟩ := hp σ hs y hy
  obtain ⟨g₀,g₁,g₂⟩ := hr σ hs y hy
  exact ⟨h₀.add g₀, h₁.add g₁, h₂.add g₂⟩

theorem timesLog_step {p r : Triple} (hp : Step p r) :
    Step (timesLog p) (timesLog r) := by
  intro σ hs y hy
  obtain ⟨h₀,h₁,h₂⟩ := hp σ hs y hy
  exact ⟨h₀.const_mul _, (h₁.const_mul _).add h₀, (h₂.const_mul _).add (h₁.const_mul 2)⟩

def V (σ : ℂ) (y : ℝ) := Complex.exp (Real.log y * (σ+2))

def H (γ : ℝ) (q : ℂ) (l j : ℕ) (σ : ℂ) (y : ℝ) := G γ q l j σ ((y:ℂ)^2)

def base (γ : ℝ) (q : ℂ) (l : ℕ) : Triple :=
  ⟨fun σ y => V σ y * H γ q l 0 σ y,
   fun σ y => V σ y * ((σ+2) * H γ q l 0 σ y + 2 * (y:ℂ)^2 * H γ q l 1 σ y),
   fun σ y => V σ y * ((σ+2)^2 * H γ q l 0 σ y + 4 * (σ+3) * (y:ℂ)^2 * H γ q l 1 σ y
     + 4 * (y:ℂ)^4 * H γ q l 2 σ y)⟩

theorem H_y (γ : ℝ) (q : ℂ) (l j : ℕ) {σ : ℂ} (hs : Nonres σ) (y : ℝ) :
    HasDerivAt (H γ q l j σ) (H γ q l (j+1) σ y * (2*y)) y := by
  have h := ((G_arg γ q l j hs ((y:ℂ)^2)).comp (y:ℂ) ((hasDerivAt_id' (y:ℂ)).pow 2)).comp_ofReal
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Function.comp_apply, H] using! h

theorem base_ok (γ : ℝ) (q : ℂ) (l : ℕ) : OK (base γ q l) := by
  intro σ hs y hy
  have hn : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hv : HasDerivAt (V σ) (V σ y * ((y:ℂ)⁻¹ * (σ+2))) y := by
    simpa only [ofReal_inv] using!
      (((Real.hasDerivAt_log hy.ne').ofReal_comp).mul_const (σ+2)).cexp
  have h₀ := H_y γ q l 0 hs y
  have h₁ := H_y γ q l 1 hs y
  have hy₂ := (((hasDerivAt_id' (y:ℂ)).pow 2).comp_ofReal).const_mul 2
  unfold base
  dsimp only
  constructor
  · convert hv.mul h₀ using 1
    field_simp
  · convert hv.mul ((h₀.const_mul (σ+2)).add (hy₂.mul h₁)) using 1
    norm_num
    field_simp
    ring

set_option maxHeartbeats 800000 in
theorem base_step (γ : ℝ) (q : ℂ) (l : ℕ) :
    Step (base γ q l) (plus (timesLog (base γ q l)) (base γ q (l+1))) := by
  intro σ hs y _
  have hm := (hasDerivAt_id' σ).add_const 2
  have hv : HasDerivAt (fun t => V t y) (V σ y * (Real.log y : ℂ)) σ := by
    simpa only [mul_one] using! (hm.const_mul (Real.log y : ℂ)).cexp
  have hd (j : ℕ) : HasDerivAt (fun t => H γ q l j t y) (H γ q (l+1) j σ y) σ :=
    G_param γ q l j hs _
  unfold plus timesLog base
  dsimp only
  refine ⟨?_,?_,?_⟩
  · convert hv.mul (hd 0) using 1
    ring
  · convert hv.mul ((hm.mul (hd 0)).add ((hd 1).const_mul (2*(y:ℂ)^2))) using 1
    norm_num
    ring
  · have he := (((hasDerivAt_id' σ).add_const 3).const_mul 4).mul_const ((y:ℂ)^2)
    convert hv.mul ((((hm.pow 2).mul (hd 0)).add (he.mul (hd 1))).add
      ((hd 2).const_mul (4*(y:ℂ)^4))) using 1
    norm_num
    ring


/-- Closure under arbitrary parameter differentiation without interchanging
formal partials. The induction keeps both ordinary Euler derivatives. -/
inductive Built (γ : ℝ) (q : ℂ) : Triple → Prop
  | start (l : ℕ) : Built γ q (base γ q l)
  | add {p r : Triple} : Built γ q p → Built γ q r → Built γ q (plus p r)
  | log {p : Triple} : Built γ q p → Built γ q (timesLog p)

theorem Built.ok {γ : ℝ} {q : ℂ} {p : Triple} (h : Built γ q p) : OK p := by
  induction h with
  | start l => exact base_ok γ q l
  | add _ _ hp hr => exact plus_ok hp hr
  | log _ hp => exact timesLog_ok hp

theorem Built.next {γ : ℝ} {q : ℂ} {p : Triple} (h : Built γ q p) :
    ∃ r, Built γ q r ∧ Step p r := by
  induction h with
  | start l => exact ⟨_, .add (.log (.start l)) (.start (l+1)), base_step γ q l⟩
  | add _ _ hp hr =>
    obtain ⟨_,a,b⟩ := hp
    obtain ⟨_,c,d'⟩ := hr
    exact ⟨_, .add a c, plus_step b d'⟩
  | log _ hp =>
    obtain ⟨_,a,b⟩ := hp
    exact ⟨_, .log a, timesLog_step b⟩

def op (γ : ℝ) (q : ℂ) (p : Triple) (σ : ℂ) (y : ℝ) :=
  (p.v σ y + p.u σ y) / (y:ℂ)^2 + I/2 * p.u σ y +
    (γ + I * (1/4-q)) * p.f σ y

theorem op_param (γ : ℝ) (q : ℂ) {p r : Triple} (hr : Step p r)
    {σ : ℂ} (hs : Nonres σ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => op γ q p t y) (op γ q r σ y) σ := by
  obtain ⟨h₀,h₁,h₂⟩ := hr σ hs y hy
  exact (((h₂.add h₁).div_const _).add (h₁.const_mul _)).add (h₀.const_mul _)

theorem op_radial (γ : ℝ) (q : ℂ) {p : Triple} (hp : OK p)
    {σ : ℂ} (hs : Nonres σ) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (p.f σ) y ∧ DifferentiableAt ℝ (deriv (p.f σ)) y ∧
    radialOp γ q (p.f σ) y = op γ q p σ y := by
  obtain ⟨h₁,h₂⟩ := hp σ hs y hy
  have hy' : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have h₃ : HasDerivAt (deriv (p.f σ)) ((p.v σ y / y * y - p.u σ y * 1)/(y:ℂ)^2) y := by
    apply (h₂.div (hasDerivAt_id' (y:ℂ)).comp_ofReal hy').congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with x hx
    exact (hp σ hs x hx).1.deriv
  refine ⟨h₁.differentiableAt, h₃.differentiableAt, ?_⟩
  rw [radialOp, op, h₃.deriv, h₁.deriv]
  field_simp
  ring


theorem d_start (γ : ℝ) (q : ℂ) {σ : ℂ} (hs : Nonres σ) :
    ((σ+2)*(σ+3)) * d γ q σ 0 = 1 := by
  have a : σ+2 ≠ 0 := by simpa using hs 0
  have b : σ+3 ≠ 0 := by convert hs 1 using 1; norm_num; ring
  rw [d, mul_div_cancel₀ _ (mul_ne_zero a b)]

theorem d_rec (γ : ℝ) (q : ℂ) {σ : ℂ} (hs : Nonres σ) (n : ℕ) :
    ((σ+4+2*n)*(σ+5+2*n)) * d γ q σ (n+1) =
      -(γ + I*((n:ℂ)+σ/2+5/4-q)) * d γ q σ n := by
  rw [d, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero (gaps hs n).1 (gaps hs n).2)]

set_option maxHeartbeats 500000 in
theorem G_ode (γ : ℝ) (q : ℂ) {σ : ℂ} (hs : Nonres σ) (z : ℂ) :
    let c := d γ q σ
    (σ+2)*(σ+3) * series c z +
      z * ((4*σ+14) * series (D c) z + 4 * (z * series (D (D c)) z) +
      ((γ + I*(σ/2+5/4-q)) * series c z + I * (z * series (D c) z))) = 1 := by
  obtain ⟨_,_,_,hr,hb⟩ := d_bound γ q hs
  have h := (hb σ (mem_ball_self hr)).2
  let c := d γ q σ
  let A := (σ+2)*(σ+3)
  let B := (γ:ℂ) + I*(σ/2+5/4-q)
  have ht : HasSum (fun n => c (n+1)*z^(n+1)) (series c z - c 0) := by
    have h' := (hasSum_nat_add_iff' 1).mpr (h.summable z).hasSum
    simpa only [Finset.sum_range_one, pow_zero, mul_one, series, c] using h'
  have hall := (ht.mul_left A).add ((((h.diff.summable z).hasSum.mul_left (4*σ+14)).add
      ((h.diff.euler z).mul_left 4) |>.add
      (((h.summable z).hasSum.mul_left B).add ((h.euler z).mul_left I))).mul_left z)
  have he : A * (series c z - c 0) + z * ((4*σ+14) * series (D c) z +
      4 * (z * series (D (D c)) z) + (B * series c z + I * (z * series (D c) z))) = 0 := by
    apply hall.unique
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0) using 1
    funext n
    dsimp [A, B, c, D, pow_succ]
    linear_combination z * z^n * d_rec γ q hs n
  dsimp only
  unfold A B c at he
  linear_combination he + d_start γ q hs

theorem V_eq (σ : ℂ) {y : ℝ} (hy : 0 < y) :
    V σ y = (y:ℂ)^σ * (y:ℂ)^2 := by
  have hy' := ofReal_ne_zero.mpr hy.ne'
  rw [V, Complex.ofReal_log hy.le, ← Complex.cpow_def_of_ne_zero hy', Complex.cpow_add _ _ hy']
  norm_num

set_option maxHeartbeats 500000 in
theorem base_ode (γ : ℝ) (q : ℂ) {σ : ℂ} (hs : Nonres σ) {y : ℝ} (hy : 0 < y) :
    op γ q (base γ q 0) σ y = (y:ℂ)^σ := by
  have hn : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have h := G_ode γ q hs ((y:ℂ)^2)
  dsimp only at h
  have hz : jet γ q 0 σ = d γ q σ := by
    funext n
    rw [jet, iteratedDeriv_zero]
  simp only [op, base, V_eq σ hy, H, G, seq, hz]
  field_simp
  linear_combination 8 * (y:ℂ)^σ * h

def P (γ : ℝ) (q σ : ℂ) (y : ℝ) := (base γ q 0).f σ y

theorem P_sum (γ : ℝ) (q : ℂ) {σ : ℂ} (hs : Nonres σ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => d γ q σ n * (y:ℂ)^(σ+2+2*n)) (P γ q σ y) := by
  have hn : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  obtain ⟨_,_,_,hr,hb⟩ := d_bound γ q hs
  have h := (hb σ (mem_ball_self hr)).2
  have hz : jet γ q 0 σ = d γ q σ := by
    funext n
    rw [jet, iteratedDeriv_zero]
  simp only [P, base, V_eq σ hy, H, G, seq, hz, series]
  convert (h.summable ((y:ℂ)^2)).hasSum.mul_left ((y:ℂ)^σ * (y:ℂ)^2) using 1
  funext n
  rw [Complex.cpow_add _ _ hn, Complex.cpow_add _ _ hn,
      show (2:ℂ)*n=((2*n:ℕ):ℂ) by push_cast; rfl, Complex.cpow_natCast, pow_mul]
  norm_num
  ring


def logSol (γ : ℝ) (q : ℂ) (l : ℕ) (σ : ℂ) (y : ℝ) :=
  iteratedDeriv l (fun w => P γ q w y) σ

/-- The whole parameter jet, including the differentiated equations.
Each step is taken on the open nonresonant set, not merely at one parameter. -/
theorem jet_solution (γ : ℝ) (q : ℂ) (l : ℕ) :
    ∃ p, Built γ q p ∧ ∀ σ, Nonres σ → ∀ y : ℝ, 0 < y →
      logSol γ q l σ y = p.f σ y ∧
      op γ q p σ y = (y:ℂ)^σ * (Real.log y : ℂ)^l := by
  induction l with
  | zero =>
    refine ⟨_, .start 0, ?_⟩
    intro σ hs y hy
    simp only [logSol, iteratedDeriv_zero, P, pow_zero, mul_one]
    exact ⟨trivial, base_ode γ q hs hy⟩
  | succ l ih =>
    obtain ⟨p,hp,he⟩ := ih
    obtain ⟨r,hr,hstep⟩ := hp.next
    refine ⟨r,hr,?_⟩
    intro σ hs y hy
    have hn : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    constructor
    · have hd : HasDerivAt (fun t => logSol γ q l t y) (r.f σ y) σ := by
        apply (hstep σ hs y hy).1.congr_of_eventuallyEq
        filter_upwards [open_nonres.mem_nhds hs] with t ht
        exact (he t ht y hy).1
      rw [logSol, iteratedDeriv_succ]
      exact hd.deriv
    · have hd : HasDerivAt (fun t : ℂ => (y:ℂ)^t * (Real.log y : ℂ)^l)
          (op γ q r σ y) σ := by
        apply (op_param γ q hstep hs hy).congr_of_eventuallyEq
        filter_upwards [open_nonres.mem_nhds hs] with t ht
        exact (he t ht y hy).2.symm
      apply hd.unique
      simp only [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log hy.le]
      convert ((hasDerivAt_id' σ).const_mul (Real.log y : ℂ)).cexp.mul_const
        ((Real.log y : ℂ)^l) using 1
      rw [pow_succ]
      ring

theorem log_solution (γ : ℝ) (q : ℂ) (l : ℕ) {σ : ℂ} (hs : Nonres σ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun w => logSol γ q l w y) (logSol γ q (l+1) σ y) σ ∧
    DifferentiableAt ℝ (logSol γ q l σ) y ∧
    DifferentiableAt ℝ (deriv (logSol γ q l σ)) y ∧
    radialOp γ q (logSol γ q l σ) y = (y:ℂ)^σ * (Real.log y : ℂ)^l := by
  obtain ⟨p,hp,he⟩ := jet_solution γ q l
  obtain ⟨r,_,hstep⟩ := hp.next
  have hd : HasDerivAt (fun w => logSol γ q l w y) (r.f σ y) σ := by
    apply (hstep σ hs y hy).1.congr_of_eventuallyEq
    filter_upwards [open_nonres.mem_nhds hs] with t ht
    exact (he t ht y hy).1
  refine ⟨?_, ?_⟩
  · rw [show logSol γ q (l+1) σ y = deriv (fun w => logSol γ q l w y) σ by
          simp only [logSol, iteratedDeriv_succ]]
    exact hd.differentiableAt.hasDerivAt
  · have eq : logSol γ q l σ =ᶠ[𝓝 y] p.f σ := by
      filter_upwards [lt_mem_nhds hy] with x hx
      exact (he σ hs x hx).1
    obtain ⟨h₁,h₂,h₃⟩ := op_radial γ q hp.ok hs hy
    refine ⟨h₁.congr_of_eventuallyEq eq, h₂.congr_of_eventuallyEq eq.deriv, ?_⟩
    rw [radialOp, eq.deriv.deriv.eq_of_nhds, eq.deriv.eq_of_nhds, eq.eq_of_nhds]
    exact h₃.trans (he σ hs y hy).2

/-- Item 27 with the original nonresonant hypothesis and the very same
real-variable radial operator as item 22. -/
theorem original27_powerlog (γ : ℝ) (q σ : ℂ) (hs : ∀ n : ℕ, σ + 2 + n ≠ 0) :
    d γ q σ 0 = 1 / ((σ+2)*(σ+3)) ∧
    (∀ n : ℕ, d γ q σ (n+1) = -(γ + I*((n:ℂ)+σ/2+5/4-q)) /
      ((σ+4+2*n)*(σ+5+2*n)) * d γ q σ n) ∧
    ∀ y : ℝ, 0 < y →
      HasSum (fun n : ℕ => d γ q σ n * (y:ℂ)^(σ+2+2*n)) (P γ q σ y) ∧
      radialOp γ q (P γ q σ) y = (y:ℂ)^σ ∧
      ∀ l : ℕ,
        HasDerivAt (iteratedDeriv l (fun t => P γ q t y))
          (iteratedDeriv (l+1) (fun t => P γ q t y) σ) σ ∧
        DifferentiableAt ℝ (fun x => iteratedDeriv l (fun t => P γ q t x) σ) y ∧
        DifferentiableAt ℝ (deriv (fun x => iteratedDeriv l (fun t => P γ q t x) σ)) y ∧
        radialOp γ q (fun x => iteratedDeriv l (fun t => P γ q t x) σ) y =
          (y:ℂ)^σ * (Real.log y : ℂ)^l := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  intro y hy
  exact ⟨P_sum γ q hs hy,
    (op_radial γ q (base_ok γ q 0) hs hy).2.2.trans (base_ode γ q hs hy),
    fun l => log_solution γ q l hs hy⟩

#print axioms HBL.V7.Original27.original27_powerlog
end HBL.V7.Original27


