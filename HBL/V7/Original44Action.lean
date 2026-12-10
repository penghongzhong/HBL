module
public import HBL.V7.Original35Corrected
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The remote monomial is differentiated with τ=T-t and the three-dimensional
radial Laplacian. This module does not assert closure of the nonlinear recursion. -/
@[expose] public section
noncomputable section
open Complex Filter
open scoped Topology
namespace HBL.V7.Item44

def phase (γ τ r : ℝ) : ℝ := -2*γ*Real.log τ + r^2/(4*τ)
def L (τ r : ℝ) : ℂ := Real.log r - (Real.log τ : ℂ)
def carrier (w k γ τ r : ℝ) : ℂ :=
  ((τ^w:ℝ):ℂ) * exp (I * k * (phase γ τ r : ℂ))
def logRow (g : ℝ → ℂ) (l : ℕ) (τ r : ℝ) : ℂ := L τ r ^ l * g r
def atom (g : ℝ → ℂ) (l : ℕ) (w k γ T t r : ℝ) :=
  carrier w k γ (T-t) r * logRow g l (T-t) r

def lp (l : ℕ) (x : ℂ) : ℂ := (l:ℂ)*x^(l-1)
def lpp (l : ℕ) (x : ℂ) : ℂ := (l:ℂ)*((l-1:ℕ):ℂ)*x^(l-2)

theorem phase_t (γ r : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun u => phase γ u r) (-2*γ/τ - r^2/(4*τ^2)) τ := by
  have hd := ((Real.hasDerivAt_log hτ.ne').const_mul (-2*γ)).fun_add
    ((hasDerivAt_const τ (r^2)).fun_div ((hasDerivAt_id' τ).const_mul 4)
      (by positivity : 4*τ ≠ 0))
  convert hd using 1
  · rfl
  field_simp
  ring

theorem carrier_t (w k γ r : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun u => carrier w k γ u r)
      (carrier w k γ τ r * ((w:ℂ)/τ + I*(k:ℂ)*(-2*(γ:ℂ)/τ-(r:ℂ)^2/(4*(τ:ℂ)^2)))) τ := by
  have h := ((hasDerivAt_id' τ).rpow_const (p := w) (.inl hτ.ne')).ofReal_comp.fun_mul
    (((phase_t γ r hτ).ofReal_comp.const_mul (I*k)).cexp)
  convert h using 1
  · rfl
  rw [Real.rpow_sub_one hτ.ne']
  unfold carrier
  push_cast
  ring

theorem row_t (g : ℝ → ℂ) (l : ℕ) (r : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun u => logRow g l u r) (-(lp l (L τ r) * g r)/(τ:ℂ)) τ := by
  have hu : HasDerivAt (fun t => L t r) (-(τ:ℂ)⁻¹) τ := by
    simpa only [L,Complex.ofReal_inv] using!
      (Real.hasDerivAt_log hτ.ne').ofReal_comp.const_sub (Real.log r:ℂ)
  convert ((hu.fun_pow l).mul_const (g r)) using 1
  · rfl
  unfold lp
  ring

def dt (a A B w k γ τ r : ℂ) :=
  -(a*(w/τ + I*k*(-2*γ/τ-r^2/(4*τ^2)))*A + a * (-B/τ))

theorem atom_t (g : ℝ → ℂ) (l : ℕ) (w k γ T t r : ℝ) (ht : 0 < T-t) :
    HasDerivAt (fun v => atom g l w k γ T v r)
      (dt (carrier w k γ (T-t) r) (logRow g l (T-t) r)
        (lp l (L (T-t) r) * g r) w k γ (T-t:ℝ) r) t := by
  have h := ((carrier_t w k γ r ht).fun_mul (row_t g l r ht)).scomp t
    ((hasDerivAt_id' t).const_sub T)
  simpa only [Function.comp_def,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_one,
    neg_one_mul,dt,atom] using h

def phaseD (k τ r : ℝ) : ℂ := I*(k:ℂ)*(r:ℂ)/(2*τ)

theorem carrier_r (w k γ r τ : ℝ) :
    HasDerivAt (carrier w k γ τ)
      (carrier w k γ τ r * phaseD k τ r) r := by
  have hφ : HasDerivAt (phase γ τ) (r/(2*τ)) r := by
    convert (((hasDerivAt_id' r).fun_pow 2).div_const (4*τ)).const_add
      (-2*γ*Real.log τ) using 1
    · rfl
    norm_num
    rw [show 4*τ = 2*(2*τ) by ring,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  convert (hφ.ofReal_comp.const_mul (I*k)).cexp.const_mul ((τ^w:ℝ):ℂ) using 1
  · rfl
  unfold carrier phaseD
  push_cast
  ring

theorem carrier_rr (w k γ r τ : ℝ) :
    HasDerivAt (deriv (carrier w k γ τ))
      (carrier w k γ τ r * (phaseD k τ r ^ 2 + I*(k:ℂ)/(2*τ))) r := by
  have h : HasDerivAt (phaseD k τ) (I*(k:ℂ)/(2*τ)) r := by
    simpa only [phaseD,Complex.ofReal_one,mul_one] using!
      (((hasDerivAt_id' r).ofReal_comp.const_mul (I*k)).div_const (2*τ:ℂ))
  have he : deriv (carrier w k γ τ) = fun x => carrier w k γ τ x * phaseD k τ x :=
    funext fun x => (carrier_r w k γ x τ).deriv
  rw [he]
  convert (carrier_r w k γ r τ).fun_mul h using 1
  ring

theorem log_r (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (L τ) ((r:ℂ)⁻¹) r := by
  simpa only [L,Complex.ofReal_inv] using!
    (Real.hasDerivAt_log hr.ne').ofReal_comp.sub_const (Real.log τ:ℂ)

theorem lp_r (l : ℕ) (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => lp l (L τ x)) (lpp l (L τ r)/(r:ℂ)) r := by
  convert ((log_r τ hr).fun_pow (l-1)).const_mul (l:ℂ) using 1
  · rfl
  rw [show l-1-1 = l-2 by omega]
  unfold lpp
  ring

theorem log_pow_r (l : ℕ) (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => L τ x ^ l) (lp l (L τ r)/(r:ℂ)) r := by
  convert (log_r τ hr).fun_pow l using 1
  unfold lp
  ring

theorem log_pow_rr (l : ℕ) (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => lp l (L τ x) / (x:ℂ))
      ((lpp l (L τ r) - lp l (L τ r))/(r:ℂ)^2) r := by
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  convert (lp_r l τ hr).fun_div ((hasDerivAt_id' r).ofReal_comp) hn using 1
  simp only [Complex.ofReal_one]
  field_simp


def R1 (x B g g' r : ℂ) := B/r * g + x * g'
def R2 (x B C g g' g'' r : ℂ) :=
  ((C-B)/r^2*g + B/r*g') + (B/r*g' + x*g'')

def d1 (a D x B g g' r : ℂ) := a*D*(x*g) + a*R1 x B g g' r
def d2 (a D J x B C g g' g'' r : ℂ) :=
  ((a*(D^2+J))*(x*g) + a*D*R1 x B g g' r)
  + (a*D*R1 x B g g' r + a*R2 x B C g g' g'' r)

def C2 (g : ℝ → ℂ) := ∀ x : ℝ, 0 < x →
  DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x

theorem rows_r {g : ℝ → ℂ} (hg : C2 g) (l : ℕ) (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (logRow g l τ)
      (R1 (L τ r ^ l) (lp l (L τ r)) (g r) (deriv g r) r) r ∧
    HasDerivAt (deriv (logRow g l τ))
      (R2 (L τ r ^ l) (lp l (L τ r)) (lpp l (L τ r)) (g r) (deriv g r)
        (deriv (deriv g) r) r) r := by
  have h (x : ℝ) (hx : 0 < x) := (log_pow_r l τ hx).fun_mul (hg x hx).1.hasDerivAt
  refine ⟨h r hr,?_⟩
  apply (((log_pow_rr l τ hr).fun_mul (hg r hr).1.hasDerivAt).fun_add
    ((log_pow_r l τ hr).fun_mul (hg r hr).2.hasDerivAt)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx using (h x hx).deriv

theorem atom_r {g : ℝ → ℂ} (hg : C2 g) (l : ℕ) (w k γ T t : ℝ) {r : ℝ} (hr : 0 < r) :
    let τ := T-t
    let z := L τ r
    let a := carrier w k γ τ r
    let D := phaseD k τ r
    HasDerivAt (atom g l w k γ T t)
      (d1 a D (z^l) (lp l z) (g r) (deriv g r) r) r ∧
    HasDerivAt (deriv (atom g l w k γ T t))
      (d2 a D (I*(k:ℂ)/(2*τ)) (z^l) (lp l z) (lpp l z) (g r) (deriv g r)
        (deriv (deriv g) r) r) r := by
  let τ := T-t
  have h (x : ℝ) (hx : 0 < x) := (carrier_r w k γ x τ).fun_mul (rows_r hg l τ hx).1
  refine ⟨h r hr,?_⟩
  have h' : HasDerivAt (logRow g l τ) (deriv (logRow g l τ) r) r :=
    (rows_r hg l τ hr).1.differentiableAt.hasDerivAt
  have hd := ((carrier_rr w k γ r τ).fun_mul h').fun_add
    ((carrier_r w k γ r τ).fun_mul (rows_r hg l τ hr).2)
  rw [(rows_r hg l τ hr).1.deriv, (carrier_r w k γ r τ).deriv] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  refine (h x hx).deriv.trans ?_
  rw [(rows_r hg l τ hx).1.deriv,(carrier_r w k γ x τ).deriv]

def leading (k x g r : ℂ) := -k*(k+1)/4 * r^2*x*g

def transport (w k γ x B g g' r : ℂ) :=
  -I*(w-3*k/2-2*I*k*γ)*x*g + I*k*r*x*g' + I*(k+1)*B*g

def space (x B C g g' g'' r : ℂ) :=
  x*(g''+2/r*g') + 2*B/r*g' + (C+B)/r^2*g

def output (a w k γ τ r x B C g g' g'' : ℂ) :=
  a/τ^2 * (leading k x g r + τ * transport w k γ x B g g' r
    + τ^2 * space x B C g g' g'' r)

set_option maxHeartbeats 1000000 in
theorem combine (a w k γ τ r x B C g g' g'' : ℂ) (ht : τ ≠ 0) (hr : r ≠ 0) :
    I*dt a (x*g) (B*g) w k γ τ r +
    d2 a (I*k*r/(2*τ)) (I*k/(2*τ)) x B C g g' g'' r +
    2/r*d1 a (I*k*r/(2*τ)) x B g g' r = output a w k γ τ r x B C g g' g'' := by
  unfold dt d2 d1 R2 R1 output leading transport space
  field_simp
  ring_nf
  simp only [I_sq]
  ring

#print axioms atom_t
#print axioms atom_r
#print axioms combine


/-- Exact i∂t + ∂r² + (2/r)∂r action for all log degrees and real frequencies.
The low and middle blocks are read off with shifts -2 and -1. -/
theorem remote_action {g : ℝ → ℂ} (hg : C2 g) (l : ℕ) (w k γ T t : ℝ)
    {r : ℝ} (ht : 0 < T-t) (hr : 0 < r) :
    let τ := T-t
    let z := L τ r
    let f := atom g l w k γ T
    I * deriv (fun v => f v r) t + deriv (deriv (f t)) r + 2/(r:ℂ) * deriv (f t) r =
      output (carrier w k γ τ r) w k γ τ r (z^l) (lp l z) (lpp l z)
        (g r) (deriv g r) (deriv (deriv g) r) := by
  obtain ⟨h1,h2⟩ := atom_r hg l w k γ T t hr
  dsimp only
  rw [(atom_t g l w k γ T t r ht).deriv,h2.deriv,h1.deriv]
  exact combine _ _ _ _ _ _ _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr ht.ne')
    (Complex.ofReal_ne_zero.mpr hr.ne')

theorem channels (w γ x B g g' r : ℂ) :
    leading (-1) x g r = 0 ∧ leading 0 x g r = 0 ∧
    I * transport w (-1) γ x B g g' r = x * (r*g' + (w+3/2+2*I*γ)*g) ∧
    I * transport w 0 γ x B g g' r = (w*x-B)*g := by
  simp only [leading,transport]
  refine ⟨by ring,by ring,?_,?_⟩
  · ring_nf
    simp only [I_sq,show I^3 = -I by rw [pow_succ,I_sq,neg_one_mul]]
    ring
  · ring_nf
    simp only [I_sq]
    ring

theorem generic_inverse {k r : ℂ} (hk : k ≠ 0) (hm : k ≠ -1) (hr : r ≠ 0) (F : ℂ) :
    ∃! g, leading k 1 g r = F := by
  have hp : k+1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  refine ⟨-4/(k*(k+1)*r^2)*F,?_,?_⟩
  · unfold leading
    field_simp
  intro g hg
  rw [← hg]
  unfold leading
  field_simp

#print axioms remote_action
#print axioms channels
#print axioms generic_inverse

end HBL.V7.Item44
