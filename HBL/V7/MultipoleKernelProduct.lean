import HBL.V7.MultipoleTwoRadius
import HBL.V7.BubbleEulerBounds
import Mathlib.Tactic

/-!
A finite expression algebra closes the Euler product rules for the
actual bubble-weighted two-radius logarithmic tail. It avoids assuming
a separate derivative bound for the nonlocal remainder.
-/
noncomputable section
open Set Polynomial
namespace HBL.V7.KernelEuler
open HBL.V7.BubbleEuler HBL.V7.TwoRadius HBL.V7.EulerTail
open HBL.V7.Multipole HBL.Modulation.AffineTail

def u (p : ℝ[X]) (r : ℝ) : ℝ := r*(p.eval (q r)*w r)

def step (p : ℝ[X]) : ℝ[X] :=
  p+(C 2*X*(1-X)*p.derivative-C 3*X*p)

theorem uw_diff (p : ℝ[X]) (r : ℝ) :
    DifferentiableAt ℝ (fun x => p.eval (q x)*w x) r := by
  have h1 := (p.hasDerivAt (q r)).comp r (q_deriv r)
  have h2 : HasDerivAt w (-HBL.V7.Phase.pot r*HBL.V7.Phase.phi r) r :=
    HBL.V7.Phase.phiD_deriv r
  exact (h1.mul h2).differentiableAt

theorem u_diff (p : ℝ[X]) (r : ℝ) :
    DifferentiableAt ℝ (u p) r := by
  exact ((hasDerivAt_id r).mul (uw_diff p r).hasDerivAt).differentiableAt

theorem u_euler (p : ℝ[X]) (r : ℝ) :
    r*deriv (u p) r = u (step p) r := by
  have h := (hasDerivAt_id r).mul (uw_diff p r).hasDerivAt
  change HasDerivAt (u p)
    (1*(p.eval (q r)*w r)+r*deriv (fun x => p.eval (q x)*w x) r) r at h
  have hp := polynomial_step p r
  change r*deriv (fun x => p.eval (q x)*w x) r =
    (C 2*X*(1-X)*p.derivative-C 3*X*p).eval (q r)*w r at hp
  rw [h.deriv,one_mul,hp]
  unfold u step
  rw [eval_add]
  ring

theorem u_bound (p : ℝ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, |u p r| ≤ C*(r*w r) := by
  have hc : Continuous (fun x : ℝ => |p.eval x|) := p.continuous.abs
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro r hr
  unfold u
  rw [abs_mul,abs_of_pos hr,abs_mul,abs_of_nonneg (w_nonneg r)]
  have hb : |p.eval (q r)| ≤ max B 1 :=
    (hB ⟨q r,q_mem r,rfl⟩).trans (le_max_left _ _)
  calc
    _ ≤ r*(max B 1*w r) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb (w_nonneg r)) hr.le
    _ = _ := by ring

theorem lift_diff_left (N j l : ℕ) (M m : ℝ) (hm : 0 < m) (hlt : m < M) :
    DifferentiableAt ℝ (fun x => lift (tailSeries N j l) x m) M := by
  have hM := hm.trans hlt
  have ht := (tail_hasDerivAt N j l (m/M) (div_pos hm hM)
    ((div_lt_one hM).2 hlt)).differentiableAt
  have ha := ((hasDerivAt_id M).inv hM.ne').pow 2
  have hb := (hasDerivAt_const M m).div (hasDerivAt_id M) hM.ne'
  exact ((ha.const_mul (4*Real.pi)).mul (ht.hasDerivAt.comp M hb)).differentiableAt

theorem lift_diff_right (N j l : ℕ) (M m : ℝ) (hm : 0 < m) (hlt : m < M) :
    DifferentiableAt ℝ (fun x => lift (tailSeries N j l) M x) m := by
  have hM := hm.trans hlt
  have ht := (tail_hasDerivAt N j l (m/M) (div_pos hm hM)
    ((div_lt_one hM).2 hlt)).differentiableAt
  have ha := (hasDerivAt_id m).div_const M
  exact ((ht.hasDerivAt.comp m ha).const_mul ((4*Real.pi)*(M⁻¹)^2)).differentiableAt

inductive Expr where
  | atom (p₁ p₂ : ℝ[X]) (j l : ℕ)
  | add (a b : Expr)

def evalExpr (N : ℕ) : Expr → ℝ → ℝ → ℝ
  | .atom p₁ p₂ j l => fun M m => u p₁ M*u p₂ m*lift (tailSeries N j l) M m
  | .add a b => fun M m => evalExpr N a M m+evalExpr N b M m

def diffL : Expr → Expr
  | .atom p₁ p₂ j l => .add (.atom (step p₁) p₂ j l) (.atom p₁ p₂ (j+1) l)
  | .add a b => .add (diffL a) (diffL b)

def diffR : Expr → Expr
  | .atom p₁ p₂ j l => .add (.atom p₁ (step p₂) j l) (.atom p₁ p₂ j (l+1))
  | .add a b => .add (diffR a) (diffR b)

theorem eval_diff_left (N : ℕ) (e : Expr) (M m : ℝ) (hm : 0 < m) (hlt : m < M) :
    DifferentiableAt ℝ (fun x => evalExpr N e x m) M := by
  induction e with
  | atom p₁ p₂ j l =>
    exact ((u_diff p₁ M).mul_const (u p₂ m)).mul (lift_diff_left N j l M m hm hlt)
  | add a b ha hb => exact ha.add hb

theorem eval_diff_right (N : ℕ) (e : Expr) (M m : ℝ) (hm : 0 < m) (hlt : m < M) :
    DifferentiableAt ℝ (fun x => evalExpr N e M x) m := by
  induction e with
  | atom p₁ p₂ j l =>
    exact ((u_diff p₂ m).const_mul (u p₁ M)).mul (lift_diff_right N j l M m hm hlt)
  | add a b ha hb => exact ha.add hb

theorem eval_leftEuler (N : ℕ) (e : Expr) :
    agree (leftEuler (evalExpr N e)) (evalExpr N (diffL e)) := by
  induction e with
  | atom p₁ p₂ j l =>
    intro M m hm hlt
    let T := lift (tailSeries N j l)
    have hu := (u_diff p₁ M).hasDerivAt.mul_const (u p₂ m)
    have ht := (lift_diff_left N j l M m hm hlt).hasDerivAt
    have h := hu.mul ht
    change HasDerivAt (fun x => evalExpr N (.atom p₁ p₂ j l) x m)
      (deriv (u p₁) M*u p₂ m*T M m+
        u p₁ M*u p₂ m*deriv (fun x => T x m) M) M at h
    have hT := leftEuler_tail N j l M m hm hlt
    change M*deriv (fun x => T x m) M = lift (tailSeries N (j+1) l) M m at hT
    unfold leftEuler
    rw [h.deriv]
    simp only [diffL,evalExpr]
    calc
      _ = (M*deriv (u p₁) M)*u p₂ m*T M m+
          u p₁ M*u p₂ m*(M*deriv (fun x => T x m) M) := by ring
      _ = _ := by rw [u_euler,hT]
  | add a b ha hb =>
    intro M m hm hlt
    have h := (eval_diff_left N a M m hm hlt).hasDerivAt.add
      (eval_diff_left N b M m hm hlt).hasDerivAt
    change HasDerivAt (fun x => evalExpr N (.add a b) x m)
      (deriv (fun x => evalExpr N a x m) M+
       deriv (fun x => evalExpr N b x m) M) M at h
    unfold leftEuler
    rw [h.deriv,mul_add]
    exact congrArg₂ (·+·) (ha M m hm hlt) (hb M m hm hlt)

theorem eval_rightEuler (N : ℕ) (e : Expr) :
    agree (rightEuler (evalExpr N e)) (evalExpr N (diffR e)) := by
  induction e with
  | atom p₁ p₂ j l =>
    intro M m hm hlt
    let T := lift (tailSeries N j l)
    have hu := (u_diff p₂ m).hasDerivAt.const_mul (u p₁ M)
    have ht := (lift_diff_right N j l M m hm hlt).hasDerivAt
    have h := hu.mul ht
    change HasDerivAt (fun x => evalExpr N (.atom p₁ p₂ j l) M x)
      (u p₁ M*deriv (u p₂) m*T M m+
        u p₁ M*u p₂ m*deriv (fun x => T M x) m) m at h
    have hT := rightEuler_tail N j l M m hm hlt
    change m*deriv (fun x => T M x) m = lift (tailSeries N j (l+1)) M m at hT
    unfold rightEuler
    rw [h.deriv]
    simp only [diffR,evalExpr]
    calc
      _ = u p₁ M*(m*deriv (u p₂) m)*T M m+
          u p₁ M*u p₂ m*(m*deriv (fun x => T M x) m) := by ring
      _ = _ := by rw [u_euler,hT]
  | add a b ha hb =>
    intro M m hm hlt
    have h := (eval_diff_right N a M m hm hlt).hasDerivAt.add
      (eval_diff_right N b M m hm hlt).hasDerivAt
    change HasDerivAt (fun x => evalExpr N (.add a b) M x)
      (deriv (fun x => evalExpr N a M x) m+
       deriv (fun x => evalExpr N b M x) m) m at h
    unfold rightEuler
    rw [h.deriv,mul_add]
    exact congrArg₂ (·+·) (ha M m hm hlt) (hb M m hm hlt)

def envelope (N : ℕ) (M m : ℝ) : ℝ :=
  (M*w M)*(m*w m)*(M⁻¹)^2*(m/M)^(2*N+2)

theorem envelope_nonneg (N : ℕ) (M m : ℝ) (hm : 0 < m) (hlt : m < M) :
    0 ≤ envelope N M m := by
  unfold envelope
  have hM := hm.trans hlt
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hM.le (w_nonneg M))
      (mul_nonneg hm.le (w_nonneg m))) (sq_nonneg _))
    (pow_nonneg (div_nonneg hm.le hM.le) _)

theorem eval_bound (N : ℕ) (e : Expr) :
    ∃ C : ℝ, 0 < C ∧ ∀ M m : ℝ, 0 < m → m < M → m/M ≤ 1/2 →
      |evalExpr N e M m| ≤ C*envelope N M m := by
  induction e with
  | atom p₁ p₂ j l =>
    obtain ⟨A,hA,ha⟩ := u_bound p₁
    obtain ⟨B,hB,hb⟩ := u_bound p₂
    obtain ⟨C,hC,hc⟩ := shiftedEulerTail_bound N j l (1/2) (by norm_num) (by norm_num)
    refine ⟨A*B*(4*Real.pi*C),by positivity,?_⟩
    intro M m hm hlt hz
    have hM := hm.trans hlt
    have hL : |lift (tailSeries N j l) M m| ≤
        (4*Real.pi)*(M⁻¹)^2*(C*(m/M)^(2*N+2)) := by
      unfold lift
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi*(M⁻¹)^2)]
      exact mul_le_mul_of_nonneg_left (hc (m/M) (div_nonneg hm.le hM.le) hz).2
        (by positivity)
    simp only [evalExpr,abs_mul]
    calc
      _ ≤ (A*(M*w M))*(B*(m*w m))*
          ((4*Real.pi)*(M⁻¹)^2*(C*(m/M)^(2*N+2))) :=
        mul_le_mul (mul_le_mul (ha M hM) (hb m hm) (abs_nonneg _) 
          (mul_nonneg hA.le (mul_nonneg hM.le (w_nonneg M))))
          hL (abs_nonneg _) (mul_nonneg
            (mul_nonneg hA.le (mul_nonneg hM.le (w_nonneg M)))
            (mul_nonneg hB.le (mul_nonneg hm.le (w_nonneg m))))
      _ = _ := by unfold envelope; ring
  | add a b ha hb =>
    obtain ⟨A,hA,ha'⟩ := ha
    obtain ⟨B,hB,hb'⟩ := hb
    refine ⟨A+B,by positivity,?_⟩
    intro M m hm hlt hz
    simp only [evalExpr]
    calc
      _ ≤ |evalExpr N a M m|+|evalExpr N b M m| := abs_add_le _ _
      _ ≤ A*envelope N M m+B*envelope N M m :=
        add_le_add (ha' M m hm hlt hz) (hb' M m hm hlt hz)
      _ = _ := by ring

theorem iterR_repr (N l : ℕ) (f : ℝ → ℝ → ℝ) (e : Expr)
    (h : agree f (evalExpr N e)) :
    ∃ e', agree (iterR l f) (evalExpr N e') := by
  induction l with
  | zero => exact ⟨e,h⟩
  | succ l ih =>
    obtain ⟨e',he⟩ := ih
    refine ⟨diffR e',?_⟩
    intro M m hm hlt
    exact (rightEuler_congr he M m hm hlt).trans (eval_rightEuler N e' M m hm hlt)

theorem iterL_repr (N j : ℕ) (f : ℝ → ℝ → ℝ) (e : Expr)
    (h : agree f (evalExpr N e)) :
    ∃ e', agree (iterL j f) (evalExpr N e') := by
  induction j with
  | zero => exact ⟨e,h⟩
  | succ j ih =>
    obtain ⟨e',he⟩ := ih
    refine ⟨diffL e',?_⟩
    intro M m hm hlt
    exact (leftEuler_congr he M m hm hlt).trans (eval_leftEuler N e' M m hm hlt)

theorem actual_weighted_tail_bound (N j l : ℕ) (e : Expr) (f : ℝ → ℝ → ℝ)
    (h : agree f (evalExpr N e)) :
    ∃ C : ℝ, 0 < C ∧ ∀ M m : ℝ, 0 < m → m < M → m/M ≤ 1/2 →
      |iterL j (iterR l f) M m| ≤ C*envelope N M m := by
  obtain ⟨a,ha⟩ := iterR_repr N l f e h
  obtain ⟨b,hb⟩ := iterL_repr N j (iterR l f) a ha
  obtain ⟨C,hC,hbound⟩ := eval_bound N b
  refine ⟨C,hC,?_⟩
  intro M m hm hlt hz
  rw [hb M m hm hlt]
  exact hbound M m hm hlt hz

#print axioms u_euler
#print axioms eval_leftEuler
#print axioms eval_rightEuler
#print axioms eval_bound
#print axioms actual_weighted_tail_bound
end HBL.V7.KernelEuler
