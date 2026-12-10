module
public import HBL.V7.Original27PowerLog
import all HBL.V7.Original27PowerLog
import all HBL.V7.Original27Bounds
import all HBL.V7.Original22Frobenius

public section
noncomputable section
open Set Filter Complex HBL.V7.Original22
open scoped Topology
namespace HBL.V7.Original27

/-- Local particular inversion on the open positive half-line. No outgoing
or decay condition is asserted at infinity. -/
def Solves (γ : ℝ) (q : ℂ) (F G : ℝ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ (deriv F) y ∧
    radialOp γ q F y = G y

def InRange (γ : ℝ) (q : ℂ) (G : ℝ → ℂ) := ∃ F, Solves γ q F G

def mon (m : ℂ) (l : ℕ) (y : ℝ) := (y:ℂ)^m * (Real.log y : ℂ)^l

variable {γ : ℝ} {q : ℂ} {f g : ℝ → ℂ}

theorem InRange.add (hf : InRange γ q f) (hg : InRange γ q g) :
    InRange γ q (fun y => f y + g y) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  refine ⟨fun y => F y + G y, ?_⟩
  intro y hy
  obtain ⟨a,b,c⟩ := hF y hy
  obtain ⟨u,v,w⟩ := hG y hy
  have h := a.hasDerivAt.add u.hasDerivAt
  have h' : HasDerivAt (deriv (fun y => F y + G y))
      (deriv (deriv F) y + deriv (deriv G) y) y := by
    apply (b.hasDerivAt.add v.hasDerivAt).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with x hx
    exact ((hF x hx).1.hasDerivAt.add (hG x hx).1.hasDerivAt).deriv
  refine ⟨h.differentiableAt,h'.differentiableAt,?_⟩
  change HasDerivAt (fun y => F y + G y) _ _ at h
  dsimp only
  rw [← c, ← w, radialOp, h'.deriv, h.deriv, radialOp, radialOp]
  ring

theorem InRange.scale (a : ℂ) (hf : InRange γ q f) :
    InRange γ q (fun y => a * f y) := by
  obtain ⟨F,hF⟩ := hf
  refine ⟨fun y => a * F y, ?_⟩
  intro y hy
  obtain ⟨u,v,w⟩ := hF y hy
  have h := u.hasDerivAt.const_mul a
  have h' : HasDerivAt (deriv (fun y => a * F y)) (a * deriv (deriv F) y) y := by
    apply (v.hasDerivAt.const_mul a).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with x hx
    exact ((hF x hx).1.hasDerivAt.const_mul a).deriv
  refine ⟨h.differentiableAt,h'.differentiableAt,?_⟩
  dsimp only
  rw [← w, radialOp, h'.deriv, h.deriv, radialOp]
  ring

theorem InRange.congr (hf : InRange γ q f) (h : ∀ y : ℝ, 0 < y → f y = g y) :
    InRange γ q g := by
  obtain ⟨F,hF⟩ := hf
  exact ⟨F,fun y hy => ⟨(hF y hy).1,(hF y hy).2.1,(hF y hy).2.2.trans (h y hy)⟩⟩

theorem InRange.extract {a : ℂ} (ha : a ≠ 0)
    (hf : InRange γ q (fun y => a * f y + g y)) (hg : InRange γ q g) :
    InRange γ q f := by
  apply ((hf.add (hg.scale (-1))).scale a⁻¹).congr
  intro y _
  field_simp
  ring

theorem mon_deriv (m : ℂ) (l : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (mon m l) ((m * mon m l y + l * mon m (l-1) y)/y) y := by
  have hn : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hlog := (Real.hasDerivAt_log hy.ne').ofReal_comp
  apply HasDerivAt.congr_of_eventuallyEq (f := fun x : ℝ =>
    Complex.exp (Real.log x * m) * (Real.log x : ℂ)^l) ?_
  · filter_upwards [lt_mem_nhds hy] with x hx
    rw [mon, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]
  · convert ((hlog.mul_const m).cexp).mul (hlog.pow l) using 1
    simp only [mon, Complex.cpow_def_of_ne_zero hn, ← ofReal_log hy.le, ofReal_inv, Pi.pow_apply]
    ring

def monoTriple (m : ℂ) (l : ℕ) : Triple :=
  ⟨fun _ => mon m l,
    fun _ y => m * mon m l y + l * mon m (l-1) y,
    fun _ y => m * (m * mon m l y + l * mon m (l-1) y) +
      l * (m * mon m (l-1) y + (↑(l-1:ℕ):ℂ) * mon m (l-1-1) y)⟩

theorem mono_ok (m : ℂ) (l : ℕ) : OK (monoTriple m l) := by
  intro _ _ y hy
  refine ⟨mon_deriv m l hy, ?_⟩
  unfold monoTriple
  dsimp only
  convert ((mon_deriv m l hy).const_mul m).add ((mon_deriv m (l-1) hy).const_mul (l:ℂ)) using 1
  ring

theorem split (γ : ℝ) (q σ : ℂ) (l : ℕ) :
    InRange γ q (fun y =>
      ((σ+2)*(σ+3)) * mon σ l y +
      (((2*σ+5)*l) * mon σ (l-1) y +
       ((l:ℂ)*(↑(l-1:ℕ):ℂ)) * mon σ (l-1-1) y +
       (γ + I*((σ+2)/2+1/4-q)) * mon (σ+2) l y +
       (I/2*l) * mon (σ+2) (l-1) y)) := by
  have hzero : Nonres 0 := by
    intro n
    exact_mod_cast (show (0+2+n : ℕ) ≠ 0 by omega)
  refine ⟨(monoTriple (σ+2) l).f 0, ?_⟩
  intro y hy
  obtain ⟨u,v,w⟩ := op_radial γ q (mono_ok (σ+2) l) hzero hy
  refine ⟨u,v,w.trans ?_⟩
  have hn := ofReal_ne_zero.mpr hy.ne'
  simp only [op, monoTriple, mon, Complex.cpow_add _ _ hn]
  norm_num
  field_simp
  ring


theorem range_zero (γ : ℝ) (q : ℂ) : InRange γ q (fun _ => 0) := by
  apply ((split γ q 0 0).scale 0).congr
  intro y _
  exact zero_mul _

theorem peel {σ : ℂ} (H : ∀ k, InRange γ q (mon (σ+2) k)) (l : ℕ) :
    InRange γ q (mon σ l) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    have prev (a : ℂ) (k : ℕ) (hk : a ≠ 0 → k < l) :
        InRange γ q (fun y => a * mon σ k y) := by
      by_cases ha : a = 0
      · simp only [ha, zero_mul]
        exact range_zero γ q
      exact (ih k (hk ha)).scale a
    by_cases ha : (σ+2)*(σ+3) = 0
    · have hb : 2*σ+5 ≠ 0 := by
        rcases mul_eq_zero.mp ha with h|h
        · rw [show σ = -2 by linear_combination h]
          norm_num
        · rw [show σ = -3 by linear_combination h]
          norm_num
      have hc : ((l+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show l+1 ≠ 0 by omega)
      have ht := split γ q σ (l+1)
      simp only [ha, zero_mul, zero_add, Nat.add_sub_cancel] at ht
      apply InRange.extract (mul_ne_zero hb hc)
      · simpa only [add_assoc] using ht
      · apply InRange.add
        · apply prev
          intro hn
          cases l with
          | zero => simp at hn
          | succ l => omega
        · exact ((H _).scale _).add ((H _).scale _)
    · apply InRange.extract ha (split γ q σ l)
      apply InRange.add
      · apply InRange.add
        · apply InRange.add
          · apply prev
            intro hn
            cases l with
            | zero => simp at hn
            | succ l => omega
          · apply prev
            intro hn
            cases l with
            | zero => simp at hn
            | succ l => omega
        · exact (H _).scale _
      · exact (H _).scale _

theorem all_powers (γ : ℝ) (q σ : ℂ) (l : ℕ) : InRange γ q (mon σ l) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (-σ.re)
  have h : ∀ m : ℕ, ∀ z : ℂ, -z.re < m → ∀ j : ℕ, InRange γ q (mon z j) := by
    intro m
    induction m with
    | zero =>
      intro z hz j
      have hres : Nonres z := by
        intro n he
        have e := congrArg Complex.re he
        norm_num at e
        norm_num at hz
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨logSol γ q j z, fun _ hy => (log_solution γ q j hres hy).2⟩
    | succ m ih =>
      intro z hz j
      apply peel _ j
      apply ih
      push_cast at hz
      norm_num
      linarith
  exact h N σ hN l

/-- Handles the entire finite zero-end source used in the subtraction
step of item 29. Resonances require one extra logarithm in the finite
recursion. This theorem does not supply the outgoing normalization. -/
theorem finite_subtraction (γ : ℝ) (q : ℂ) {ι : Type*} (s : Finset ι)
    (a σ : ι → ℂ) (l : ι → ℕ) :
    ∃ F : ℝ → ℂ, ∀ y : ℝ, 0 < y →
      DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ (deriv F) y ∧
      radialOp γ q F y = ∑ i ∈ s, a i * ((y:ℂ)^(σ i) * (Real.log y : ℂ)^(l i)) := by
  classical
  change InRange γ q (fun y => ∑ i ∈ s, a i * mon (σ i) (l i) y)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact range_zero γ q
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((all_powers γ q (σ i) (l i)).scale (a i)).add ih

#print axioms HBL.V7.Original27.finite_subtraction
end HBL.V7.Original27


