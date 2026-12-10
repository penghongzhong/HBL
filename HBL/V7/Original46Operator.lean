module
public import HBL.V7.Original46Tests
public import HBL.V7.Original46Mass

/-! Extract the long-range scalar in the very same real Hilbert space
as the global short-range test. The complement and the derivative require
their own rows, including any exterior or mixed contributions. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace HBL.V7.Item46
open Original38

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]
  {D ν κ θ M H p s : ℝ} {z : Radiation}

abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

structure ShortTest (E Ω : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (D p s : ℝ) (T : Op E) where
  row : Test E Ω D
  a : Ω → ℝ
  meas : AEStronglyMeasurable a row.μ
  bound : ∀ᵐ w ∂row.μ, |a w| ≤ D*s^(-1-p)
  pairing : ∀ x y, ⟪T x,y⟫ = row.form a x y

theorem ShortTest.estimate {T : Op E} (F : ShortTest E Ω D p s T)
    (hD : 0 ≤ D) (hs : 0 < s) : ‖T‖ ≤ D*D*s^(-1-p) :=
  (of_tests F.row (by positivity) hD F.bound F.pairing).trans_eq (by ring)

variable {V : Op E} {K W : ℝ → Op E}

def moving (ν κ : ℝ) (z : Radiation) (V : Op E) (K W : ℝ → Op E) (s : ℝ) :=
  K s - d ν κ z s • V - W s

structure Hessian (E Ω : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (D ν κ p : ℝ) (z : Radiation) (V : Op E) (K W : ℝ → Op E) where
  cost : 0 ≤ D
  gain : 0 < p
  cap : p ≤ 3/(4*ν)
  diff : ∀ s ≥ 256, DifferentiableAt ℝ (moving ν κ z V K W) s
  action : ∀ s ≥ 256, SplitTests E Ω D ν κ p s (z s) (moving ν κ z V K W s)
  change : ∀ s ≥ 256, ShortTest E Ω D p s (s • deriv (moving ν κ z V K W) s)
  linear : ∀ s ≥ 256, ShortTest E Ω D p s (W s)

def size (U W : ℝ → Op E) (s : ℝ) :=
  ‖U s‖ + ‖s • deriv U s‖ + ‖W s‖

theorem Hessian.decay (G : Hessian E Ω D ν κ p z V K W) (F : Exterior z ν θ M H)
    (hν : 1 < ν) (hk : 0 ≤ κ) :
    let U := moving ν κ z V K W
    ∃ C : ℝ, 0 ≤ C ∧ IntegrableOn (fun s : ℝ => C*s^(-1-p)) (Ioi 256) ∧
      ∀ s ≥ 256, K s = d ν κ z s • V + U s + W s ∧
        DifferentiableAt ℝ U s ∧ size U W s ≤ C*s^(-1-p) := by
  intro U
  obtain ⟨C,hC,_,he⟩ := moving_envelope hν F.angle F.nonneg F.finite F.gap F.second 0
    (by decide)
  have hp := G.gain
  have hD := G.cost
  let L := (κ*C+D)*D + D*D + D*D
  refine ⟨L,by unfold L; positivity,
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1-p < -1)
      (by norm_num : (0:ℝ) < 256)).const_mul L,?_⟩
  intro s hs
  have hs' : 0 < s := by linarith
  have h0 := (G.action s hs).estimate hD hk hC (by linarith) G.cap
    (fun r hr => by simpa only [iteratedDeriv_zero] using he s hs r hr)
  have h1 := (G.change s hs).estimate hD hs'
  have hw := (G.linear s hs).estimate hD hs'
  exact ⟨by unfold U moving; abel,G.diff s hs,(add_le_add (add_le_add h0 h1) hw).trans_eq
    (by unfold L; ring)⟩

#print axioms ShortTest.estimate
#print axioms Hessian.decay
end HBL.V7.Item46
