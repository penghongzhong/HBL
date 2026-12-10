module
public import HBL.V7.Original49Coupling

/-! Construct a coupled inverse on the prescribed source class. Uniqueness is
for the normalized integral equation. The exact same map supplies item 50. -/
@[expose] public section
noncomputable section
open scoped Classical
namespace HBL.V7.Item49.Model
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S m μ e C b B : ℝ}
  (A : Model X E S m μ e C b) {f g : ℝ → E}
variable [CompleteSpace X]

def solve (f : ℝ → E) : X :=
  if h : A.admissible f then ContractingWith.fixedPoint _ (A.contracts h) else 0

def L (x : X) (s : ℝ) := A.L₀ x s - A.P s (A.ev s x)
def Normalized (f : ℝ → E) (x : X) :=
  ∀ s ≥ S, A.ev s x = A.toSplit.D (A.rhs f x) s

theorem fixed (hf : A.admissible f) : A.step f hf (A.solve f) = A.solve f := by
  rw [solve,dite_eq_left hf]
  exact (A.contracts hf).fixedPoint_isFixedPt

theorem equation (hf : A.admissible f) :
    A.Normalized f (A.solve f) ∧ ∀ s ≥ S, A.L (A.solve f) s = f s := by
  have hx (s : ℝ) (hs : S ≤ s) := A.step_spec hf (A.solve f) s hs
  constructor
  · intro s hs
    have h := (hx s hs).1
    rwa [A.fixed hf] at h
  intro s hs
  have h := (hx s hs).2
  rw [A.fixed hf] at h
  rw [L,h,rhs,add_sub_cancel_right]

theorem unique (hf : A.admissible f) {x : X} (h : A.Normalized f x) : x = A.solve f := by
  rw [solve,dite_eq_left hf]
  apply (A.contracts hf).fixedPoint_unique
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply A.lower _ 0 le_rfl
  intro s hs
  rw [map_sub,(A.step_spec hf x s hs).1,h s hs,sub_self,norm_zero,mul_zero]

theorem estimate (hf : A.admissible f) (hb : 0 ≤ B) (h : Bound S m f B) :
    ‖A.solve f‖ ≤ 2*gain m μ C*B := by
  have h0 : ‖A.step f hf 0‖ ≤ gain m μ C*B := by
    apply A.lower _ _ (mul_nonneg A.gain_nonneg hb)
    intro s hs
    have hzero : A.rhs f 0 = f := by funext t; simp [rhs]
    rw [(A.step_spec hf 0 s hs).1,hzero]
    exact (A.toSplit.diagonal (A.meas _ hf) hb h hs).2.2
  have hl := A.step_diff hf hf le_rfl
    (show Bound S m (f-f) 0 from fun _ _ => by simp) (A.solve f) 0
  rw [A.fixed hf,sub_zero,mul_zero,zero_add] at hl
  linarith only [norm_sub_norm_le (A.solve f) (A.step f hf 0),hl,h0]

theorem difference (hf : A.admissible f) (hg : A.admissible g) (hb : 0 ≤ B)
    (h : Bound S m (f-g) B) :
    ‖A.solve f-A.solve g‖ ≤ 2*gain m μ C*B := by
  have hl := A.step_diff hf hg hb h (A.solve f) (A.solve g)
  rw [A.fixed hf,A.fixed hg] at hl
  linarith only [hl]

theorem original49_corrected (hf : A.admissible f) (hb : 0 ≤ B) (h : Bound S m f B) :
    (∃! x, A.Normalized f x) ∧ A.Normalized f (A.solve f) ∧
    (∀ s ≥ S, A.L (A.solve f) s = f s) ∧ ‖A.solve f‖ ≤ 4*C/(m-μ)*B := by
  obtain ⟨h₁,h₂⟩ := A.equation hf
  exact ⟨⟨A.solve f,h₁,fun _ hx => A.unique hf hx⟩,h₁,h₂,(A.estimate hf hb h).trans_eq
    (by unfold gain;ring)⟩

def toGreen : Item50.Green X E S m (2*gain m μ C) where
  ev := A.ev
  bound := A.upper
  admissible := A.admissible
  G := A.solve
  L := A.L
  right := fun _ hf => (A.equation hf).2
  estimate := fun _ hf _ hb h => A.estimate hf hb h
  difference := fun _ _ hf hg _ hb h => A.difference hf hg hb h

#print axioms fixed
#print axioms equation
#print axioms unique
#print axioms estimate
#print axioms difference
#print axioms original49_corrected
#print axioms toGreen
end HBL.V7.Item49.Model
