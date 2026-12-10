module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-! Two actual integrations of the finite real power-log rows on the positive
half-line. The exceptional first-order exponent -1 is treated at each pass. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace HBL.V7.Item28

abbrev Row := ℝ → ℝ

def mon (a : ℝ) (l : ℕ) (x : ℝ) : ℝ := x ^ a * Real.log x ^ l

inductive PL (a : ℝ) : Row → Prop where
  | atom (l : ℕ) : PL a (mon a l)
  | add {f g : Row} (hf : PL a f) (hg : PL a g) : PL a (fun x => f x + g x)
  | scale (c : ℝ) {f : Row} (hf : PL a f) : PL a (fun x => c * f x)

theorem PL.smooth {a : ℝ} {f : Row} (hf : PL a f) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 f x := by
  induction hf with
  | atom k =>
    exact (Real.contDiffAt_rpow_const_of_ne hx.ne').mul
      ((Real.contDiffAt_log.2 hx.ne').pow k)
  | add _ _ ih jh => exact ih.add jh
  | scale _ _ ih => exact contDiffAt_const.mul ih

theorem mon_deriv (a : ℝ) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mon (a+1) l)
      ((a+1)*mon a l x + l * mon a (l-1) x) x := by
  have hd := (Real.hasDerivAt_rpow_const (p := a+1) (Or.inl hx.ne')).mul
    ((Real.hasDerivAt_log hx.ne').pow l)
  unfold mon
  convert hd using 1
  rw [add_sub_cancel_right, Real.rpow_add_one hx.ne', Pi.pow_apply]
  field_simp

theorem primitive_atom (a : ℝ) (l : ℕ) :
    ∃ g : Row, PL (a+1) g ∧ ∀ x : ℝ, 0 < x → HasDerivAt g (mon a l x) x := by
  by_cases ha : a+1 = 0
  · refine ⟨_, .scale ((l+1:ℝ)⁻¹) (.atom (l+1)), ?_⟩
    intro x hx
    convert (mon_deriv a (l+1) hx).const_mul ((l+1:ℝ)⁻¹) using 1
    rw [ha,zero_mul,zero_add,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
  induction l with
  | zero =>
    refine ⟨_, .scale (a+1)⁻¹ (.atom 0), ?_⟩
    intro x hx
    convert (mon_deriv a 0 hx).const_mul ((a+1)⁻¹) using 1
    simp only [Nat.cast_zero,zero_mul,add_zero]
    field_simp
  | succ l ih =>
    obtain ⟨g,hg,hd⟩ := ih
    refine ⟨_, .scale (a+1)⁻¹ (.add (.atom (l+1)) (.scale (-(l+1:ℝ)) hg)), ?_⟩
    intro x hx
    convert ((mon_deriv a (l+1) hx).add
      ((hd x hx).const_mul (-(l+1:ℝ)))).const_mul (a+1)⁻¹ using 1
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

theorem PL.primitive {a : ℝ} {f : Row} (hf : PL a f) :
    ∃ g : Row, PL (a+1) g ∧ ∀ x : ℝ, 0 < x → HasDerivAt g (f x) x := by
  induction hf with
  | atom l => exact primitive_atom a l
  | add _ _ ih jh =>
    obtain ⟨g,hg,hd⟩ := ih
    obtain ⟨k,hk,he⟩ := jh
    exact ⟨_, .add hg hk, fun x hx => (hd x hx).add (he x hx)⟩
  | scale c _ ih =>
    obtain ⟨g,hg,hd⟩ := ih
    exact ⟨_, .scale c hg, fun x hx => (hd x hx).const_mul c⟩

theorem PL.free {a : ℝ} {f : Row} (hf : PL a f) :
    ∃ P : Row, PL (a+2) P ∧ ∀ x : ℝ, 0 < x → -deriv (deriv P) x = f x := by
  obtain ⟨g,hg,hd⟩ := (hf.scale (-1)).primitive
  obtain ⟨P,hP,hD⟩ := hg.primitive
  rw [show a+1+1=a+2 by ring] at hP
  refine ⟨P,hP,?_⟩
  intro x hx
  have he : deriv P =ᶠ[𝓝 x] g := by
    filter_upwards [lt_mem_nhds hx] with t ht using (hD t ht).deriv
  rw [he.deriv_eq,(hd x hx).deriv]
  ring

#print axioms PL.smooth
#print axioms PL.free
end HBL.V7.Item28
