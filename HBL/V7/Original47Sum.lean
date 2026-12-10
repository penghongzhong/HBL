module
public import HBL.V7.Original47PhysicalReturn
import all HBL.V7.Original35Corrected

/-! Finite transients can carry distinct, even nonconvergent, scalar phases.
The endpoint field is measured in exactly the radial energies of item 35. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item47
open Item35 Item40 PhysicalReturn

abbrev Field := ℝ → ℝ → ℂ

def Decays (F : Field) : Prop :=
  (∀ᶠ s in atTop, valid (F s)) ∧ Tendsto (fun s => xNorm (F s)) atTop (𝓝 0)

theorem Decays.add {F G : Field} (hf : Decays F) (hg : Decays G) : Decays (F+G) := by
  have h : ∀ᶠ s in atTop, valid ((F+G) s) ∧ xNorm ((F+G) s) ≤
      2*(xNorm (F s)+xNorm (G s)) := by
    filter_upwards [hf.1,hg.1] with s a b using valid_add a b (fun _ _ => rfl)
  refine ⟨h.mono fun _ ht => ht.1,?_⟩
  have hl := (hf.2.add hg.2).const_mul 2
  rw [add_zero,mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun s => Real.sqrt_nonneg _) (h.mono fun _ ht => ht.2)

theorem decays_sum {ι : Type*} (t : Finset ι) (F : ι → Field)
    (h : ∀ i ∈ t, Decays (F i)) : Decays (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : ∀ m, density 0 m = 0 := by intro m; ext r; simp [density]
    have hv : valid 0 := ⟨by simp,fun m _ => by rw [h0]; exact integrable_zero _ _ _⟩
    refine ⟨Eventually.of_forall fun _ => hv,?_⟩
    simp [xNorm,energy,h0]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem phase {u : ℝ → ℂ} {z : ℂ} (hz : ‖z‖ = 1) (h : valid u) :
    valid (fun r => z*u r) ∧ xNorm (fun r => z*u r) = xNorm u := by
  let v := fun r => z*u r
  have a (r : ℝ) (hr : 0 < r) : HasDerivAt v (z * deriv u r) r :=
    (h.1 r hr).1.hasDerivAt.const_mul z
  have b (r : ℝ) (hr : 0 < r) : HasDerivAt (deriv v) (z * deriv (deriv u) r) r := by
    apply ((h.1 r hr).2.hasDerivAt.const_mul z).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy using (a y hy).deriv
  have e (m : ℕ) : EqOn (density v m) (density u m) (Ioi 0) := by
    intro r hr
    simp only [density,(b r hr).deriv,(a r hr).deriv,norm_mul,hz,one_mul]
  refine ⟨⟨fun r hr => ⟨(a r hr).differentiableAt,(b r hr).differentiableAt⟩,
    fun m hm => (h.2 m hm).congr_fun (e m).symm measurableSet_Ioi⟩,?_⟩
  change xNorm v = xNorm u
  unfold xNorm energy
  rw [setIntegral_congr_fun measurableSet_Ioi (e 1),setIntegral_congr_fun measurableSet_Ioi (e 2)]

def oscillate (z : ℝ → ℂ) (F : Field) (s r : ℝ) := z s * F s r

theorem Decays.oscillate {F : Field} (h : Decays F) {z : ℝ → ℂ} (hz : ∀ s, ‖z s‖ = 1) :
    Decays (Item47.oscillate z F) := by
  refine ⟨h.1.mono fun s hs => (phase (hz s) hs).1,h.2.congr' ?_⟩
  filter_upwards [h.1] with s hs using (phase (hz s) hs).2.symm

theorem back_valid {ν s : ℝ} (hν : 1 < ν) (hs : 1 ≤ s) {f : ℝ → ℂ}
    (hf : valid f) : valid (back ν s f) := by
  have hv : 0 < ν := by linarith
  have hp : 0 < s := by linarith
  have hl : 0 < lam ν s := by unfold lam; positivity
  have hr : Item36.Regular f := ⟨fun r h => (hf.1 r h).1,fun r h => (hf.1 r h).2⟩
  have h := (Item36.dilation_derivs (a := Real.sqrt (lam ν s)) hr hl).1
  exact ⟨fun r h' => ⟨h.d r h',h.dd r h'⟩,(scaling hν hs hf).2.1⟩

inductive Transient (ν : ℝ) : Field → Prop
| inner (ρ μ : ℝ) (a L : ℕ) (χ P : ℝ → ℂ)
    (hχ : ContDiff ℝ 3 χ) (hz : ∀ x : ℝ, 2 < x → χ x = 0)
    (hp : ∃ C : ℝ, 0 < C ∧ SymbolBound P μ L C)
    (h₁ : 0 < ρ - (1/4) * growth μ 1) (h₂ : Original38.exponent ν < ρ - (1/4) * growth μ 2) :
    Transient ν (fun s => back ν s (profile χ P ρ (1/4) a s))
| ss (q : ℝ) (f : ℝ → ℂ) (hq : ν/2 ≤ q) (hf : Item36.Endpoint f) :
    Transient ν (fun s => back ν s (Item36.profile f q ν s))
| phase {F : Field} (z : ℝ → ℂ) (hz : ∀ s, ‖z s‖ = 1) (h : Transient ν F) :
    Transient ν (oscillate z F)

theorem Transient.decays {ν : ℝ} (hν : 1 < ν) {F : Field} (h : Transient ν F) :
    Decays F := by
  induction h with
  | inner ρ μ a L χ P hc hz hp h₁ h₂ =>
    refine ⟨?_,inner_vanishes hν a L χ P hc hz hp h₁ h₂⟩
    obtain ⟨_,_,_,hh⟩ := inner_control χ P ρ μ a L hc hz hp le_rfl one_pos
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    exact back_valid hν hs (hh s hs 0 (by decide)).1
  | ss q f hq hf =>
    refine ⟨?_,transient_vanishes hν hq hf⟩
    obtain ⟨_,_,hh⟩ := Item36.for_filtration hν (show 0 < q by linarith) hf
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    obtain ⟨hv,hi,_⟩ := hh s hs 0 (by decide)
    exact back_valid hν hs (f := Item36.profile f q ν s) ⟨hv,hi⟩
  | phase z hz _ ih => exact ih.oscillate hz

#print axioms decays_sum
#print axioms phase
#print axioms Transient.decays
end HBL.V7.Item47
