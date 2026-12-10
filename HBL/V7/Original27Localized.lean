module
public import HBL.V7.Original27Resonance
import all HBL.V7.Original27Resonance
import all HBL.V7.Original22Frobenius

public section
noncomputable section
open Set Filter Complex HBL.V7.Original22
open scoped Topology
namespace HBL.V7.Original27

/-- Scalar cutoffs are viewed as complex-valued on the real half-line.
Only two ordinary derivatives are needed for localization. -/
def Twice (f : ℝ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (deriv f) y

def comm (ζ P : ℝ → ℂ) (y : ℝ) :=
  2 * deriv ζ y * deriv P y +
    (deriv (deriv ζ) y + (2 / (y:ℂ) + I/2 * (y:ℂ)) * deriv ζ y) * P y

def corrected (γ : ℝ) (q : ℂ) (G ζ P : ℝ → ℂ) (y : ℝ) :=
  G y - ζ y * radialOp γ q P y - comm ζ P y

/-- The coefficient of the first-order term in the commutator includes
the self-similar drift. All derivatives are actual real derivatives. -/
theorem local_product (γ : ℝ) (q : ℂ) {ζ P : ℝ → ℂ} (hz : Twice ζ) (hp : Twice P) :
    Twice (fun y => ζ y * P y) ∧
    ∀ y : ℝ, 0 < y → radialOp γ q (fun x => ζ x * P x) y =
      ζ y * radialOp γ q P y + comm ζ P y := by
  have h (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun x => ζ x * P x) (deriv ζ y * P y + ζ y * deriv P y) y :=
    (hz y hy).1.hasDerivAt.mul (hp y hy).1.hasDerivAt
  have h' (y : ℝ) (hy : 0 < y) :
      HasDerivAt (deriv (fun x => ζ x * P x))
        ((deriv (deriv ζ) y * P y + deriv ζ y * deriv P y) +
          (deriv ζ y * deriv P y + ζ y * deriv (deriv P) y)) y := by
    apply (((hz y hy).2.hasDerivAt.mul (hp y hy).1.hasDerivAt).add
      ((hz y hy).1.hasDerivAt.mul (hp y hy).2.hasDerivAt)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with x hx
    exact (h x hx).deriv
  refine ⟨fun y hy => ⟨(h y hy).differentiableAt, (h' y hy).differentiableAt⟩, ?_⟩
  intro y hy
  rw [radialOp,(h' y hy).deriv,(h y hy).deriv,radialOp,comm]
  ring

theorem corrected_eq (γ : ℝ) (q : ℂ) (G : ℝ → ℂ) {ζ P : ℝ → ℂ}
    (hz : Twice ζ) (hp : Twice P) {y : ℝ} (hy : 0 < y) :
    corrected γ q G ζ P y = G y - radialOp γ q (fun x => ζ x * P x) y := by
  rw [corrected, (local_product γ q hz hp).2 y hy, sub_add_eq_sub_sub]

theorem corrected_near (γ : ℝ) (q : ℂ) (G : ℝ → ℂ) {ζ P : ℝ → ℂ}
    (hz : Twice ζ) (hp : Twice P) {y : ℝ} (hy : 0 < y)
    (hone : ζ =ᶠ[𝓝 y] fun _ => 1) :
    corrected γ q G ζ P y = G y - radialOp γ q P y := by
  have he : (fun x => ζ x * P x) =ᶠ[𝓝 y] P := by
    filter_upwards [hone] with x hx
    rw [hx, one_mul]
  rw [corrected_eq γ q G hz hp hy]
  congr 1
  unfold radialOp
  rw [he.deriv.deriv.eq_of_nhds, he.deriv.eq_of_nhds]
  dsimp only
  rw [he.eq_of_nhds]

theorem corrected_far (γ : ℝ) (q : ℂ) (G : ℝ → ℂ) {ζ P : ℝ → ℂ}
    (hz : Twice ζ) (hp : Twice P) {y : ℝ} (hy : 0 < y)
    (hzero : ζ =ᶠ[𝓝 y] fun _ => 0) :
    corrected γ q G ζ P y = G y := by
  have he : (fun x => ζ x * P x) =ᶠ[𝓝 y] fun _ => (0:ℂ) := by
    filter_upwards [hzero] with x hx
    rw [hx, zero_mul]
  rw [corrected_eq γ q G hz hp hy, radialOp, he.deriv.deriv.eq_of_nhds,
    he.deriv.eq_of_nhds, he.eq_of_nhds]
  simp

theorem reassemble (γ : ℝ) (q : ℂ) (G : ℝ → ℂ) {ζ P U : ℝ → ℂ}
    (hz : Twice ζ) (hp : Twice P) (hu : Solves γ q U (corrected γ q G ζ P)) :
    Solves γ q (fun x => ζ x * P x + U x) G := by
  let F (x : ℝ) := ζ x * P x
  have hF : Twice F := (local_product γ q hz hp).1
  intro y hy
  obtain ⟨a,b⟩ := hF y hy
  obtain ⟨u,v,w⟩ := hu y hy
  have h : HasDerivAt (fun x => F x + U x) (deriv F y + deriv U y) y :=
    a.hasDerivAt.add u.hasDerivAt
  have h' : HasDerivAt (deriv (fun x => F x + U x))
      (deriv (deriv F) y + deriv (deriv U) y) y := by
    apply (b.hasDerivAt.add v.hasDerivAt).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with x hx
    exact ((hF x hx).1.hasDerivAt.add (hu x hx).1.hasDerivAt).deriv
  refine ⟨h.differentiableAt,h'.differentiableAt,?_⟩
  rw [corrected_eq γ q G hz hp hy] at w
  change radialOp γ q U y = G y - radialOp γ q F y at w
  change radialOp γ q (fun x => F x + U x) y = G y
  rw [radialOp,h'.deriv,h.deriv]
  unfold radialOp at w
  linear_combination w


/-- From the finite Frobenius subtraction to the actual corrected source
in item 29. The power indices may include resonances. A right inverse on
the corrected source, if available, reassembles without modifying the
far end. This does not assume or assert the existence of that inverse. -/
theorem localized_subtraction (γ : ℝ) (q : ℂ) {ι : Type*} (s : Finset ι)
    (a σ : ι → ℂ) (l : ι → ℕ) (G G_reg ζ : ℝ → ℂ) (r : ℝ) (hr : 0 < r)
    (hz : Twice ζ)
    (hone : ∀ y : ℝ, 0 < y → y < r → ζ y = 1)
    (hzero : ∀ y : ℝ, 2 ≤ y → ζ y = 0)
    (hnear : ∀ y : ℝ, 0 < y → y < r →
      G y = (∑ i ∈ s, a i * ((y:ℂ)^(σ i) * (Real.log y : ℂ)^(l i))) + G_reg y) :
    ∃ P : ℝ → ℂ, Twice P ∧ Twice (fun y => ζ y * P y) ∧
      (∀ y : ℝ, 0 < y → radialOp γ q P y =
        ∑ i ∈ s, a i * ((y:ℂ)^(σ i) * (Real.log y : ℂ)^(l i))) ∧
      (∀ y : ℝ, 0 < y →
        radialOp γ q (fun x => ζ x * P x) y = ζ y * radialOp γ q P y + comm ζ P y ∧
        corrected γ q G ζ P y = G y - radialOp γ q (fun x => ζ x * P x) y) ∧
      (∀ y : ℝ, 0 < y → y < r → corrected γ q G ζ P y = G_reg y) ∧
      (∀ y : ℝ, 2 < y → corrected γ q G ζ P y = G y) ∧
      (∀ U : ℝ → ℂ, Solves γ q U (corrected γ q G ζ P) →
        Solves γ q (fun x => ζ x * P x + U x) G ∧
        ∀ y : ℝ, 2 ≤ y → ζ y * P y + U y = U y) ∧
      (corrected γ q G ζ P =ᶠ[𝓝[>] (0:ℝ)] G_reg) := by
  obtain ⟨P,h⟩ := finite_subtraction γ q s a σ l
  have hp : Twice P := fun y hy => ⟨(h y hy).1,(h y hy).2.1⟩
  obtain ⟨hm,hc⟩ := local_product γ q hz hp
  have hi (y : ℝ) (hy : 0 < y) (hyr : y < r) : corrected γ q G ζ P y = G_reg y := by
    have he : ζ =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hy, gt_mem_nhds hyr] with x hx hxr
      exact hone x hx hxr
    rw [corrected_near γ q G hz hp hy he, hnear y hy hyr, (h y hy).2.2, add_sub_cancel_left]
  refine ⟨P,hp,hm,fun y hy => (h y hy).2.2,
    fun y hy => ⟨hc y hy,corrected_eq γ q G hz hp hy⟩,hi,?_,?_,?_⟩
  · intro y hy
    apply corrected_far γ q G hz hp (by linarith : 0 < y)
    filter_upwards [lt_mem_nhds hy] with t ht
    exact hzero t ht.le
  · intro U hu
    refine ⟨reassemble γ q G hz hp hu, ?_⟩
    intro y hy
    rw [hzero y hy,zero_mul,zero_add]
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with y hy hyr
    exact hi y hy hyr

#print axioms HBL.V7.Original27.local_product
#print axioms HBL.V7.Original27.localized_subtraction
end HBL.V7.Original27


