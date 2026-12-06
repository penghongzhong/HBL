import HBL.V7.MultipoleAngularEndpoint
import HBL.V7.MultipoleKernelTerminal
import Mathlib.Tactic

/-!
Uniform derivative-order consolidation and reflection of the actual
kernel remainder.  Constants depend only on the cutoff order and the
upper derivative order, not on either radius.
-/
noncomputable section
open Set
namespace HBL.V7.KernelEuler
open HBL.V7.BubbleEuler HBL.V7.TwoRadius HBL.V7.EulerTail
open HBL.V7.Multipole HBL.Modulation.AffineTail HBL.V7.Spherical

theorem kernelRemainder_zero (N : ℕ) (M : ℝ) :
    kernelRemainder N M 0 = 0 := by
  have hb (n : ℕ) : B n 0 = 0 := by
    unfold B
    have hp : 2*n+1 ≠ 0 := by omega
    simp [zero_pow hp]
  have hK : hartreeKernel M 0 = 0 := by
    unfold hartreeKernel
    by_cases hM : 0 ≤ M
    · rw [add_zero,sub_zero,abs_of_nonneg hM]
      by_cases h0 : M = 0
      · simp [h0]
      · simp [div_self h0]
    · rw [add_zero,sub_zero,abs_of_nonpos (le_of_lt (lt_of_not_ge hM))]
      have h0 : M ≠ 0 := by linarith
      have he : M / -M = -1 := by field_simp [h0]
      simp [he]
  unfold kernelRemainder
  simp [hK,hb]

theorem kernel_iterEuler_zero (N j l : ℕ) (M : ℝ) :
    iterL j (iterR l (kernelRemainder N)) M 0 = 0 :=
  iterL_zero_line j _ (iterR_zero_line l _ (kernelRemainder_zero N)) M

theorem kernel_uniform_orders (N J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j l : ℕ, j+l ≤ J →
      ∀ M m : ℝ, 0 ≤ m → 0 < M → 2*m ≤ M →
      |iterL j (iterR l (kernelRemainder N)) M m| ≤
        C*M⁻¹*w M*m*w m*(m/M)^(2*N+2) := by
  let domain : ℝ × ℝ → Prop := fun x => 0 ≤ x.2 ∧ 0 < x.1 ∧ 2*x.2 ≤ x.1
  let F : ℕ → ℕ → ℝ × ℝ → ℝ :=
    fun j l x => iterL j (iterR l (kernelRemainder N)) x.1 x.2
  let E : ℝ × ℝ → ℝ :=
    fun x => x.1⁻¹*w x.1*x.2*w x.2*(x.2/x.1)^(2*N+2)
  have hE : ∀ x, domain x → 0 ≤ E x := by
    intro x hx
    dsimp [domain] at hx
    dsimp [E]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr hx.2.1.le) (w_nonneg _)) hx.1) (w_nonneg _))
      (pow_nonneg (div_nonneg hx.1 hx.2.1.le) _)
  have h : ∀ j l : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x, domain x → |F j l x| ≤ C*E x := by
    intro j l
    obtain ⟨C,hC,hbound⟩ := kernel_Euler_remainder_bound N j l
    refine ⟨C,hC,?_⟩
    intro x hx
    obtain ⟨M,m⟩ := x
    dsimp [domain] at hx
    dsimp [F,E]
    rcases hx.1.eq_or_lt with hzero | hm
    · subst m
      rw [kernel_iterEuler_zero,abs_zero]
      simp
    · have ht := hbound M m hm hx.2.2
      exact ht.trans (le_of_eq (by ring))
  obtain ⟨C,hC,hbound⟩ := uniform_finite_orders J domain F E hE h
  refine ⟨C,hC,?_⟩
  intro j l hjl M m hm hM hsep
  have ht := hbound j l hjl (M,m) ⟨hm,hM,hsep⟩
  dsimp [F,E] at ht
  exact ht.trans (le_of_eq (by ring))

theorem angular_uniform_orders (N J : ℕ) (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ j l : ℕ, j+l ≤ J →
      ∀ M m : ℝ, 0 ≤ m → m < M → m/M ≤ θ →
      |iterL j (iterR l (angularRemainder N)) M m| ≤
        C*(M⁻¹)^2*(m/M)^(2*N+2) := by
  let domain : ℝ × ℝ → Prop := fun x => 0 ≤ x.2 ∧ x.2 < x.1 ∧ x.2/x.1 ≤ θ
  let F : ℕ → ℕ → ℝ × ℝ → ℝ :=
    fun j l x => iterL j (iterR l (angularRemainder N)) x.1 x.2
  let E : ℝ × ℝ → ℝ := fun x => (x.1⁻¹)^2*(x.2/x.1)^(2*N+2)
  have hE : ∀ x, domain x → 0 ≤ E x := by
    intro x hx
    dsimp [domain] at hx
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg hx.1
      (hx.1.trans_lt hx.2.1).le) _)
  have h : ∀ j l : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x, domain x → |F j l x| ≤ C*E x := by
    intro j l
    obtain ⟨C,hC,hbound⟩ := angular_Euler_remainder_nonneg N j l θ hθ hθ1
    refine ⟨C,hC,?_⟩
    intro x hx
    dsimp [domain] at hx
    exact (hbound x.1 x.2 hx.1 hx.2.1 hx.2.2).trans (le_of_eq (by dsimp [E]; ring))
  obtain ⟨C,hC,hbound⟩ := uniform_finite_orders J domain F E hE h
  refine ⟨C,hC,?_⟩
  intro j l hjl M m hm hlt hz
  have ht := hbound j l hjl (M,m) ⟨hm,hlt,hz⟩
  dsimp [F,E] at ht
  exact ht.trans (le_of_eq (by ring))

def reflectedRemainder (N : ℕ) (r ρ : ℝ) : ℝ :=
  hartreeKernel r ρ-∑ n ∈ Finset.range (N+1),A n ρ*B n r

theorem reflectedRemainder_eq (N : ℕ) :
    reflectedRemainder N = fun r ρ => kernelRemainder N ρ r := by
  funext r ρ
  unfold reflectedRemainder kernelRemainder
  rw [hartreeKernel_symm]

def flipR (f : ℝ → ℝ → ℝ) (r ρ : ℝ) : ℝ := f ρ r

theorem flip_left (f : ℝ → ℝ → ℝ) :
    leftEuler (flipR f) = flipR (rightEuler f) := rfl

theorem flip_right (f : ℝ → ℝ → ℝ) :
    rightEuler (flipR f) = flipR (leftEuler f) := rfl

theorem flip_iterL (j : ℕ) (f : ℝ → ℝ → ℝ) :
    iterL j (flipR f) = flipR (iterR j f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change leftEuler (iterL j (flipR f)) = flipR (rightEuler (iterR j f))
    rw [ih,flip_left]

theorem flip_iterR (l : ℕ) (f : ℝ → ℝ → ℝ) :
    iterR l (flipR f) = flipR (iterL l f) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change rightEuler (iterR l (flipR f)) = flipR (leftEuler (iterL l f))
    rw [ih,flip_right]

theorem reverse_order_weighted_tail_bound (N j l : ℕ) (e : Expr) (f : ℝ → ℝ → ℝ)
    (h : agree f (evalExpr N e)) :
    ∃ C : ℝ, 0 < C ∧ ∀ M m : ℝ, 0 < m → m < M → m/M ≤ 1/2 →
      |iterR l (iterL j f) M m| ≤ C*envelope N M m := by
  obtain ⟨a,ha⟩ := iterL_repr N j f e h
  obtain ⟨b,hb⟩ := iterR_repr N l (iterL j f) a ha
  obtain ⟨C,hC,hbound⟩ := eval_bound N b
  refine ⟨C,hC,?_⟩
  intro M m hm hlt hz
  rw [hb M m hm hlt]
  exact hbound M m hm hlt hz

theorem reflected_kernel_remainder_bound (N j l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ρ : ℝ, 0 < r → 2*r ≤ ρ →
      |iterL j (iterR l (reflectedRemainder N)) r ρ| ≤
        C*ρ⁻¹*w ρ*r*w r*(r/ρ)^(2*N+2) := by
  obtain ⟨C,hC,h⟩ := reverse_order_weighted_tail_bound N l j
    (.atom (Polynomial.C (4*hartreeKappa)) 1 0 0)
    (kernelRemainder N) (kernelRemainder_repr N)
  refine ⟨C,hC,?_⟩
  intro r ρ hr hsep
  have hlt : r < ρ := by linarith
  have hρ := hr.trans hlt
  have hz : r/ρ ≤ 1/2 := (div_le_iff₀ hρ).2 (by linarith)
  have he : reflectedRemainder N = flipR (kernelRemainder N) :=
    reflectedRemainder_eq N
  rw [he,flip_iterR,flip_iterL]
  change |iterR j (iterL l (kernelRemainder N)) ρ r| ≤ _
  calc
    _ ≤ C*envelope N ρ r := h ρ r hr hlt hz
    _ = _ := by unfold envelope; field_simp [hρ.ne']; ring

#print axioms kernel_iterEuler_zero
#print axioms kernel_uniform_orders
#print axioms angular_uniform_orders
#print axioms reflectedRemainder_eq
#print axioms reflected_kernel_remainder_bound
end HBL.V7.KernelEuler
