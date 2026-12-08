import HBL.TypeIIDynamicSelection.FullPhaseHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Temporal variation of the first phase term in the actual Hartree Hessian.
The entire spatial phase P may vary; neither its shape nor its support is frozen. -/
noncomputable section
open Set MeasureTheory
namespace HBL.TypeIIDynamicSelection.FullPhaseHessianVariation
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.FullPhaseHessian

private def d (B : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ) : ℝ := 4 * bubble x ^ 2 * B x * (h x).im

private theorem test_row (B : ℝ → ℝ) (h : ℝ → ℂ) (hB : Continuous B)
    (hh : Continuous h) (sh : HasCompactSupport h) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => x * hartreeRadialLog r x * d B h x) (Ioi 0) := by
  have hW : Continuous bubble := by unfold bubble; fun_prop (discharger := intros; positivity)
  have hc : Continuous (d B h) := by unfold d; fun_prop
  have si : HasCompactSupport (fun x => (h x).im) := sh.comp_left (g := Complex.im) Complex.zero_im
  have hs : HasCompactSupport (d B h) := si.mul_left
  obtain ⟨L, hL⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  apply radialHartreePotential_integrable _ hc.measurable hs (M := max L 0) _ hr
  intro x
  by_cases hx : x ∈ tsupport (d B h)
  · exact (hL x hx).trans (le_max_left _ _)
  · have hz : d B h x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support (d B h) from hn))
    rw [hz, abs_zero]
    exact le_max_right _ _

private theorem difference (P Q : ℝ → ℝ) (h : ℝ → ℂ) (hP : Continuous P)
    (hQ : Continuous Q) (hh : Continuous h) (sh : HasCompactSupport h) (r : ℝ) (hr : 0 < r) :
    firstVariation P h r - firstVariation Q h r = firstVariation (fun x => P x - Q x) h r := by
  have p := test_row P h hP hh sh hr
  have q := test_row Q h hQ hh sh hr
  have e (x : ℝ) : x * hartreeRadialLog r x * d (fun y => P y - Q y) h x =
      x * hartreeRadialLog r x * d P h x - x * hartreeRadialLog r x * d Q h x := by unfold d; ring
  have hp : radialHartreePotential (d (fun y => P y - Q y) h) r =
        radialHartreePotential (d P h) r - radialHartreePotential (d Q h) r := by
    unfold radialHartreePotential
    simp only [e, integral_sub p q]
    ring
  unfold firstVariation
  change _ = _ + (radialHartreePotential (d (fun y => P y - Q y) h) r : ℂ) * _ + _
  rw [hp]
  unfold d
  push_cast
  ring

/-- Multiplication of the phase field by a real amplitude commutes with its
physical first variation, also for a spatially nonconstant phase. -/
theorem homogeneous (B : ℝ → ℝ) (h : ℝ → ℂ) (b r : ℝ) :
    firstVariation (fun x => b * B x) h r = (b : ℂ) * firstVariation B h r := by
  have e (x : ℝ) : x * hartreeRadialLog r x * d (fun y => b * B y) h x =
      b * (x * hartreeRadialLog r x * d B h x) := by unfold d; ring
  have pot : radialHartreePotential (d (fun y => b * B y) h) r =
      b * radialHartreePotential (d B h) r := by
    unfold radialHartreePotential
    simp only [e, integral_const_mul]
    ring
  unfold firstVariation
  change _ + (radialHartreePotential (d (fun y => b * B y) h) r : ℂ) * _ + _ = _
  rw [pot]
  unfold d
  push_cast
  ring

private theorem absolute_bound (P : ℝ → ℝ) (h : ℝ → ℂ)
    (hP : Measurable P) (hh : Measurable h) (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (pbd : ∀ x : ℝ, 0 < x → |P x| ≤ M * bubble x)
    (hbd : ∀ x : ℝ, 0 < x → ‖h x‖ ≤ E * bubble x) (r : ℝ) (hr : 0 < r) :
    ‖firstVariation P h r‖ ≤ 30 * M * E * bubble r ^ 5 := by
  have hW (x : ℝ) : 0 ≤ bubble x := by unfold bubble; positivity
  have wc : Continuous bubble := by unfold bubble; fun_prop (discharger := intros; positivity)
  have rp (x : ℝ) (hx : 0 < x) := (Complex.abs_re_le_norm (h x)).trans (hbd x hx)
  have ip (x : ℝ) (hx : 0 < x) := (Complex.abs_im_le_norm (h x)).trans (hbd x hx)
  let G (x : ℝ) := 4 * bubble x ^ 3 * (h x).re
  have db (x : ℝ) (hx : 0 < x) : |d P h x| ≤ (4*M*E) * bubble x^4 := by
    have wx := hW x
    simp only [d, abs_mul, abs_pow, abs_of_nonneg (hW x), abs_of_pos (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ 4 * bubble x ^ 2 * (M * bubble x) * (E * bubble x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pbd x hx) (by positivity))
          (ip x hx) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have gb (x : ℝ) (hx : 0 < x) : |G x| ≤ (4*E) * bubble x^4 := by
    have wx := hW x
    simp only [G, abs_mul, abs_pow, abs_of_nonneg (hW x), abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact (mul_le_mul_of_nonneg_left (rp x hx) (by positivity)).trans_eq (by ring)
  have a := (actual_Hartree_bubble_four_potential_domination (fun x => bubble x ^ 4)
    (wc.pow 4).measurable (show 0 ≤ (1:ℝ) by norm_num)
    (fun x _ => by rw [abs_of_nonneg (by positivity),one_mul]) hr).2
  have e := (actual_Hartree_bubble_four_potential_domination (d P h)
    (by unfold d; fun_prop) (by positivity) db hr).2
  have f := (actual_Hartree_bubble_four_potential_domination G
    (by dsimp [G]; fun_prop) (by positivity) gb hr).2
  have hrw := hW r
  have inv (u : ℂ) : ‖(⟨u.im,u.re⟩ : ℂ)‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Complex.sq_norm, Complex.normSq_apply, add_comm]
  have al : |(2:ℝ)| * bubble r * |P r| ≤ 2 * bubble r * (M * bubble r) := by
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (pbd r hr) (by positivity)
  have cl : bubble r ^ 2 * |P r| ≤ bubble r ^ 2 * (M * bubble r) :=
    mul_le_mul_of_nonneg_left (pbd r hr) (sq_nonneg _)
  unfold firstVariation
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, inv,
    abs_of_nonneg hrw]
  calc
    _ ≤ (3*1*bubble r ^ 2) * ((2*bubble r*(M*bubble r))*(E*bubble r)) +
        (3*(4*M*E)*bubble r^2)*(bubble r ^ 3) +
        (3*(4*E)*bubble r^2)*(bubble r^2*(M*bubble r)) := by
      exact add_le_add (add_le_add
        (mul_le_mul a (mul_le_mul al (hbd r hr) (norm_nonneg _) (by positivity)) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right e (show 0 ≤ bubble r ^ 3 by positivity)))
        (mul_le_mul f cl (by positivity) (by positivity))
    _ = 30 * M * E * bubble r ^ 5 := by ring

/-- A single Lipschitz constant for the actual first variation, over all
positive radii, phase profiles and complex tests with the displayed envelopes. -/
theorem weighted_increment (P Q : ℝ → ℝ) (h : ℝ → ℂ) (hP : Continuous P)
    (hQ : Continuous Q) (hh : Continuous h) (sh : HasCompactSupport h)
    (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (pbd : ∀ x : ℝ, 0 < x → |P x - Q x| ≤ M * bubble x)
    (hbd : ∀ x : ℝ, 0 < x → ‖h x‖ ≤ E * bubble x) (r : ℝ) (hr : 0 < r) :
    ‖firstVariation P h r - firstVariation Q h r‖ ≤ 30 * M * E * bubble r ^ 5 := by
  rw [difference P Q h hP hQ hh sh r hr]
  exact absolute_bound _ h (hP.sub hQ).measurable hh.measurable M E hM hE pbd hbd r hr

/-- A primitive A of the scalar derivative envelope controls every ordered
time partition; a finite upper limit for A gives a bound on the total variation.
The input phase P(t,x) may have a moving cutoff. -/
theorem partition_variation (P V : ℝ → ℝ → ℝ) (A a : ℝ → ℝ) (S : ℝ)
    (sp : ∀ t : ℝ, S ≤ t → Continuous (P t))
    (ht : ∀ t : ℝ, S ≤ t → ∀ x : ℝ, 0 < x → HasDerivAt (fun u => P u x) (V t x) t)
    (hA : ∀ t : ℝ, S ≤ t → HasDerivAt A (a t) t)
    (vb : ∀ t : ℝ, S ≤ t → ∀ x : ℝ, 0 < x → |V t x| ≤ a t * bubble x)
    (h : ℝ → ℂ) (hh : Continuous h) (sh : HasCompactSupport h) (E : ℝ) (hE : 0 ≤ E)
    (hbd : ∀ x : ℝ, 0 < x → ‖h x‖ ≤ E * bubble x) (r : ℝ) (hr : 0 < r)
    (t : ℕ → ℝ) (mt : Monotone t) (st : S ≤ t 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, ‖firstVariation (P (t (j+1))) h r - firstVariation (P (t j)) h r‖ ≤
      30 * (A (t n) - A (t 0)) * E * bubble r ^ 5 := by
  have inc (u v : ℝ) (hu : S ≤ u) (huv : u ≤ v) (x : ℝ) (hx : 0 < x) :
      |P v x - P u x| ≤ (A v - A u) * bubble x := by
    have df (w : ℝ) (hw : w ∈ Icc u v) :
        HasDerivAt (fun y => P y x - P u x) (V w x) w := (ht w (hu.trans hw.1) x hx).sub_const _
    have dA (w : ℝ) (hw : w ∈ Icc u v) :
        HasDerivAt (fun y => (A y - A u) * bubble x) (a w * bubble x) w :=
      ((hA w (hu.trans hw.1)).sub_const _).mul_const _
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun w hw => (df w hw).continuousAt.continuousWithinAt)
      (fun w hw => (df w ⟨hw.1, hw.2.le⟩).hasDerivWithinAt)
      (by simp) (fun w hw => (dA w hw).continuousAt.continuousWithinAt)
      (fun w hw => (dA w ⟨hw.1,hw.2.le⟩).hasDerivWithinAt)
      (fun w hw => vb w (hu.trans hw.1) x hx) (right_mem_Icc.mpr huv)
  have sj (j : ℕ) := st.trans (mt (Nat.zero_le j))
  have bound (j : ℕ) := inc (t j) (t (j+1)) (sj j) (mt (Nat.le_succ j))
  have nonneg (j : ℕ) : 0 ≤ A (t (j+1)) - A (t j) := by
    have hp : 0 < bubble r := by unfold bubble; positivity
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (bound j r hr)) hp
  calc
    _ ≤ ∑ j ∈ Finset.range n, (A (t (j+1)) - A (t j)) * (30 * E * bubble r ^ 5) := by
      apply Finset.sum_le_sum
      intro j _
      exact (weighted_increment _ _ h (sp _ (sj _)) (sp _ (sj _)) hh sh _ E (nonneg j) hE
        (bound j) hbd r hr).trans_eq (by ring)
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_range_sub (fun j => A (t j))]; ring

/-- Unit probes and observation radii can be chosen afresh on each partition
interval. Thus taking suprema in the weighted pointwise operator bound
preserves the variation estimate. -/
theorem partition_variation_unit_probes
    (P V : ℝ → ℝ → ℝ) (A a : ℝ → ℝ) (S : ℝ)
    (sp : ∀ t : ℝ, S ≤ t → Continuous (P t))
    (ht : ∀ t : ℝ, S ≤ t → ∀ x : ℝ, 0 < x → HasDerivAt (fun u => P u x) (V t x) t)
    (hA : ∀ t : ℝ, S ≤ t → HasDerivAt A (a t) t)
    (vb : ∀ t : ℝ, S ≤ t → ∀ x : ℝ, 0 < x → |V t x| ≤ a t * bubble x)
    (h : ℕ → ℝ → ℂ) (hh : ∀ j, Continuous (h j)) (sh : ∀ j, HasCompactSupport (h j))
    (hbd : ∀ j, ∀ x : ℝ, 0 < x → ‖h j x‖ ≤ bubble x)
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (t : ℕ → ℝ) (mt : Monotone t) (st : S ≤ t 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, ‖firstVariation (P (t (j+1))) (h j) (r j) -
        firstVariation (P (t j)) (h j) (r j)‖ / bubble (r j) ^ 5 ≤
       30 * (A (t n) - A (t 0)) := by
  have step (j : ℕ) : ‖firstVariation (P (t (j+1))) (h j) (r j) -
      firstVariation (P (t j)) (h j) (r j)‖ ≤
      30 * (A (t (j+1)) - A (t j)) * bubble (r j)^5 := by
    have mt' : Monotone (fun k => t (j+k)) := fun _ _ hkl => mt (Nat.add_le_add_left hkl j)
    have sj : S ≤ t (j+0) := by simpa using st.trans (mt (Nat.zero_le j))
    have hj := partition_variation P V A a S sp ht hA vb (h j) (hh j) (sh j) 1
      zero_le_one (fun x hx => by simpa only [one_mul] using hbd j x hx)
      (r j) (hr j) (fun k => t (j+k)) mt' sj 1
    simpa only [Finset.sum_range_one, Nat.add_zero, Nat.zero_add, mul_one] using hj
  calc
    _ ≤ ∑ j ∈ Finset.range n, 30 * (A (t (j+1)) - A (t j)) := by
      apply Finset.sum_le_sum
      intro j _
      exact (div_le_iff₀ (by unfold bubble; positivity)).mpr (step j)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => A (t j))]

#print axioms partition_variation_unit_probes
#print axioms homogeneous
#print axioms weighted_increment
#print axioms partition_variation
end HBL.TypeIIDynamicSelection.FullPhaseHessianVariation
