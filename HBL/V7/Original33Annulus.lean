module
public import HBL.V7.Original36Endpoint
public import HBL.V7.Original40Sum
import all HBL.V7.Original35Corrected

/-! A quantitative form of the two radial energies in item 36.
The gain comes from the absence of support at y < Y. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item33
open Item36
open Item35 (piece CutBound density hNorm energy xNorm)

def RingCut (a : ℝ → ℂ) (B : ℝ) : Prop :=
  CutBound a B ∧ ∀ x : ℝ, x < 1 → a x = 0

def cost (p : ℝ) : ℝ :=
  Real.sqrt (∫ y in Ioi (0:ℝ), 2*(y+1)^(-p + -p))

theorem energy_estimate {P : ℝ → ℂ} {p C : ℝ} (hp : 1/2 < p)
    (hC : 0 ≤ C) (hf : Symbol P p C) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    hNorm P m ≤ C * cost p := by
  have hi := (integrableOn_add_rpow_Ioi_of_lt (a := -p + -p) (m := 1) (c := 0)
    (by linarith) (by norm_num)).const_mul (2:ℝ)
  have he : energy P m ≤ C^2 * ∫ y in Ioi (0:ℝ), 2*(y+1)^(-p + -p) := by
    unfold energy
    rw [← integral_const_mul]
    refine integral_mono_ae (of_symbol hp hf m hm) (hi.const_mul (C^2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h : 0 < r := hr
    obtain ⟨_, h1,h2⟩ := hf.bound r h
    have h3 : ‖deriv P r‖ * r ≤ C*(r+1)^(-p) := by nlinarith [norm_nonneg (deriv P r)]
    have h4 : ‖deriv P r‖ ≤ C*(r+1)^(-p) := by nlinarith [norm_nonneg (deriv P r)]
    rw [Real.rpow_add (by positivity : 0 < r+1)]
    unfold density
    split
    · nlinarith only [pow_le_pow_left₀ (by positivity) h3 2, sq_nonneg (C*(r+1)^(-p))]
    · nlinarith only [pow_le_pow_left₀ (by positivity) h2 2, pow_le_pow_left₀ (by positivity) h4 2]
  unfold hNorm cost
  apply (Real.sqrt_le_sqrt he).trans
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC]

private theorem product_reg {a P : ℝ → ℂ} {B p C Y : ℝ}
    (ha : RingCut a B) (hf : Symbol P p C) :
    Regular (piece a P Y) ∧ ContinuousOn (deriv (deriv (piece a P Y))) (Ioi 0) ∧
    ∀ y : ℝ, 0 < y →
      let g := fun t : ℝ => a (t/Y)
      deriv (piece a P Y) y = deriv g y * P y + g y * deriv P y ∧
      deriv (deriv (piece a P Y)) y = (deriv (deriv g) y * P y + deriv g y * deriv P y)
       + (deriv g y * deriv P y + g y * deriv (deriv P) y) := by
  let g := fun t : ℝ => a (t/Y)
  have hg : ContDiff ℝ 2 g := ha.1.1.comp (contDiff_id.div_const Y)
  have dg := hg.differentiable (by norm_num)
  have h (y : ℝ) (hy : 0 < y) : HasDerivAt (piece a P Y)
      (deriv g y * P y + g y * deriv P y) y :=
    (dg y).hasDerivAt.mul (hf.d y hy).hasDerivAt
  have h2 (y : ℝ) (hy : 0 < y) : HasDerivAt (deriv (piece a P Y))
      ((deriv (deriv g) y * P y + deriv g y * deriv P y)
       + (deriv g y * deriv P y + g y * deriv (deriv P) y)) y := by
    apply (((hg.differentiable_deriv_two y).hasDerivAt.mul (hf.d y hy).hasDerivAt).add
      ((dg y).hasDerivAt.mul (hf.dd y hy).hasDerivAt)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with x hx using (h x hx).deriv
  have hP : ContinuousOn P (Ioi 0) :=
    fun y hy => (hf.d y hy).continuousAt.continuousWithinAt
  have hP' : ContinuousOn (deriv P) (Ioi 0) :=
    fun y hy => (hf.dd y hy).continuousAt.continuousWithinAt
  have hgg : ContinuousOn (deriv (deriv g)) (Ioi 0) :=
    (show ContDiff ℝ 1 (deriv g) from (show ContDiff ℝ (1+1) g from hg).deriv').continuous_deriv_one.continuousOn
  have hg' : ContinuousOn (deriv g) (Ioi 0) :=
    hg.differentiable_deriv_two.continuous.continuousOn
  refine ⟨⟨fun y hy => (h y hy).differentiableAt,fun y hy => (h2 y hy).differentiableAt⟩,
    ?_,fun y hy => ⟨(h y hy).deriv,(h2 y hy).deriv⟩⟩
  apply (((hgg.mul hP).add (hg'.mul hP')).add
    ((hg'.mul hP').add (hg.continuous.continuousOn.mul hf.cont))).congr
  exact fun y hy => (h2 y hy).deriv

private theorem scaled_cut {a : ℝ → ℂ} {B Y y : ℝ}
    (ha : RingCut a B) (hY : 1 ≤ Y) (hy : 0 < y) :
    let g := fun t : ℝ => a (t/Y)
    ‖g y‖ ≤ B ∧ ‖deriv g y‖*(y+1) ≤ 3*B ∧ ‖deriv (deriv g) y‖ * y ≤ 3*B := by
  let g := fun t : ℝ => a (t/Y)
  have hp : 0 < Y := by linarith
  obtain ⟨h,j,k⟩ := ha.1.2.2 (y/Y) (by positivity)
  have hb : 0 ≤ B := (norm_nonneg _).trans h
  refine ⟨h,?_⟩
  by_cases hu : 2*Y < y
  · have he : g =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      exact ha.1.2.1 _ ((lt_div_iff₀ hp).2 hx)
    change ‖deriv g y‖*(y+1) ≤ 3*B ∧ ‖deriv (deriv g) y‖*y ≤ 3*B
    rw [he.deriv_eq,he.deriv.deriv_eq]
    simp [show 0 ≤ 3*B by positivity]
  obtain ⟨h1,h2⟩ := Item35.scaled_jets a Y ha.1.1 y
  have ha1 : Y⁻¹*(y+1) ≤ 3 := (inv_mul_le_iff₀ hp).2 (by linarith)
  have ha2 : Y⁻¹*(Y⁻¹*y) ≤ 3 :=
    (inv_mul_le_iff₀ hp).2 ((inv_mul_le_iff₀ hp).2 (by nlinarith))
  simp only [h1,h2,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  constructor
  · rw [mul_right_comm]
    exact mul_le_mul ha1 j (norm_nonneg _) (by norm_num)
  · rw [← mul_assoc,mul_right_comm,mul_assoc Y⁻¹]
    exact mul_le_mul ha2 k (norm_nonneg _) (by norm_num)


theorem annulus_symbol {a P : ℝ → ℂ} {B p C Y N : ℝ}
    (ha : RingCut a B) (hf : Symbol P (p+N) C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hY : 1 ≤ Y) (hN : 0 ≤ N) :
    Symbol (piece a P Y) p (10*B*C*Y^(-N)) := by
  obtain ⟨hu,hv,hw⟩ := product_reg (Y := Y) ha hf
  have hp : 0 < Y := by linarith
  refine ⟨hu,hv,?_⟩
  intro y hy
  by_cases hlo : y < Y
  · have he : piece a P Y =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds hlo] with x hx
      rw [piece, ha.2 _ ((div_lt_iff₀ hp).2 (by simpa using (show x < Y from hx))),zero_mul]
    rw [he.eq_of_nhds, he.deriv_eq, he.deriv.deriv_eq]
    simp [show 0 ≤ 10*B*C*Y^(-N)*(y+1)^(-p) by positivity]
  let g := fun t : ℝ => a (t/Y)
  let D := C*(y+1)^(-(p+N))
  have hD : 0 ≤ D := by unfold D; positivity
  have ht : 10*B*D ≤ 10*B*C*Y^(-N)*(y+1)^(-p) := by
    unfold D
    rw [show -(p+N) = -N + -p by ring, Real.rpow_add (by positivity : 0 < y + 1)]
    have h := Real.rpow_le_rpow_of_nonpos hp (by linarith : Y ≤ y+1) (neg_nonpos.mpr hN)
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) hC)
      hB) (by norm_num)
  obtain ⟨b0,b1,b2⟩ := scaled_cut ha hY hy
  obtain ⟨c0,c1,c2⟩ := hf.bound y hy
  have d1 : ‖deriv P y‖ ≤ D :=
    (le_mul_of_one_le_right (norm_nonneg _) (by linarith : 1 ≤ y + 1)).trans c1
  have g1 : ‖deriv g y‖*y ≤ 3*B :=
    (mul_le_mul_of_nonneg_left (by linarith : y ≤ y + 1) (norm_nonneg _)).trans b1
  obtain ⟨e1,e2⟩ := hw y hy
  have hb0 := mul_le_mul b0 c0 (norm_nonneg _) hB
  have hb1 := mul_le_mul b1 c0 (norm_nonneg _) (by positivity)
  have hb2 := mul_le_mul b0 c1 (by positivity) hB
  have hb3 := mul_le_mul b2 c0 (norm_nonneg _) (by positivity)
  have hb4 := mul_le_mul g1 d1 (norm_nonneg _) (by positivity)
  have hb5 := mul_le_mul b0 c2 (by positivity) hB
  have htr := mul_nonneg hB hD
  rw [e1,e2]
  refine ⟨?_,?_,?_⟩ <;> apply le_trans _ ht
  · rw [piece,norm_mul]
    linarith
  · apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ y+1)).trans
    rw [norm_mul,norm_mul]
    linarith
  · apply (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) (norm_add_le _ _))) hy.le).trans
    simp only [norm_mul]
    linarith

def SupportedCut (a : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 a ∧ (∀ x : ℝ, x < 1 → a x = 0) ∧ ∀ x : ℝ, 2 < x → a x = 0

theorem SupportedCut.has_bound {a : ℝ → ℂ} (ha : SupportedCut a) :
    ∃ B : ℝ, 0 < B ∧ RingCut a B := by
  obtain ⟨B,hB,h⟩ := Item35.uniform_cut_bound ha.1 ha.2.2
  exact ⟨B,hB,h,ha.2.1⟩

theorem annulus_energy {a P : ℝ → ℂ} {p C N : ℝ}
    (ha : SupportedCut a) (hf : Symbol P (p+N) C)
    (hp : 1/2 < p) (hC : 0 ≤ C) (hN : 0 ≤ N) :
    ∃ M : ℝ, 0 < M ∧ ∀ Y : ℝ, 1 ≤ Y →
      Regular (piece a P Y) ∧ radial (piece a P Y) ∧
      hNorm (piece a P Y) 1 + hNorm (piece a P Y) 2 ≤ M * Y^(-N) := by
  obtain ⟨B,hB,hb⟩ := ha.has_bound
  have ht : 0 ≤ cost p := Real.sqrt_nonneg _
  refine ⟨1+20*B*C*cost p,by positivity,?_⟩
  intro Y hY
  have hy : 0 < Y := by linarith
  have hs := annulus_symbol hb hf hB.le hC hY hN
  have h := energy_estimate hp (by positivity) hs
  refine ⟨hs.toRegular, of_symbol hp hs, (add_le_add (h 1 (.inl rfl)) (h 2 (.inr rfl))).trans ?_⟩
  linarith [Real.rpow_pos_of_pos hy (-N)]

#print axioms energy_estimate
#print axioms annulus_symbol
#print axioms annulus_energy

end HBL.V7.Item33
