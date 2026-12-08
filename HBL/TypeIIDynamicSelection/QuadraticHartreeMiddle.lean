import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! The middle-region Riesz kernel applied to the complex physical nonlinearity. -/
noncomputable section
open Filter MeasureTheory
namespace HBL.TypeIIDynamicSelection.HartreeMiddle

abbrev Space := EuclideanSpace ℝ (Fin 3)
def density (a : ℂ) : ℂ := (‖a‖ : ℂ)^4
def cubic (a : ℂ) : ℂ := (‖a‖ : ℂ)^2 * a

def truncatedKernel (δ : ℝ) (x y : Space) : ℝ :=
  if δ ≤ ‖x-y‖ then (3/Real.pi^2)/‖x-y‖^2 else 0

private theorem kernelBounds {δ : ℝ} (hδ : 0 < δ) (x y : Space) :
    0 ≤ truncatedKernel δ x y ∧ truncatedKernel δ x y ≤ (3 / Real.pi ^ 2) / δ ^ 2 := by
  unfold truncatedKernel
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  · exact ⟨le_rfl, by positivity⟩

/-- A product estimate for the actual quartic-density/cubic-field difference.
Take μ to be Lebesgue measure restricted to a ball containing both test cutoffs. -/
theorem middleInteraction_bound {μ : Measure Space} [SFinite μ] (u v : Space → ℂ)
    (hu : Measurable u) (hv : Measurable v)
    (hAu : Integrable (fun y => density (u y)) μ)
    (hAv : Integrable (fun y => density (v y)) μ)
    (hBu : Integrable (fun y => cubic (u y)) μ)
    (hBv : Integrable (fun y => cubic (v y)) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    let D := fun p : Space × Space => truncatedKernel δ p.1 p.2 *
      ‖density (u p.2) * cubic (u p.1) - density (v p.2) * cubic (v p.1)‖
    Integrable D (μ.prod μ) ∧ (∫ p, D p ∂μ.prod μ) ≤ ((3 / Real.pi ^ 2) / δ ^ 2) *
      ((∫ x, ‖cubic (u x)‖ ∂μ) * (∫ y, ‖density (u y) - density (v y)‖ ∂μ) +
       (∫ x, ‖cubic (u x) - cubic (v x)‖ ∂μ) * (∫ y, ‖density (v y)‖ ∂μ)) := by
  let D := fun p : Space × Space => truncatedKernel δ p.1 p.2 *
      ‖density (u p.2) * cubic (u p.1) - density (v p.2) * cubic (v p.1)‖
  let B₁ := fun p : Space × Space => ‖cubic (u p.1)‖ * ‖density (u p.2) - density (v p.2)‖
  let B₂ := fun p : Space × Space => ‖cubic (u p.1) - cubic (v p.1)‖ * ‖density (v p.2)‖
  let C := (3 / Real.pi ^ 2) / δ ^ 2
  have h₁ : Integrable B₁ (μ.prod μ) := hBu.norm.mul_prod (hAu.sub hAv).norm
  have h₂ : Integrable B₂ (μ.prod μ) := (hBu.sub hBv).norm.mul_prod hAv.norm
  have hbound (p : Space × Space) : D p ≤ C * (B₁ p + B₂ p) := by
    obtain ⟨_,hk⟩ := kernelBounds hδ p.1 p.2
    let a := density (u p.2)
    let b := density (v p.2)
    let c := cubic (u p.1)
    let d := cubic (v p.1)
    have hi : ‖a*c-b*d‖ ≤ ‖c‖ * ‖a-b‖ + ‖c-d‖ * ‖b‖ := by
      rw [show a*c-b*d=c*(a-b)+(c-d)*b by ring]
      simpa only [norm_mul] using norm_add_le (c*(a-b)) ((c-d)*b)
    exact mul_le_mul hk hi (norm_nonneg _) (by unfold C; positivity)
  have hDmeas : Measurable D := by
    have hk : Measurable (fun p : Space × Space => truncatedKernel δ p.1 p.2) := by
      unfold truncatedKernel
      exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const
    unfold D density cubic
    exact hk.mul (by fun_prop)
  have hDnonneg (p : Space × Space) : 0 ≤ D p := mul_nonneg (kernelBounds hδ _ _).1 (norm_nonneg _)
  have hG := (h₁.add h₂).const_mul C
  have hD : Integrable D (μ.prod μ) := by
    apply hG.mono' hDmeas.aestronglyMeasurable
    filter_upwards with p
    change ‖D p‖ ≤ C * (B₁ p + B₂ p)
    rw [Real.norm_of_nonneg (hDnonneg p)]
    exact hbound p
  refine ⟨hD, ?_⟩
  calc
    (∫ p, D p ∂μ.prod μ) ≤ ∫ p, C * (B₁ p + B₂ p) ∂μ.prod μ := integral_mono hD hG hbound
    _ = _ := by
      rw [integral_const_mul, integral_add h₁ h₂]
      unfold B₁ B₂
      rw [integral_prod_mul (fun x => ‖cubic (u x)‖) (fun x => ‖density (u x) - density (v x)‖),
          integral_prod_mul (fun x => ‖cubic (u x) - cubic (v x)‖) (fun x => ‖density (v x)‖)]

private theorem square_le_one_cube (a : ℝ) (ha : 0 ≤ a) : a^2 ≤ 1+a^3 := by
  rcases le_total a 1 with h|h
  · have hh : a^2 ≤ 1 := pow_le_one₀ ha h
    linarith [pow_nonneg ha 3]
  · nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h)]

/-- Both complex polynomial factors are Lipschitz with the same cubic weight.
This gives an L²-local continuity estimate from uniform sixth moments. -/
private theorem factor_norm (v w : ℂ) :
    ‖density v-density w‖ + ‖cubic v-cubic w‖ ≤
      (6 * (1 + ‖v‖^3 + ‖w‖^3)) * ‖v-w‖ := by
  let a := ‖v‖
  let b := ‖w‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hab : |a-b| ≤ ‖v-w‖ := abs_norm_sub_norm_le v w
  have eq4 : ‖density v-density w‖ = |a-b| * ((a+b)*(a^2+b^2)) := by
    change ‖(a:ℂ)^4-(b:ℂ)^4‖ = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show a^4-b^4=(a-b)*((a+b)*(a^2+b^2)) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a+b)*(a^2+b^2))]
  have q4 : (a+b)*(a^2+b^2) ≤ 2*(a^3+b^3) := by
    nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]
  have eqc : cubic v-cubic w=(a:ℂ)^2*(v-w)+(((a:ℂ)^2-(b:ℂ)^2)*w) := by
    unfold cubic; dsimp [a,b]; ring
  have hc : ‖cubic v - cubic w‖ ≤ a^2*‖v-w‖ + (|a-b| * (a+b))*b := by
    rw [eqc]
    convert norm_add_le ((a:ℂ)^2*(v-w)) (((a:ℂ)^2-(b:ℂ)^2)*w) using 1
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub, show a^2-b^2=(a-b)*(a+b) by ring,
      abs_of_nonneg (add_nonneg ha hb)]
    rfl
  have hc2 : ‖cubic v-cubic w‖ ≤ (a^2+(a+b)*b)*‖v-w‖ := by
    calc
      _ ≤ _ := hc
      _ ≤ a^2*‖v-w‖ + (‖v-w‖*(a+b))*b := by gcongr
      _ = _ := by ring
  have hbnd : a^2+(a+b)*b ≤ 4 + 2*(a^3+b^3) := by
    nlinarith [sq_nonneg (a-b),square_le_one_cube a ha,square_le_one_cube b hb]
  have h4 : ‖density v-density w‖ ≤ (2*(a^3+b^3))*‖v-w‖ := by
    rw [eq4,mul_comm (|a-b|)]
    exact mul_le_mul q4 hab (abs_nonneg _) (by positivity)
  have h3 := hc2.trans (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _))
  change _ ≤ (6*(1+a^3+b^3))*‖v-w‖
  exact (add_le_add h4 h3).trans (by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith [pow_nonneg ha 3,pow_nonneg hb 3])

/-- Quantitative local continuity of both physical factors on any finite-measure
observation domain. The square root of the local mass difference drives convergence. -/
theorem local_factor_continuity {μ : Measure Space} [IsFiniteMeasure μ]
    (u v : Space → ℂ) (hu : Measurable u) (hv : Measurable v)
    (h₆u : Integrable (fun x => ‖u x‖^6) μ)
    (h₆v : Integrable (fun x => ‖v x‖^6) μ)
    (hD : Integrable (fun x => ‖u x-v x‖^2) μ) :
    (∫ x, ‖density (u x)-density (v x)‖ + ‖cubic (u x)-cubic (v x)‖ ∂μ) ≤
      6 * Real.sqrt (3 * (μ.real Set.univ + (∫ x, ‖u x‖^6 ∂μ) + ∫ x, ‖v x‖^6 ∂μ)) *
      Real.sqrt (∫ x, ‖u x-v x‖^2 ∂μ) := by
  let g := fun x => 1 + ‖u x‖^3 + ‖v x‖^3
  let d := fun x => ‖u x-v x‖
  let b := fun x => 3 * ((1:ℝ) + ‖u x‖^6 + ‖v x‖^6)
  have hg₀ (x) : 0 ≤ g x := by unfold g; positivity
  have hd₀ (x) : 0 ≤ d x := norm_nonneg _
  have hpt (x) : (g x)^2 ≤ b x := by
    dsimp [g,b]
    nlinarith [sq_nonneg (‖u x‖^3-1),sq_nonneg (‖v x‖^3-1),sq_nonneg (‖u x‖^3-‖v x‖^3)]
  have hbi : Integrable b μ := (((integrable_const (1:ℝ)).add h₆u).add h₆v).const_mul _
  have hgm : Measurable g := by unfold g; fun_prop
  have hdm : Measurable d := (hu.sub hv).norm
  have hgi : Integrable (fun x => g x ^ 2) μ := by
    apply hbi.mono' (hgm.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    change ‖g x ^ 2‖ ≤ b x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 hgi
  have hd : MemLp d 2 μ := (memLp_two_iff_integrable_sq hdm.aestronglyMeasurable).2 hD
  have hi : Integrable (fun x => g x * d x) μ := hg.integrable_mul hd
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hg₀) (Filter.Eventually.of_forall hd₀) (by simpa using hg) (by simpa using hd)
  have cs : (∫ x, g x*d x ∂μ) ≤ Real.sqrt (∫ x, g x^2 ∂μ) * Real.sqrt (∫ x, d x^2 ∂μ) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hh
  have hnorm := integral_mono hgi hbi hpt
  have he : (∫ x, b x ∂μ) = 3 * (μ.real Set.univ + (∫ x, ‖u x‖^6 ∂μ) + ∫ x, ‖v x‖^6 ∂μ) := by
    unfold b
    have hfirst : Integrable (fun x => 1 + ‖u x‖^6) μ := (integrable_const _).add h₆u
    rw [integral_const_mul, integral_add hfirst h₆v, integral_add (integrable_const (1:ℝ)) h₆u]
    simp
  calc
    _ ≤ ∫ x, 6 * (g x*d x) ∂μ := integral_mono_of_nonneg
      (.of_forall (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))) (hi.const_mul _)
      (.of_forall (fun x => by simpa only [mul_assoc] using factor_norm (u x) (v x)))
    _ = 6 * ∫ x, g x*d x ∂μ := integral_const_mul _ _
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply cs.trans
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact Real.sqrt_le_sqrt (hnorm.trans_eq he)

private theorem local_factor_bounds {μ : Measure Space} [IsFiniteMeasure μ]
    (u : Space → ℂ) (hu : Measurable u) (hi : Integrable (fun x => ‖u x‖^6) μ) :
    Integrable (fun y => density (u y)) μ ∧ Integrable (fun y => cubic (u y)) μ ∧
    (∫ x, ‖density (u x)‖ ∂μ) ≤ μ.real Set.univ + ∫ x, ‖u x‖^6 ∂μ ∧
    (∫ x, ‖cubic (u x)‖ ∂μ) ≤ μ.real Set.univ + ∫ x, ‖u x‖^6 ∂μ := by
  have hb : Integrable (fun x => 1 + ‖u x‖ ^ 6) μ := (integrable_const _).add hi
  have he : (∫ x, 1 + ‖u x‖^6 ∂μ) = μ.real Set.univ + ∫ x, ‖u x‖^6 ∂μ := by
    rw [integral_add (integrable_const (1:ℝ)) hi]; simp
  have hp (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (hn : n ≤ 6) : r^n ≤ 1+r^6 := by
    rcases le_total r 1 with h|h
    · exact (pow_le_one₀ hr h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h hn).trans (le_add_of_nonneg_left (by norm_num))
  have hd (x) : ‖density (u x)‖ ≤ 1 + ‖u x‖^6 := by
    simpa [density] using hp _ (norm_nonneg _) 4 (by norm_num)
  have hc (x) : ‖cubic (u x)‖ ≤ 1 + ‖u x‖^6 := by
    have heq : ‖cubic (u x)‖ = ‖u x‖ ^ 3 := by simp [cubic]; ring
    rw [heq]
    exact hp _ (norm_nonneg _) 3 (by norm_num)
  have hdi : Integrable (fun x => density (u x)) μ :=
    hb.mono' (by exact (show Measurable (fun x => density (u x)) by unfold density; fun_prop).aestronglyMeasurable)
      (Filter.Eventually.of_forall hd)
  have hci : Integrable (fun x => cubic (u x)) μ :=
    hb.mono' (by exact (show Measurable (fun x => cubic (u x)) by unfold cubic; fun_prop).aestronglyMeasurable)
      (Filter.Eventually.of_forall hc)
  exact ⟨hdi,hci,(integral_mono hdi.norm hb hd).trans_eq he,(integral_mono hci.norm hb hc).trans_eq he⟩

/-- Explicit Lipschitz estimate for the physical Hartree interaction away from
the diagonal, on an arbitrary finite observation measure (in particular a ball).
The only field inputs are local sixth moments and a local L² difference. -/
theorem middleInteraction_localL2 {μ : Measure Space} [IsFiniteMeasure μ]
    (u v : Space → ℂ) (hu : Measurable u) (hv : Measurable v)
    (h₆u : Integrable (fun x => ‖u x‖^6) μ)
    (h₆v : Integrable (fun x => ‖v x‖^6) μ)
    (hd : Integrable (fun x => ‖u x-v x‖^2) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    let V := μ.real Set.univ + (∫ x, ‖u x‖ ^ 6 ∂μ) + ∫ x, ‖v x‖ ^ 6 ∂μ
    (∫ p : Space × Space, truncatedKernel δ p.1 p.2 *
        ‖density (u p.2) * cubic (u p.1) - density (v p.2) * cubic (v p.1)‖ ∂μ.prod μ) ≤
      ((3 / Real.pi ^ 2) / δ ^ 2) * V *
        (6 * Real.sqrt (3 * V) * Real.sqrt (∫ x, ‖u x-v x‖ ^ 2 ∂μ)) := by
  let V := μ.real Set.univ + (∫ x, ‖u x‖ ^ 6 ∂μ) + ∫ x, ‖v x‖ ^ 6 ∂μ
  have Vu : 0 ≤ ∫ x, ‖u x‖^6 ∂μ := integral_nonneg fun _ => by positivity
  have Vv : 0 ≤ ∫ x, ‖v x‖^6 ∂μ := integral_nonneg fun _ => by positivity
  have hV : 0 ≤ V := by unfold V; positivity
  obtain ⟨hAu,hBu,_,hU⟩ := local_factor_bounds u hu h₆u
  obtain ⟨hAv,hBv,hVf,_⟩ := local_factor_bounds v hv h₆v
  have hU' : (∫ x, ‖cubic (u x)‖ ∂μ) ≤ V := by unfold V; linarith
  have hV' : (∫ x, ‖density (v x)‖ ∂μ) ≤ V := by unfold V; linarith
  have h := (middleInteraction_bound u v hu hv hAu hAv hBu hBv hδ).2
  have hf := local_factor_continuity u v hu hv h₆u h₆v hd
  have hdA : Integrable (fun x => ‖density (u x)-density (v x)‖) μ := (hAu.sub hAv).norm
  have hdB : Integrable (fun x => ‖cubic (u x)-cubic (v x)‖) μ := (hBu.sub hBv).norm
  rw [integral_add hdA hdB] at hf
  let eA := ∫ x, ‖density (u x)-density (v x)‖ ∂μ
  let eB := ∫ x, ‖cubic (u x)-cubic (v x)‖ ∂μ
  have eApos : 0 ≤ eA := integral_nonneg fun _ => norm_nonneg _
  have eBpos : 0 ≤ eB := integral_nonneg fun _ => norm_nonneg _
  have hh := add_le_add (mul_le_mul_of_nonneg_right hU' eApos)
    (mul_le_mul_of_nonneg_left hV' eBpos)
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ V * eA + eB * V := hh
    _ = V * (eA+eB) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hf hV

end HBL.TypeIIDynamicSelection.HartreeMiddle
#print axioms HBL.TypeIIDynamicSelection.HartreeMiddle.middleInteraction_bound

#print axioms HBL.TypeIIDynamicSelection.HartreeMiddle.local_factor_continuity

#print axioms HBL.TypeIIDynamicSelection.HartreeMiddle.middleInteraction_localL2
