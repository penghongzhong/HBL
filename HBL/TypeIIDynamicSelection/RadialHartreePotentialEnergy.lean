import HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The focusing Hartree potential energy of a time-dependent radial field
has first variation equal to the original radial Hartree force. The actual
symmetric logarithmic kernel is used throughout. The angular factor 4π
is suppressed on both sides. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity

abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)
def kernel (z : ℝ × ℝ) : ℝ := 2*Real.pi*hartreeKappa*z.1*z.2*hartreeRadialLog z.1 z.2
def envelope (E : ℝ → ℝ) (z : ℝ × ℝ) := |kernel z| * E z.1 ^ 4 * E z.2 ^ 4
def potentialEnergy (v : ℝ → ℂ) : ℝ :=
  -(1/8 : ℝ) * ∫ z, kernel z * ‖v z.1‖^4 * ‖v z.2‖^4 ∂rayMeasure.prod rayMeasure

private theorem kernel_symm (z : ℝ × ℝ) : kernel z.swap = kernel z := by
  unfold kernel hartreeRadialLog
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [abs_sub_comm z.2 z.1,add_comm z.2 z.1]
  ring

@[fun_prop] private theorem measurable_kernel : Measurable kernel := by
  unfold kernel hartreeRadialLog
  fun_prop

/-- The explicit logarithmic row controls a full-space double integral.
The weights on the one-variable envelope permit both endpoints of the ray. -/
theorem envelope_integrable {E : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hE : Measurable E)
    (hp : ∀ y > 0, y^2 * E y^4 ≤ B)
    (hi : Integrable (fun r => r*E r^4) rayMeasure) :
    Integrable (envelope E) (rayMeasure.prod rayMeasure) := by
  let A := fun r : ℝ => |2*Real.pi*hartreeKappa| * B * (r*E r^4)
  have hA : Integrable A rayMeasure := hi.const_mul _
  let G := fun z : ℝ × ℝ => A z.1 * row z.1 z.2
  have hG : Measurable G := by
    unfold G A row hartreeRadialLog
    fun_prop
  have H : ∀ᵐ y : ℝ ∂rayMeasure, 0 < y := ae_restrict_mem measurableSet_Ioi
  have ha (x : ℝ) (hx : 0 < x) : 0 ≤ A x := by unfold A; positivity
  have hs (x : ℝ) (hx : 0 < x) : ∀ᵐ y ∂rayMeasure, 0 ≤ row x y := by
    filter_upwards [H] with y hy
    exact div_nonneg (hartreeRadialLog_nonneg _ _ hx hy) hy.le
  have hGi : Integrable G (rayMeasure.prod rayMeasure) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).2
    constructor
    · filter_upwards [H] with r hr
      change Integrable (fun y => A r * row r y) rayMeasure
      exact (row_integrable_mass hr).1.const_mul (A r)
    · apply (hA.mul_const rowMass).congr
      filter_upwards [H] with x hx
      change A x * rowMass = ∫ y, ‖A x * row x y‖ ∂rayMeasure
      calc
        _ = ∫ y, A x * row x y ∂rayMeasure := by rw [integral_const_mul,(row_integrable_mass hx).2,rowMass]
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hs x hx] with y hy
          exact (Real.norm_of_nonneg (mul_nonneg (ha x hx) hy)).symm
  apply hGi.mono'
  · unfold envelope
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=rayMeasure) (ν:=rayMeasure)).ae H,
        (Measure.quasiMeasurePreserving_snd (μ:=rayMeasure) (ν:=rayMeasure)).ae H] with z hx hy
    have hx' : 0 < z.1 := hx
    have hy' : 0 < z.2 := hy
    have hL := hartreeRadialLog_nonneg _ _ hx' hy'
    have hk : |kernel z| = |2*Real.pi*hartreeKappa| * z.1 * z.2 * hartreeRadialLog z.1 z.2 := by
      unfold kernel
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos hx',abs_of_pos hy',abs_of_nonneg hL]
    unfold envelope G A row
    rw [Real.norm_of_nonneg (by positivity),hk]
    calc
      _ = (|2*Real.pi*hartreeKappa| * (z.1*E z.1^4) * (hartreeRadialLog z.1 z.2 / z.2)) *
          (z.2^2*E z.2^4) := by field_simp
      _ ≤ (|2*Real.pi*hartreeKappa| * (z.1*E z.1^4) * (hartreeRadialLog z.1 z.2 / z.2)) * B :=
        mul_le_mul_of_nonneg_left (hp _ hy') (by positivity)
      _ = _ := by ring

def half (v w : ℝ → ℂ) (z : ℝ × ℝ) :=
  kernel z * (‖v z.1‖^2 * ⟪v z.1,w z.1⟫_ℝ) * ‖v z.2‖^4

theorem half_meas {v w : ℝ → ℂ} (hv : Measurable v) (hw : Measurable w) :
    Measurable (half v w) := by
  unfold half
  fun_prop

theorem half_bound {v w : ℝ → ℂ} {E : ℝ → ℝ}
    (hv : ∀ r, ‖v r‖ ≤ E r) (hw : ∀ r, ‖w r‖ ≤ E r) (z : ℝ × ℝ) :
    ‖half v w z‖ ≤ envelope E z := by
  unfold half envelope
  rw [norm_mul,norm_mul,norm_mul,Real.norm_eq_abs (kernel z),
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by positivity : 0 ≤ ‖v z.2‖^4)]
  calc
    _ ≤ |kernel z| * ((E z.1)^2 * ((E z.1)*(E z.1))) * (E z.2)^4 := by
      have hd : ‖⟪v z.1,w z.1⟫_ℝ‖ ≤ E z.1 * E z.1 :=
        (norm_inner_le_norm _ _).trans (mul_le_mul (hv _) (hw _) (norm_nonneg _) ((norm_nonneg _).trans (hv _)))
      have ho : 0 ≤ E z.1 := (norm_nonneg _).trans (hv _)
      gcongr <;> first | positivity | exact hv _
    _ = _ := by ring

theorem quartic_jet {v : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt v d t) :
    HasDerivAt (fun x => ‖v x‖^4) (4*(‖v t‖^2*⟪v t,d⟫_ℝ)) t := by
  convert h.norm_sq.pow 2 using 1
  · funext x
    simp
    ring
  · norm_num
    ring

theorem half_force_row (v w : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ y, half v w (r,y) ∂rayMeasure) = r^2 * ⟪complexRadialHartreeNonlinearity v r,w r⟫_ℝ := by
  have hN : complexRadialHartreeNonlinearity v r =
      (radialHartreePotential (fun y => ‖v y‖^4) r * ‖v r‖^2) • v r := by
    simp [complexRadialHartreeNonlinearity,Complex.real_smul,mul_assoc]
  rw [hN,real_inner_smul_left,radialHartreePotential]
  let G := fun y : ℝ => y*hartreeRadialLog r y * ‖v y‖^4
  let c : ℝ := (2*Real.pi*hartreeKappa*r)*(‖v r‖^2*⟪v r,w r⟫_ℝ)
  have hh (y : ℝ) : half v w (r,y) = c * G y := by dsimp [half,kernel,G,c]; ring
  simp_rw [hh,integral_const_mul]
  dsimp [G,c]
  have hn : r ≠ 0 := (show 0 < r from hr).ne'
  field_simp

theorem half_as_force (v w : ℝ → ℂ)
    (h : Integrable (half v w) (rayMeasure.prod rayMeasure)) :
    (∫ z, half v w z ∂rayMeasure.prod rayMeasure) =
      ∫ r in Ioi (0:ℝ), r^2 * ⟪complexRadialHartreeNonlinearity v r,w r⟫_ℝ := by
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  exact half_force_row v w hr

theorem force_integrable {v w : ℝ → ℂ} (hh : Integrable (half v w) (rayMeasure.prod rayMeasure)) :
    Integrable (fun r => r^2 * ⟪complexRadialHartreeNonlinearity v r,w r⟫_ℝ) rayMeasure := by
  apply hh.integral_prod_left.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  exact half_force_row v w hr

/-- A first variation with no derivative of the radial potential supplied as
an assumption. The two symmetric density contributions combine into the
same physical Hartree multiplier, with the exact factor 1/8. -/
theorem potential_energy_derivative {v v' : ℝ → ℝ → ℂ} {t : ℝ} {J : Set ℝ} (ht : J ∈ 𝓝 t)
    {E : ℝ → ℝ} (hE : Integrable (envelope E) (rayMeasure.prod rayMeasure))
    (hmeas : ∀ s ∈ J, Measurable (v s)) (h'meas : Measurable (v' t))
    (hV : ∀ s ∈ J, ∀ r, ‖v s r‖ ≤ E r) (hD : ∀ s ∈ J, ∀ r, ‖v' s r‖ ≤ E r)
    (hd : ∀ s ∈ J, ∀ r, HasDerivAt (fun a => v a r) (v' s r) s) :
    HasDerivAt (fun a => potentialEnergy (v a))
      (-(∫ r in Ioi (0:ℝ), r^2 * ⟪complexRadialHartreeNonlinearity (v t) r,v' t r⟫_ℝ)) t := by
  let F := fun (a : ℝ) (z : ℝ × ℝ) => kernel z * ‖v a z.1‖^4 * ‖v a z.2‖^4
  let dF := fun (a : ℝ) (z : ℝ × ℝ) => 4*(half (v a) (v' a) z + half (v a) (v' a) z.swap)
  have hJ := mem_of_mem_nhds ht
  have hme (a : ℝ) (ha : a ∈ J) : Measurable (F a) := by
    have hv := hmeas a ha
    unfold F
    fun_prop
  have hFi : Integrable (F t) (rayMeasure.prod rayMeasure) := by
    apply hE.mono' (hme _ hJ).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    unfold F envelope
    rw [norm_mul,norm_mul,Real.norm_eq_abs (kernel z),
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖v t z.1‖^4),
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖v t z.2‖^4)]
    gcongr <;> exact hV _ hJ _
  have hhalf := half_meas (hmeas t hJ) h'meas
  have hdi : Measurable (dF t) := measurable_const.mul (hhalf.add (hhalf.comp measurable_swap))
  have hds (a : ℝ) (ha : a ∈ J) (z : ℝ × ℝ) :
      HasDerivAt (fun s => F s z) (dF a z) a := by
    have hh := (((quartic_jet (hd _ ha z.1)).const_mul (kernel z)).mul (quartic_jet (hd _ ha z.2)))
    apply hh.congr_deriv
    dsimp [dF,half]
    rw [kernel_symm]
    ring
  have hdom (a : ℝ) (ha : a ∈ J) (z : ℝ × ℝ) : ‖dF a z‖ ≤ 8 * envelope E z := by
    have h1 := half_bound (hV _ ha) (hD _ ha) z
    have h2 := half_bound (hV _ ha) (hD _ ha) z.swap
    have hs : envelope E z.swap = envelope E z := by
      unfold envelope
      rw [kernel_symm]
      simp only [Prod.fst_swap,Prod.snd_swap]
      ring
    rw [hs] at h2
    calc
      _ ≤ 4*(‖half (v a) (v' a) z‖+‖half (v a) (v' a) z.swap‖) := by
        unfold dF
        rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
        gcongr
        apply norm_add_le
      _ ≤ _ := by linarith
  obtain ⟨_, hmain⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=rayMeasure.prod rayMeasure) ht (Filter.Eventually.mono ht fun a ha => (hme a ha).aestronglyMeasurable)
    hFi hdi.aestronglyMeasurable (Eventually.of_forall fun z a ha => hdom a ha z)
    (hE.const_mul 8) (Eventually.of_forall fun z a ha => hds a ha z)
  have hh : Integrable (half (v t) (v' t)) (rayMeasure.prod rayMeasure) :=
    hE.mono' hhalf.aestronglyMeasurable (Eventually.of_forall (half_bound (hV _ hJ) (hD _ hJ)))
  apply (hmain.const_mul (-(1/8 : ℝ))).congr_deriv
  unfold dF
  have hh2 : Integrable (fun z => half (v t) (v' t) (Prod.swap z)) (rayMeasure.prod rayMeasure) := hh.swap
  rw [integral_const_mul,integral_add hh hh2,integral_prod_swap,half_as_force _ _ hh]
  ring

/-- Nonlocal part of the focusing Bregman energy at the reference v. -/
def relativePotential (v g : ℝ → ℂ) : ℝ :=
  potentialEnergy (fun r => v r + g r) - potentialEnergy v +
    ∫ r in Ioi (0:ℝ), r^2 * ⟪complexRadialHartreeNonlinearity v r,g r⟫_ℝ

/-- The error variation of the true nonlocal Bregman energy is the
difference of the two full Hartree nonlinearities in the lens Hamiltonian. -/
theorem relative_potential_error_derivative (v : ℝ → ℂ) (hv : Measurable v)
    {g g' : ℝ → ℝ → ℂ} {t : ℝ} {J : Set ℝ} (ht : J ∈ 𝓝 t)
    {E : ℝ → ℝ} (hE : Integrable (envelope E) (rayMeasure.prod rayMeasure))
    (hg : ∀ a ∈ J, Measurable (g a)) (hg' : Measurable (g' t))
    (hvE : ∀ r, ‖v r‖ ≤ E r)
    (hgE : ∀ a ∈ J, ∀ r, ‖g a r‖ ≤ E r)
    (htot : ∀ a ∈ J, ∀ r, ‖v r + g a r‖ ≤ E r)
    (hdE : ∀ a ∈ J, ∀ r, ‖g' a r‖ ≤ E r)
    (hd : ∀ a ∈ J, ∀ r, HasDerivAt (fun x => g x r) (g' a r) a) :
    HasDerivAt (fun a => relativePotential v (g a))
      (-(∫ r in Ioi (0:ℝ), r^2 *
         ⟪complexRadialHartreeNonlinearity (fun y => v y + g t y) r -
           complexRadialHartreeNonlinearity v r,g' t r⟫_ℝ)) t := by
  have htJ := mem_of_mem_nhds ht
  let W (a r : ℝ) := v r + g a r
  have hW (a : ℝ) (ha : a ∈ J) : Measurable (W a) := hv.add (hg a ha)
  have hTot := potential_energy_derivative (v:=W) ht hE hW hg' htot hdE
    (fun a ha r => (hd a ha r).const_add (v r))
  let b (a r : ℝ) := r^2 * ⟪complexRadialHartreeNonlinearity v r, g a r⟫_ℝ
  let db (a r : ℝ) := r^2 * ⟪complexRadialHartreeNonlinearity v r,g' a r⟫_ℝ
  let F (a : ℝ) := half v (g a)
  let dF (a : ℝ) := half v (g' a)
  have hFi (a : ℝ) (ha : a ∈ J) : Integrable (F a) (rayMeasure.prod rayMeasure) :=
    hE.mono' (half_meas hv (hg a ha)).aestronglyMeasurable (Eventually.of_forall (half_bound hvE (hgE a ha)))
  have hdi : Integrable (dF t) (rayMeasure.prod rayMeasure) :=
    hE.mono' (half_meas hv hg').aestronglyMeasurable (Eventually.of_forall (half_bound hvE (hdE t htJ)))
  have htest (a : ℝ) (ha : a ∈ J) (z : ℝ × ℝ) :
      HasDerivAt (fun s => F s z) (dF a z) a := by
    have hlin := (innerSL ℝ (v z.1)).hasFDerivAt.comp_hasDerivAt a (hd a ha z.1)
    exact (((hlin.const_mul (‖v z.1‖^2)).const_mul (kernel z)).mul_const (‖v z.2‖^4))
  obtain ⟨_,hpair⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=rayMeasure.prod rayMeasure)
    ht (Filter.Eventually.mono ht fun a ha => (hFi a ha).aestronglyMeasurable) (hFi t htJ)
    hdi.aestronglyMeasurable (Eventually.of_forall fun z a ha => half_bound hvE (hdE a ha) z)
    hE (Eventually.of_forall fun z a ha => htest a ha z)
  have hrow : HasDerivAt (fun a => ∫ r, b a r ∂rayMeasure) (∫ r, db t r ∂rayMeasure) t := by
    have h0 : (∫ z, dF t z ∂rayMeasure.prod rayMeasure) = ∫ r, db t r ∂rayMeasure :=
      half_as_force v (g' t) hdi
    rw [h0] at hpair
    apply hpair.congr_of_eventuallyEq
    filter_upwards [ht] with a ha
    exact (half_as_force v (g a) (hFi a ha)).symm
  have hcur : Integrable (half (W t) (g' t)) (rayMeasure.prod rayMeasure) :=
    hE.mono' (half_meas (hW t htJ) hg').aestronglyMeasurable (Eventually.of_forall (half_bound (htot t htJ) (hdE t htJ)))
  apply ((hTot.sub_const (potentialEnergy v)).add hrow).congr_deriv
  have hsplit : (∫ r in Ioi (0:ℝ), r^2 *
         ⟪complexRadialHartreeNonlinearity (W t) r - complexRadialHartreeNonlinearity v r, g' t r⟫_ℝ) =
    (∫ r in Ioi (0:ℝ), r^2 * ⟪complexRadialHartreeNonlinearity (W t) r, g' t r⟫_ℝ) -
    ∫ r, db t r ∂rayMeasure := by
    simp only [inner_sub_left,mul_sub]
    exact integral_sub (force_integrable hcur) (force_integrable hdi)
  change _ = -(∫ r in Ioi (0:ℝ), r^2 * ⟪complexRadialHartreeNonlinearity (W t) r -
    complexRadialHartreeNonlinearity v r,g' t r⟫_ℝ)
  rw [hsplit]
  ring

#print axioms relative_potential_error_derivative
#print axioms envelope_integrable
#print axioms potential_energy_derivative
end HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
