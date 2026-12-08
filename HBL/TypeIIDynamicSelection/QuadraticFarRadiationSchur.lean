import HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
import Mathlib.MeasureTheory.Integral.Prod

/-! Weighted Schur bound for the far radiation term of the moving Hessian.
The kernel, including its integrable diagonal singularity, is the physical
radial logarithm. Both the product and the iterated integral are controlled. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity

abbrev window (L : ℝ) : Measure ℝ := volume.restrict (Ioo 0 L)

def kernel (r y : ℝ) := (r/y)*hartreeRadialLog r y

def amplitude (g : ℝ → ℂ) (r : ℝ) := r^2*‖g r‖

def integrand (g : ℝ → ℂ) (z : ℝ × ℝ) := kernel z.1 z.2*amplitude g z.1*amplitude g z.2

private theorem nn {r y : ℝ} (hr : 0 < r) (hy : 0 < y) : 0 ≤ row r y :=
  div_nonneg (hartreeRadialLog_nonneg _ _ hr hy) hy.le

/-- The near and far kernel estimates have the same row-integrable majorant. -/
theorem symmetric_kernel_bound {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    kernel r y + kernel y r ≤ 5*r*row r y+4 := by
  have hsym : hartreeRadialLog y r = hartreeRadialLog r y := by
    unfold hartreeRadialLog
    rw [add_comm y r,abs_sub_comm y r]
  have self : kernel r y = r*row r y := by unfold kernel row; ring
  rw [self]
  by_cases h : y ≤ 2*r
  · have k : y^2/r ≤ 4*r := by
      apply (div_le_iff₀ hr).2
      nlinarith only [pow_le_pow_left₀ hy.le h 2]
    have k' : kernel y r = (y^2/r)*row r y := by unfold kernel row; rw [hsym]; field_simp
    rw [k']
    linarith only [mul_le_mul_of_nonneg_right k (nn hr hy)]
  · have k := (radialLog_far_inv_bound r y hr (le_of_not_ge h)).2
    have b : kernel y r ≤ 4 := by
      unfold kernel
      rw [hsym]
      have u := (le_div_iff₀ hy).mp k
      calc
        _ = (hartreeRadialLog r y*y)/r := by ring
        _ ≤ 4 := (div_le_iff₀ hr).2 u
    linarith only [b,mul_nonneg hr.le (nn hr hy)]

private theorem restricted_row_bound {r L : ℝ} (hr : 0 < r) :
    Integrable (row r) (window L) ∧ (∫ y, row r y ∂window L) ≤ rowMass := by
  obtain ⟨hi,hm⟩ := row_integrable_mass hr
  have sub : Ioo (0:ℝ) L ⊆ Ioi 0 := fun _ h => h.1
  refine ⟨hi.mono_set sub,(setIntegral_mono_set hi ?_ (Eventually.of_forall sub)).trans_eq hm⟩
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy using nn hr hy

private theorem amplitude_square (g : ℝ → ℂ) (r : ℝ) :
    amplitude g r ^ 2 = r^4*‖g r‖^2 := by unfold amplitude; ring

/-- Product integrability and the quantitative inequality for the asymmetric
physical kernel. The input is precisely the finite moment J² of the field. -/
private theorem far_radiation_schur_measurable (g : ℝ → ℂ) {L : ℝ} (hL : 0 < L) (mg : Measurable g)
    (hJ : Integrable (fun r : ℝ => r^4*‖g r‖^2) (window L)) :
    Integrable (integrand g) ((window L).prod (window L)) ∧
      (∫ z, integrand g z ∂(window L).prod (window L)) ≤
        ((5*rowMass+4)*L)*(∫ r, r^4*‖g r‖^2 ∂window L) := by
  let μ := window L
  let H := fun r : ℝ => r^4*‖g r‖^2
  let B := (5*rowMass+4)*L
  let G := fun z : ℝ × ℝ => H z.1 * (5*L*row z.1 z.2+4)
  have mG : Measurable G := by unfold G H row hartreeRadialLog; fun_prop
  have mI : Measurable (integrand g) := by unfold integrand kernel amplitude hartreeRadialLog; fun_prop
  have pos : ∀ᵐ x : ℝ ∂μ, x ∈ Ioo 0 L := ae_restrict_mem measurableSet_Ioo
  have H0 (r : ℝ) : 0 ≤ H r := by unfold H; positivity
  have G0 {r y : ℝ} (hr : r ∈ Ioo (0:ℝ) L) (hy : y ∈ Ioo (0:ℝ) L) : 0 ≤ G (r,y) := by
    apply mul_nonneg (H0 r)
    have := nn hr.1 hy.1
    positivity
  have rows {r : ℝ} (hr : r ∈ Ioo (0:ℝ) L) :
      Integrable (fun y => G (r,y)) μ ∧ (∫ y, G (r,y) ∂μ) ≤ H r*B := by
    obtain ⟨ir,br⟩ := restricted_row_bound (L:=L) hr.1
    have ik : Integrable (fun _:ℝ => (4:ℝ)) μ := integrableOn_const (by simp)
    have irow := ir.const_mul (5*L)
    refine ⟨(irow.add ik).const_mul (H r),?_⟩
    change (∫ y, H r*(5*L*row r y+4) ∂μ) ≤ _
    rw [integral_const_mul,integral_add irow ik,integral_const_mul]
    have c : (∫ _ : ℝ, (4:ℝ) ∂μ) = L*4 := by
      change ∫ _ in Ioo (0:ℝ) L, (4:ℝ) = _
      rw [setIntegral_const,Real.volume_real_Ioo_of_le hL.le,sub_zero,smul_eq_mul]
    rw [c]
    apply mul_le_mul_of_nonneg_left _ (H0 _)
    dsimp [B]
    linarith only [mul_le_mul_of_nonneg_left br (by positivity : 0 ≤ 5*L)]
  have normrow {r : ℝ} (hr : r ∈ Ioo (0:ℝ) L) :
      (∫ y, ‖G (r,y)‖ ∂μ) = ∫ y, G (r,y) ∂μ :=
    integral_congr_ae (pos.mono (fun _ h => Real.norm_of_nonneg (G0 hr h)))
  have iG : Integrable G (μ.prod μ) := by
    apply (integrable_prod_iff mG.aestronglyMeasurable).2
    refine ⟨pos.mono (fun _ h => (rows h).1),?_⟩
    apply (hJ.mul_const B).mono' (mG.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    filter_upwards [pos] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),normrow hr]
    exact (rows hr).2
  have iS : Integrable (fun z => G z.swap) (μ.prod μ) := iG.swap
  let T := fun z : ℝ × ℝ => (G z+G z.swap)/2
  have iT : Integrable T (μ.prod μ) := (iG.add iS).div_const _
  have Gbound {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) L) (hy : y ∈ Ioo (0:ℝ) L) :
      kernel x y ≤ 5*L*row x y+4 ∧ kernel x y ≤ 5*L*row y x+4 := by
    have k0 := mul_nonneg (div_nonneg hy.1.le hx.1.le) (hartreeRadialLog_nonneg _ _ hy.1 hx.1)
    change 0 ≤ kernel y x at k0
    have hxy := symmetric_kernel_bound hx.1 hy.1
    have hyx := symmetric_kernel_bound hy.1 hx.1
    constructor
    · linarith only [hxy,k0,mul_le_mul_of_nonneg_right hx.2.le (nn hx.1 hy.1)]
    · linarith only [hyx,k0,mul_le_mul_of_nonneg_right hy.2.le (nn hy.1 hx.1)]
  have dom : ∀ᵐ z ∂μ.prod μ, ‖integrand g z‖ ≤ T z := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae pos,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae pos] with z hx hy
    obtain ⟨x,y⟩ := z
    change x ∈ Ioo 0 L at hx
    change y ∈ Ioo 0 L at hy
    have k0 := mul_nonneg (div_nonneg hx.1.le hy.1.le) (hartreeRadialLog_nonneg _ _ hx.1 hy.1)
    change 0 ≤ kernel x y at k0
    obtain ⟨bx,by'⟩ := Gbound hx hy
    have t₁ := mul_le_mul_of_nonneg_right bx (H0 x)
    have t₂ := mul_le_mul_of_nonneg_right by' (H0 y)
    have hsq := mul_nonneg k0 (sq_nonneg (amplitude g x-amplitude g y))
    have jx : (amplitude g x)^2 = H x := amplitude_square g x
    have jy : (amplitude g y)^2 = H y := amplitude_square g y
    unfold integrand
    have ax : 0 ≤ amplitude g x := by dsimp [amplitude]; positivity
    have ay : 0 ≤ amplitude g y := by dsimp [amplitude]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg k0 ax) ay)]
    change kernel x y * amplitude g x * amplitude g y ≤ (H x*(5*L*row x y+4)+H y*(5*L*row y x+4))/2
    rw [← jx] at t₁
    rw [← jy] at t₂
    rw [← jx,← jy]
    nlinarith only [t₁,t₂,hsq]
  have iI : Integrable (integrand g) (μ.prod μ) := iT.mono' mI.aestronglyMeasurable dom
  refine ⟨iI,?_⟩
  have bG : (∫ z, G z ∂μ.prod μ) ≤ B*∫r, H r ∂μ := by
    rw [integral_prod _ iG,mul_comm B,← integral_mul_const]
    exact integral_mono_ae iG.integral_prod_left (hJ.mul_const B) (pos.mono (fun _ h => (rows h).2))
  calc
    _ ≤ ∫ z, T z ∂μ.prod μ := integral_mono_ae iI iT (dom.mono (fun _ h => (le_abs_self _).trans h))
    _ = ∫ z, G z ∂μ.prod μ := by
      unfold T
      rw [integral_div,integral_add iG iS,integral_prod_swap]
      ring
    _ ≤ _ := bG

/-- The estimate only needs an almost-everywhere measurable representative
on the finite physical window. -/
theorem far_radiation_schur (g : ℝ → ℂ) {L : ℝ} (hL : 0 < L) (mg : AEMeasurable g (window L))
    (hJ : Integrable (fun r : ℝ => r^4*‖g r‖^2) (window L)) :
    Integrable (integrand g) ((window L).prod (window L)) ∧
      (∫ z, integrand g z ∂(window L).prod (window L)) ≤
        ((5*rowMass+4)*L)*(∫ r, r^4*‖g r‖^2 ∂window L) := by
  let μ := window L
  have ha := mg.ae_eq_mk
  have hA : (fun r : ℝ => r^4*‖g r‖^2) =ᵐ[μ] (fun r => r^4*‖mg.mk g r‖^2) :=
    ha.mono (fun r h => congrArg (fun z : ℂ => r^4*‖z‖^2) h)
  have hh : integrand g =ᵐ[μ.prod μ] integrand (mg.mk g) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae ha,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae ha] with z h1 h2
    change g z.1 = mg.mk g z.1 at h1
    change g z.2 = mg.mk g z.2 at h2
    unfold integrand amplitude
    rw [h1,h2]
  obtain ⟨hi,h⟩ := far_radiation_schur_measurable (mg.mk g) hL mg.measurable_mk (hJ.congr hA)
  exact ⟨hi.congr hh.symm,(integral_congr_ae hh).le.trans (h.trans_eq
    (by rw [integral_congr_ae hA]))⟩

/-- Fubini form of the physical far Hessian bound. -/
theorem far_radiation_iterated (g : ℝ → ℂ) {L : ℝ} (hL : 0 < L) (mg : AEMeasurable g (window L))
    (hJ : Integrable (fun r : ℝ => r^4*‖g r‖^2) (window L)) :
    (∫ r in Ioo (0:ℝ) L, ∫ y in Ioo (0:ℝ) L,
      ((r/y)*hartreeRadialLog r y)*(r^2*‖g r‖)*(y^2*‖g y‖)) ≤
      ((5*rowMass+4)*L)*(∫ r in Ioo (0:ℝ) L, r^4*‖g r‖^2) := by
  obtain ⟨hi,h⟩ := far_radiation_schur g hL mg hJ
  rwa [integral_prod _ hi] at h

/-- At a radiation radius L with ℓL ≤ d, the Hessian prefactor loses
only one factor of ℓ, yielding the order bℓ²J². -/
theorem weighted_far_radiation (g : ℝ → ℂ) {L b l d : ℝ} (hL : 0 < L)
    (hb : 0 ≤ b) (hscale : l*L ≤ d) (mg : AEMeasurable g (window L))
    (hl : 0 ≤ l) (hJ : Integrable (fun r : ℝ => r^4*‖g r‖^2) (window L)) :
    (b*l^3)*(∫ z, integrand g z ∂(window L).prod (window L)) ≤
      (5*rowMass+4)*(b*l^2)*(∫ r, r^4*‖g r‖^2 ∂window L)*d := by
  have h := (far_radiation_schur g hL mg hJ).2
  have hM : 0 ≤ 5*rowMass+4 := by linarith only [rowMass_nonneg]
  have hn : 0 ≤ ∫ r, r^4*‖g r‖^2 ∂window L := integral_nonneg (fun r => by positivity)
  have hw := mul_le_mul_of_nonneg_left hscale (mul_nonneg (mul_nonneg hM
    (mul_nonneg hb (sq_nonneg l))) hn)
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg hb (pow_nonneg hl 3))).trans
  linarith only [hw]

#print axioms weighted_far_radiation
#print axioms far_radiation_schur
#print axioms far_radiation_iterated
end HBL.TypeIIDynamicSelection.QuadraticFarRadiationSchur
