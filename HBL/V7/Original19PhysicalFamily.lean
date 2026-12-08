import HBL.V7.DotItem19.Original19LinearRealFamily
import HBL.V7.DotItem19.Original19CartesianLaplacian
import HBL.V7.Item19PhysicalRieszRow

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.Item19
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Item19RadialReturn HBL.V7.Item19PhysicalRieszRow

/-- The Euclidean operator on physical space. The explicit local coefficient
is the potential 3/(1+r²)² and the signed convolution uses Lebesgue measure. -/
def cartesianRealOperator (u : PhysicalRadialSpace3 → ℝ) (x : PhysicalRadialSpace3) : ℝ :=
  -Laplacian.laplacian u x - 3 * potential ‖x‖ * u x -
    4 * bubble ‖x‖ ^ 3 * (hartreeKappa * ∫ y : PhysicalRadialSpace3,
      physicalHartreeKernel (y-x) * (bubble ‖y‖ ^ 3 * u y))

/-- Null sets of positive radii lift to Lebesgue null sets in three dimensions. -/
theorem ae_physical_radius {P : ℝ → Prop} (hp : ∀ᵐ r ∂halfLineMeasure, P r) :
    ∀ᵐ x : PhysicalRadialSpace3, P ‖x‖ := by
  classical
  let f : ℝ → ℝ := fun r => if P r then 0 else 1
  have hzero : (fun r => r^2 * f r) =ᵐ[halfLineMeasure] 0 := by
    filter_upwards [hp] with r hr
    simp [f, hr]
  have hi : Integrable (fun r => r^2 * f r) halfLineMeasure :=
    (integrable_zero _ _ _).congr hzero.symm
  have hdim : Module.finrank ℝ PhysicalRadialSpace3 = 3 := by simp [PhysicalRadialSpace3]
  have hphys : Integrable (fun x : PhysicalRadialSpace3 => f ‖x‖) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure PhysicalRadialSpace3)).2
    simpa only [hdim, Nat.reduceSub, smul_eq_mul] using hi
  have hint : (∫ x : PhysicalRadialSpace3, f ‖x‖) = 0 := by
    rw [physicalRadial3_integral]
    have hz : (∫ r, r^2 * f r ∂halfLineMeasure) = 0 := by
      rw [integral_congr_ae hzero, integral_zero]
    rw [show (∫ r in Ioi (0:ℝ), r^2 * f r) = 0 from hz, mul_zero]
  have hnon : 0 ≤ fun x : PhysicalRadialSpace3 => f ‖x‖ := by
    intro x
    dsimp only [f]
    split <;> norm_num
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnon hphys).mp hint] with x hx
  by_contra hn
  simp [f, hn] at hx


/-- For the actual quadratic-logarithmic correction, the Cartesian
differential expression and the Lebesgue Hartree row solve the same
physical equation. -/
theorem normalized_cartesian_equation
    (χ h : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hz : ∀ t ≤ 1, χ t = 0)
    (hf : ∀ t ≥ 2, χ t = 1) (om ell σ : ℝ) (hs : σ ≤ 2)
    (hb : ZeroSlopeDirichlet h) (hw : InWeightedL2 (-σ) h) :
    let a := fun t => quadraticLogProfile χ om t + ell*(χ t*t) + h t
    let A := realRadialRepresentative a
    ContinuousOn A (Ici 0) →
    (∀ᵐ r ∂halfLineMeasure, radialRealOperator A r = om*bubble r) →
    ∀ᵐ x : PhysicalRadialSpace3,
      Integrable (fun y : PhysicalRadialSpace3 => physicalHartreeKernel (y-x) *
        (bubble ‖y‖ ^ 3 * A ‖y‖)) volume ∧
      cartesianRealOperator (fun y => A ‖y‖) x = om*bubble ‖x‖ := by
  let a := fun t => quadraticLogProfile χ om t + ell*(χ t*t) + h t
  let A := realRadialRepresentative a
  intro hcont he
  have hrep (t : ℝ) (ht : 0 < t) : A t = a t/t :=
    Function.update_of_ne ht.ne' _ _
  obtain ⟨hd,hdd⟩ := original19_correction_physical_data χ h hχ hz om ell hb
  have hpos : ∀ᵐ r ∂halfLineMeasure, 0 < r := ae_restrict_mem (μ := volume) measurableSet_Ioi
  filter_upwards [ae_physical_radius hdd,ae_physical_radius he,ae_physical_radius hpos]
    with x hdx hex hr
  have hx0 : x ≠ 0 := norm_pos_iff.mp hr
  obtain ⟨hi,hrow⟩ := normalized_quadratic_cartesian_row χ h A hχ hz hf om ell σ hs
    hw hcont hrep x hx0
  refine ⟨hi,?_⟩
  change cartesianRealOperator (fun y => A ‖y‖) x = om*bubble ‖x‖
  unfold cartesianRealOperator
  rw [cartesian_laplacian_radial A hd x hx0 hdx,hrow,← hex]
  unfold radialRealOperator radialLaplacian
  rw [radialHartreePotential_bubble_four hr]
  have hV : potential ‖x‖ = 3 * bubble ‖x‖^4 := by
    unfold potential
    rw [show bubble ‖x‖^4 = (bubble ‖x‖^2)^2 by ring,bubble_sq,inv_pow]
    ring
  rw [hV]
  ring

/-- A single normalized profile generates the entire real family in
three-dimensional space. The tail, flux, and integral realization use
the same representatives and the same constants. -/
theorem original19_cartesian_real_family
    (χ ζ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hz : ∀ r ≤ 1, χ r = 0) (hf : ∀ r ≥ 2, χ r = 1)
    (hζc : Continuous ζ) (hζs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonancePlus r ∂halfLineMeasure) ≠ 0)
    (σ : ℝ) (hlo : 3/2 < σ) (hhi : σ < 2) :
    ∃ (h₁ : ℝ → ℝ) (d₁ : ℝ), ∀ om : ℝ,
      let h := fun r => om*h₁ r
      let ell := realEll χ om
      let a := fun r => quadraticLogProfile χ om r + ell*(χ r*r) + h r
      let a₁ := fun r => quadraticLogProfile χ 1 r + realEll χ 1*(χ r*r) + h₁ r
      let A := realRadialRepresentative a
      ell = om*realEll χ 1 ∧ a = (fun r => om*a₁ r) ∧
      A = (fun r => om*realRadialRepresentative a₁ r) ∧
      ZeroSlopeDirichlet h ∧ InWeightedL2 (-σ) h ∧
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
      IntegrableOn (fun r => resonancePlus r*quadraticLogResidual χ om r) (Ioi 0) ∧
      ell = 2*(∫ r in Ioi (0:ℝ), resonancePlus r*quadraticLogResidual χ om r) ∧
      (∀ᵐ x : PhysicalRadialSpace3,
        Integrable (fun y : PhysicalRadialSpace3 => physicalHartreeKernel (y-x) *
          (bubble ‖y‖^3 * A ‖y‖)) volume ∧
        cartesianRealOperator (fun y => A ‖y‖) x = om*bubble ‖x‖) ∧
      ContinuousOn A (Ici 0) ∧
      Tendsto (fun r => r^2*deriv A r) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun r => a r-(-om/2*r^2+ell*r-5*om*Real.log r))
        atTop (𝓝 (om*d₁)) ∧
      Tendsto (fun r => r*(a r-(-om/2*r^2+ell*r-5*om*Real.log r+om*d₁)))
        atTop (𝓝 (hartreeKappa*om*Real.pi^3-9*ell/2)) := by
  obtain ⟨h₁,d₁,hfamily⟩ := original19_linear_real_family χ ζ hχ hz hf hζc hζs hζ σ hlo hhi
  refine ⟨h₁,d₁,?_⟩
  intro om
  obtain ⟨hE,ha,hA,hb,hw,hn,hi,hell,_,hRad,hCont,hFlux,hTail,hRef⟩ := hfamily om
  have h3 := normalized_cartesian_equation χ (fun r => om*h₁ r) hχ hz hf om
    (realEll χ om) σ hhi.le hb hw hCont hRad
  exact ⟨hE,ha,hA,hb,hw,hn,hi,hell,h3,hCont,hFlux,hTail,hRef⟩

#print axioms ae_physical_radius
#print axioms normalized_cartesian_equation
#print axioms original19_cartesian_real_family
end HBL.V7.Item19
