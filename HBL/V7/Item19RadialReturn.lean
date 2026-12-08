import HBL.V7.GeneralAffineWeightedSource
import HBL.MonopoleRadialLinearization

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace HBL.V7.Item19RadialReturn
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole

/-- Local superposition needs differentiability only at strictly positive
radii; a Dirichlet representative need not have a smooth extension
to the negative half-line. -/
theorem hPlus_add_positive (p h : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hp : ∀ x, 0 < x → DifferentiableAt ℝ p x)
    (hh : ∀ x, 0 < x → DifferentiableAt ℝ h x)
    (hpd : DifferentiableAt ℝ (deriv p) r)
    (hhd : DifferentiableAt ℝ (deriv h) r)
    (ip : IntegrableOn (fun t => hartreeKernel r t*p t) (Ioi 0))
    (ih : IntegrableOn (fun t => hartreeKernel r t*h t) (Ioi 0)) :
    hPlusApply (fun x => p x+h x) r = hPlusApply p r+hPlusApply h r := by
  have hd : deriv (fun x => p x+h x) =ᶠ[𝓝 r] fun x => deriv p x+deriv h x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact ((hp x hx).hasDerivAt.add (hh x hx).hasDerivAt).deriv
  have hdd := ((hpd.hasDerivAt.add hhd.hasDerivAt).congr_of_eventuallyEq hd).deriv
  have hn : nonlocalApply (fun x => p x+h x) r = nonlocalApply p r+nonlocalApply h r := by
    unfold nonlocalApply
    simp only [mul_add]
    exact integral_add ip ih
  unfold hPlusApply
  rw [hdd,hn]
  ring

/-- The normalized angular integral is the actual Hartree row, not a
substitute local potential. Its identity is independent of the choice
of correction. -/
theorem nonlocal_radial_conjugacy (a : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    nonlocalApply a r =
      4*r*bubble r^3*
        radialHartreePotential (fun t => bubble t^3*(a t/t)) r := by
  let C := 8*Real.pi*hartreeKappa*bubble r^3
  let f : ℝ → ℝ := fun t => t*hartreeRadialLog r t*(bubble t^3*(a t/t))
  have he : (fun t => hartreeKernel r t*a t) =ᵐ[halfLineMeasure]
      (fun t => C*f t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    unfold hartreeKernel C f hartreeRadialLog
    field_simp [ht0.ne']
    <;> ring
  unfold nonlocalApply
  rw [integral_congr_ae he,integral_const_mul]
  unfold radialHartreePotential C f
  field_simp [hr.ne']
  <;> ring

/-- Radial expression of the true real linearized Hartree operator.
This is the positive-radius expression; the Cartesian distributional
lift through the origin is a separate obligation. -/
def radialRealOperator (a : ℝ → ℝ) (r : ℝ) : ℝ :=
  -radialLaplacian a r -
    3*radialHartreePotential (fun t => bubble t^4) r*bubble r^2*a r -
    4*radialHartreePotential (fun t => bubble t^3*a t) r*bubble r^3

theorem radial_real_operator_conjugacy (a : ℝ → ℝ)
    (ha : ∀ x, 0 < x → DifferentiableAt ℝ a x)
    {r : ℝ} (hr : 0 < r) (had : DifferentiableAt ℝ (deriv a) r) :
    radialRealOperator (fun t => a t/t) r = hPlusApply a r/r := by
  have hV : potential r = 3*bubble r^4 := by
    unfold potential
    rw [show bubble r^4 = (bubble r^2)^2 by ring,bubble_sq,inv_pow]
    ring
  unfold radialRealOperator hPlusApply
  rw [radialLaplacian_div_radius a ha hr had,radialHartreePotential_bubble_four hr,
    hV,nonlocal_radial_conjugacy a hr]
  field_simp [hr.ne']
  <;> ring

/-- Exact reconstruction of the unit source and passage to the radial
equation on the same representative, almost everywhere on positive
radii. The hypotheses are precisely the remaining regularity and row
integrability interfaces. -/
theorem unit_real_radial_return (p h : ℝ → ℝ)
    (hp : ∀ x, 0 < x → DifferentiableAt ℝ p x)
    (hh : ∀ x, 0 < x → DifferentiableAt ℝ h x)
    (hpd : ∀ x, 0 < x → DifferentiableAt ℝ (deriv p) x)
    (hhd : ∀ᵐ r ∂halfLineMeasure, DifferentiableAt ℝ (deriv h) r)
    (ip : ∀ r, 0 < r → IntegrableOn (fun t => hartreeKernel r t*p t) (Ioi 0))
    (ih : ∀ r, 0 < r → IntegrableOn (fun t => hartreeKernel r t*h t) (Ioi 0))
    (he : ∀ᵐ r ∂halfLineMeasure, hPlusApply h r = resonanceMinus r-hPlusApply p r) :
    (∀ᵐ r ∂halfLineMeasure, hPlusApply (fun x => p x+h x) r = resonanceMinus r) ∧
    (∀ᵐ r ∂halfLineMeasure, radialRealOperator (fun x => (p x+h x)/x) r = bubble r) := by
  have hsum : ∀ x, 0 < x → DifferentiableAt ℝ (fun y => p y+h y) x :=
    fun x hx => (hp x hx).add (hh x hx)
  have ha : ∀ᵐ r ∂halfLineMeasure, hPlusApply (fun x => p x+h x) r = resonanceMinus r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,hhd,he] with r hr hd hs
    have hr0 : 0 < r := hr
    rw [hPlus_add_positive p h hr0 hp hh (hpd r hr0) hd (ip r hr0) (ih r hr0),hs]
    ring
  refine ⟨ha,?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,hhd,ha] with r hr hd hs
  have hr0 : 0 < r := hr
  have hde : deriv (fun x => p x+h x) =ᶠ[𝓝 r] fun x => deriv p x+deriv h x := by
    filter_upwards [Ioi_mem_nhds hr0] with x hx
    exact ((hp x hx).hasDerivAt.add (hh x hx).hasDerivAt).deriv
  have h2 := (((hpd r hr0).hasDerivAt.add hd.hasDerivAt).congr_of_eventuallyEq hde).differentiableAt
  rw [radial_real_operator_conjugacy (fun x => p x+h x) hsum hr0 h2,hs,resonanceMinus_def]
  field_simp [hr0.ne']

#print axioms hPlus_add_positive
#print axioms nonlocal_radial_conjugacy
#print axioms radial_real_operator_conjugacy
#print axioms unit_real_radial_return
end HBL.V7.Item19RadialReturn
