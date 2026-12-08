import HBL.TypeIIDynamicSelection.QuadraticPotentialJet
import HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity

/-! The physical potential of the full matched field and its spatial derivative,
from primitive bounds on the two real components of the field. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticMatchedPotential
open HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection.QuadraticPotentialJet
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity

private theorem radiation_fourth {y : ℝ} (hy : 0 < y) :
    radiationWeight y^4 ≤ densityProfile 1 y := by
  have h : y^4 ≤ (1+y^2)^2 := by nlinarith [sq_nonneg y]
  unfold radiationWeight densityProfile
  rw [div_pow,one_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ ≤ (1+y^2)^2*(1+y^2)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

private theorem background_jet (h : ℝ → ℝ) {C y : ℝ} (hy : 0 < y)
    (hd : DifferentiableAt ℝ h y) (hb : firstOrder h y ≤ C*radiationWeight y) :
    |h y^4|+|y*deriv (fun x => h x^4) y| ≤ C^4*densityProfile 1 y := by
  have p := pow_le_pow_left₀ (show 0 ≤ firstOrder h y from add_nonneg (abs_nonneg _) (abs_nonneg _)) hb 4
  rw [deriv_fun_pow hd,abs_pow]
  have e : |y*((4:ℝ)*h y^3*deriv h y)| = 4*|h y|^3*|y*deriv h y| := by
    rw [show y*((4:ℝ)*h y^3*deriv h y) = 4*h y^3*(y*deriv h y) by ring,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]
  change |h y|^4+|y*((4:ℝ)*h y^3*deriv h y)| ≤ _
  rw [e]
  calc
    _ ≤ firstOrder h y^4 := by
      unfold firstOrder
      have := mul_nonneg (abs_nonneg (h y)) (pow_nonneg (abs_nonneg (y*deriv h y)) 3)
      nlinarith [sq_nonneg (|h y| * |y*deriv h y|),sq_nonneg (|y*deriv h y|^2)]
    _ ≤ _ := p.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (radiation_fourth hy) (by positivity))

def physicalPotential (v : ℝ → ℂ) := radialHartreePotential (fun y => ‖v y‖^4)
def backgroundPotential (h : ℝ → ℝ) := radialHartreePotential (fun y => h y^4)

/-- All source hypotheses concern the physical field itself. There is no
Hartree potential bound or Hartree potential derivative in the inputs. -/
theorem matched_physical_potential (v : ℝ → ℂ) (h K : ℝ → ℝ) {l R A C : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hlR : l ≤ R) (hR : R^2 ≤ A*Real.sqrt l) (mv : Measurable v) (mh : Measurable h)
    (ha : ∀ y, 0 < y → DifferentiableAt ℝ (fun x => (v x).re) y)
    (hb : ∀ y, 0 < y → DifferentiableAt ℝ (fun x => (v x).im) y)
    (hh : ∀ y, 0 < y → DifferentiableAt ℝ h y)
    (hK : ∀ y, 0 < y → DifferentiableAt ℝ K y)
    (hprof : ∀ y, 0 < y → firstOrder h y ≤ C*radiationWeight y)
    (hkprof : ∀ y, 0 < y → firstOrder K y ≤ C*radiationWeight y)
    (hinner : ∀ y, 0 < y → y ≤ R →
      firstOrder (fun x => (v x).re) y ≤ C*bubble l y ∧
      firstOrder (fun x => (v x).im) y ≤ C*bubble l y)
    (houter : ∀ y, R < y → firstOrder (fun x => (v x).re) y ≤ C*(Real.sqrt l/y) ∧
      (fun x => (v x).im) =ᶠ[𝓝 y] fun x => h x+l*K x) {r : ℝ} (hr : 0 < r) :
    let D := 6*((3+A)*C)^4 * potentialEnvelope l r
    DifferentiableAt ℝ (physicalPotential v) r ∧ DifferentiableAt ℝ (backgroundPotential h) r ∧
    |physicalPotential v r-backgroundPotential h r| ≤ D ∧
    |r*(deriv (physicalPotential v) r-deriv (backgroundPotential h) r)| ≤ D ∧
    |backgroundPotential h r| ≤ 3*C^4/(1+r^2) ∧
    |r*deriv (backgroundPotential h) r| ≤ 3*C^4/(1+r^2) := by
  have norm4 (y : ℝ) : ‖v y‖^4 = ((v y).re^2+(v y).im^2)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.sq_norm,Complex.normSq_apply]
    ring
  have dnorm (y : ℝ) (hy : 0 < y) : DifferentiableAt ℝ (fun x => ‖v x‖^4) y := by
    simp only [norm4]
    exact (((ha y hy).pow 2).add ((hb y hy).pow 2)).pow 2
  apply physical_potential_difference hl (mv.norm.pow_const 4) (mh.pow_const 4)
    dnorm (fun y hy => (hh y hy).pow 4) _ _ hr
  · intro y hy
    exact matched_density_first_order_bound v h K hl hl1 hy hC hA hlR hR
      (ha y hy) (hb y hy) (hh y hy) (hK y hy) (hprof y hy) (hkprof y hy)
      (hinner y hy) (houter y)
  · intro y hy
    exact background_jet h hy (hh y hy) (hprof y hy)

#print axioms matched_physical_potential
end HBL.TypeIIDynamicSelection.QuadraticMatchedPotential
