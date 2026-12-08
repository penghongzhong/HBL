import HBL.TypeIIDynamicSelection.QuadraticFiniteFlowExistence
import HBL.TypeIIDynamicSelection.QuadraticTerminalBudget

/-! Passage from a matched physical approximate field and reduced-energy
estimates on its finite exact perturbations to quadratic blowup. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticPhysicalFlowExistence
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticFiniteTube
open QuadraticShootingLimit QuadraticFiniteFlowSelection QuadraticFiniteFlowExistence
open QuadraticLensTube QuadraticLensDynamics QuadraticTrapCoercivity QuadraticTerminalBudget
open QuadraticTerminalRadiation QuadraticCentralPotential
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
def clock (T t : ℝ) := (3*(T-t)^3)⁻¹
def inverseWidth (T t : ℝ) := ((T-t)^2)⁻¹

theorem clock_mono {T u t : ℝ} (hu : u≤t) (ht : t<T) : clock T u ≤ clock T t := by
  unfold clock
  apply inv_anti₀ (by positivity [sub_pos.mpr ht])
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (sub_nonneg.mpr ht.le) (by linarith) 3

/-- One compact matched radiation works for all late exact finite flows.
The clock at the initial time already exceeds S, so the physical estimates
control the entire trapped interval of every member of the family. -/
theorem existence_from_physical_finite_flows (A B : ℝ) (hA : 0≤A) (hB : 0≤B) :
    ∃ δ d S : ℝ, 0<δ ∧ δ≤1/4 ∧ |d|≤1 ∧ d<0 ∧ HasCompactSupport (radiation δ d) ∧
      6*d=-(Real.pi/8)*centralMoment (fun y => radiation δ d y^4) ∧ 4≤S ∧
    ∀ {t₀ T : ℝ} {Tn : ℕ → ℝ}, t₀<T → S≤clock T t₀ →
      (∀ n, t₀<Tn n ∧ Tn n ≤ T) → Tendsto Tn atTop (𝓝 T) →
    ∀ (F : (n : ℕ) → ShootingFlow (Tn n-t₀)) (ref : ℝ → RayL2),
    (∀ n q, q ∈ Icc (-1:ℝ) 1 → ∀ t ∈ Ioo t₀ (Tn n), (q,Tn n-t) ∈ (F n).domain →
      ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
        HasDerivAt (fun x => testedField φ ((F n).trajectory q x))
          (testedRHS φ ((F n).trajectory q t)) t) →
    (∀ t ∈ Ioo t₀ T,
      let R := profileError (ref t) (inverseWidth T t) δ d
      (∀ᵐ r : ℝ, r≤0 → ref t r=0) ∧
      (∀ r : ℝ, 0<r → DifferentiableAt ℝ R r) ∧
      IntegrableOn (fun r => (r*‖deriv R r‖)^2) (Ioi 0) ∧
      ContinuousWithinAt (fun r : ℝ => r*‖R r‖^2) (Ici 0) 0 ∧
      Tendsto (fun r : ℝ => r*‖R r‖^2) atTop (𝓝 0) ∧
      (∫ r in Ioi (0:ℝ), (r*‖deriv R r‖)^2) ≤ (A*(clock T t)^(-(1/3):ℝ))^2) →
    (∀ n q, q ∈ Icc (-1:ℝ) 1 → ∀ t ∈ Ioo t₀ (Tn n),
      trapped (F n).domain (F n).mode (Tn n-t) q →
      let z := (F n).trajectory q t
      let s := clock T t
      (∀ᵐ r : ℝ, r≤0 → z r=0) ∧
      ∃ (a c : ℝ) (v : RayL2),
        (∀ r : ℝ, 0<r → lensDifference (inverseWidth T t) (clockB s) z (ref t) r = fullField a c v r) ∧
        Integrable (trapDensity (fullField a c v)) μ ∧
        reducedEnergy (Real.sqrt s) v (fullField a c v) ≤ B^2*s^(-(5/4):ℝ)) →
    (∀ a b : ℝ, t₀ < a → a < b → b < T → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ n in atTop, ∀ q ∈ Icc (-1:ℝ) 1, trapped (F n).domain (F n).mode (Tn n-t₀) q →
        AEMeasurable (fun t => radialGradientSixth ((F n).trajectory q t)) (volume.restrict (Icc a b)) ∧
        (∫⁻ t in Icc a b, (radialGradientSixth ((F n).trajectory q t))^(1/3 : ℝ)) ≤ C) →
    existenceWithQuadraticRate := by
  obtain ⟨δ,d,S,hd,hsδ,hD,hdneg,hcpt,hcenter,_,hS,budget⟩ := exists_matched_budget A B
  refine ⟨δ,d,S,hd,hsδ,hD,hdneg,hcpt,hcenter,hS,?_⟩
  intro t₀ T Tn ht hlate hends hT F ref pde profile coerc space
  have bounds (n : ℕ) (q : ℝ) (hq : q ∈ Icc (-1:ℝ) 1) (t : ℝ) (htn : t ∈ Ioo t₀ (Tn n))
      (trap : trapped (F n).domain (F n).mode (Tn n-t) q) :
      QuadraticWeakTube.bubbleTube ((F n).trajectory q t) (inverseWidth T t) (1/8) ∧
        ‖(F n).trajectory q t‖≤Real.sqrt Real.pi+1/8 ∧
        (∀ᵐ r : ℝ, r≤0 → (F n).trajectory q t r=0) := by
    have hright := htn.2.trans_le (hends n).2
    have late := hlate.trans (clock_mono htn.1.le hright)
    have sp : 0<clock T t := by linarith
    have lP : 0 < inverseWidth T t := by unfold inverseWidth; positivity [sub_pos.mpr hright]
    obtain ⟨rp,df,fin,ori,far,gr⟩ := profile t ⟨htn.1,hright⟩
    obtain ⟨zp,a,c,v,decomp,variance,boot⟩ := coerc n q hq t htn trap
    have pair := finite_tube_energy ((F n).trajectory q t) (ref t) a c v
      (hS.trans late) lP hB hd (by linarith) hD (show 0≤A*(clock T t)^(-(1/3):ℝ) by positivity)
      zp rp decomp variance boot df fin ori far gr (budget _ late)
    exact ⟨pair.1,pair.2,zp⟩
  apply existence_from_finite_flows ht (fun n => (hends n).1) hT
    (show 0≤Real.sqrt Real.pi+1/8 by positivity) F pde (fun n q hq t htn tr => (bounds n q hq t htn tr).2) _ space
  exact Eventually.of_forall fun t => Eventually.of_forall fun n q hq htn tr => (bounds n q hq t htn tr).1

#print axioms existence_from_physical_finite_flows
end HBL.TypeIIDynamicSelection.QuadraticPhysicalFlowExistence
