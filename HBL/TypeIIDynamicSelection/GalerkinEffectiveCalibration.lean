import HBL.TypeIIDynamicSelection.GalerkinTerminalCalibration
import HBL.TypeIIDynamicSelection.GalerkinTerminalEffectiveFlux

/-! The same terminal orbit simultaneously calibrates the corrected flux,
the transverse mass derivative, the core mass and the radiative shell. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GalerkinEffectiveCalibration
open TerminalMassRigidity QuadraticGalerkinHierarchy QuadraticGalerkinTests
open QuadraticGalerkinFlow QuadraticGalerkinHartree QuadraticGalerkinSequence
open DynamicMassRadius GalerkinMassBalance GalerkinTerminalEffectiveFlux

private theorem joint_effective {l ε : ℝ} (hl : 0<l) (he : 0<ε) (τ : ℝ)
    (q : RayL2) (F : ℝ → ℂ) (sm : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F)
    (repr : ∀ r : ℝ, 0≤r → energyPrimitive q r=F r)
    (mass : massInside (fun _ => energyPrimitive q) 0 l=massFraction*l^2)
    (den : transverse massFraction (fun _ => energyPrimitive q) 0 l=(3-Real.pi)*l/2)
    (ratio : current (fun _ => energyPrimitive q) 0 l/transverse massFraction (fun _ => energyPrimitive q) 0 l=√l) :
    ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      let V := orbitField n τ z
      |massInside V τ l-massFraction*l^2|<ε ∧
      |transverse massFraction V τ l-(3-Real.pi)*l/2|<ε ∧
      |effectiveFlux V (orbitResidual n τ z) τ l/transverse massFraction V τ l-√l|<ε ∧
      |(∫r in (5:ℝ)..6, ‖V τ r‖^2)-(∫r in (5:ℝ)..6, ‖energyPrimitive q r‖^2)|<ε := by
  obtain ⟨i,j,M,J,D,S⟩ := observations sm hc hl
  let P := fun n => modelPair (family (i n)) (family (j n))
  have localEq : energyPrimitive q =ᶠ[𝓝 l] F := by
    filter_upwards [Ioi_mem_nhds hl] with r hr using repr r (le_of_lt hr)
  have mass_eq : massInside (fun _ => F) 0 l = massFraction*l^2 := by
    apply Eq.trans _ mass
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hl.le] at hr
    change ‖F r‖^2=‖energyPrimitive q r‖^2
    rw [repr r hr.1]
  have den_eq : transverse massFraction (fun _ => F) 0 l = (3-Real.pi)*l/2 := by
    apply Eq.trans _ den
    change 2*massFraction*l-‖F l‖^2=2*massFraction*l-‖energyPrimitive q l‖^2
    rw [repr l hl.le]
  have current_eq : current (fun _ => F) 0 l = current (fun _ => energyPrimitive q) 0 l := by
    change (star (F l)*deriv F l).im=(star (energyPrimitive q l)*deriv (energyPrimitive q) l).im
    rw [localEq.deriv_eq,repr l hl.le]
  have hn : transverse massFraction (fun _ => F) 0 l ≠ 0 := by
    rw [den_eq]
    exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr Real.pi_gt_three) hl) (by norm_num)).ne
  have shell_eq : (∫r in (5:ℝ)..6, ‖F r‖^2) = ∫r in (5:ℝ)..6, ‖energyPrimitive q r‖^2 := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num : (5:ℝ)≤6)] at hr
    exact congrArg (fun v : ℂ => ‖v‖^2) (repr r (by linarith [hr.1])).symm
  rw [shell_eq] at S
  have R := J.div D hn
  rw [mass_eq] at M
  rw [current_eq,den_eq,←den,ratio] at R
  have dne := D.eventually_ne hn
  rw [den_eq] at D
  have small {v : ℕ → ℝ} {w : ℝ} (h : Tendsto v atTop (𝓝 w)) :
      ∀ᶠ n in atTop, |v n-w|<ε := by simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp h ε he)
  have Rhalf : ∀ᶠ n in atTop, |current (fun _ => P n) 0 l /
      transverse massFraction (fun _ => P n) 0 l-√l|<ε/2 := by
    simpa only [Real.dist_eq,Pi.div_apply] using (Metric.tendsto_nhds.mp R (ε/2) (half_pos he))
  obtain ⟨m,hm,hd,hr,hs,hnz⟩ := ((small M).and ((small D).and (Rhalf.and ((small S).and dne)))).exists
  let d := transverse massFraction (fun _ => P m) 0 l
  have dpos : 0 < |d| := abs_pos.mpr hnz
  filter_upwards [eventually_represented_with_effective_flux (i m) (j m) hl
    (mul_pos (half_pos he) dpos) τ] with n hh
  obtain ⟨z,hz,hflux⟩ := hh
  let V := orbitField n τ z
  have term : V τ=P m := by
    funext r
    change energyPrimitive (orbit n τ z τ) r=_
    rw [orbit_start]
    exact (primitive_model (frame n) z r).trans (congrFun hz r)
  let e := effectiveFlux V (orbitResidual n τ z) τ l
  let c := current V τ l
  have hD : transverse massFraction V τ l=d := by simp only [d,transverse,term]
  have hC : c=current (fun _ => P m) 0 l := by unfold c current; rw [term]
  have dev : |e/d-c/d|<ε/2 := by
    rw [←sub_div,abs_div]
    exact (div_lt_iff₀ dpos).mpr hflux
  have eR : |e/d-√l|<ε := by
    rw [hC] at dev
    have s := abs_add_le (e/d-current (fun _ => P m) 0 l/d) (current (fun _ => P m) 0 l/d-√l)
    rw [sub_add_sub_cancel] at s
    exact s.trans_lt (by change _+|current (fun _ => P m) 0 l/d-√l|<ε; linarith)
  refine ⟨z,?_,?_,?_,?_⟩
  · change |(∫r in (0:ℝ)..l, ‖V τ r‖^2)-_|<ε
    rw [term]; exact hm
  · change |transverse massFraction V τ l-_|<ε
    rw [hD]; exact hd
  · change |e/transverse massFraction V τ l-√l|<ε
    rw [hD]; exact eR
  · change |(∫r in (5:ℝ)..6, ‖V τ r‖^2)-_|<ε
    rw [term]; exact hs

/-- The physical mass and corrected flux at a prescribed positive radius are
simultaneously realized to any requested accuracy on true finite orbits. -/
theorem eventually_calibrated_effective_flux {l ε : ℝ} (hl : 0<l) (he : 0<ε) (τ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      let F := orbitField n τ z
      |massInside F τ l-massFraction*l^2|<ε ∧
      |transverse massFraction F τ l-(3-Real.pi)*l/2|<ε ∧
      |effectiveFlux F (orbitResidual n τ z) τ l/transverse massFraction F τ l-√l|<ε := by
  obtain ⟨q,F,sm,hc,repr,_,_,mass,den,ratio⟩ := exists_smooth_calibrated_snapshot hl
  filter_upwards [joint_effective hl he τ q F sm hc repr mass den ratio] with n hn
  obtain ⟨z,h₁,h₂,h₃,_⟩ := hn
  exact ⟨z,h₁,h₂,h₃⟩

/-- On the same terminal Galerkin state, the exterior annulus carries
mass within ε of η² while the three core quantities are calibrated. -/
theorem eventually_radiative_calibrated_effective_flux {l ε η : ℝ} (hl : 0<l) (hl1 : l<1)
    (he : 0<ε) (hη : 0<η) (τ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      let F := orbitField n τ z
      |massInside F τ l-massFraction*l^2|<ε ∧
      |transverse massFraction F τ l-(3-Real.pi)*l/2|<ε ∧
      |effectiveFlux F (orbitResidual n τ z) τ l/transverse massFraction F τ l-√l|<ε ∧
      |(∫r in (5:ℝ)..6, ‖F τ r‖^2)-η^2|<ε := by
  obtain ⟨q,F,sm,hc,repr,_,_,mass,den,ratio,_,_,shell,_⟩ :=
    RadiativeMassCalibration.exists_radiative_calibration hl hl1 hη
  simpa only [shell] using joint_effective hl he τ q F sm hc repr mass den ratio

#print axioms eventually_calibrated_effective_flux
#print axioms eventually_radiative_calibrated_effective_flux

end HBL.TypeIIDynamicSelection.GalerkinEffectiveCalibration
