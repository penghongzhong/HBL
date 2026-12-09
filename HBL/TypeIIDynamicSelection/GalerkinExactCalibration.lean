import HBL.TypeIIDynamicSelection.GalerkinTerminalCalibration
import HBL.TypeIIDynamicSelection.GalerkinTerminalEffectiveFlux

/-! The terminal mass level is exact on a genuine Galerkin orbit. Normalizing
the approximating profiles preserves their transverse slope and limiting current. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GalerkinExactCalibration
open TerminalMassRigidity QuadraticGalerkinHierarchy QuadraticGalerkinTests
open QuadraticGalerkinFlow QuadraticGalerkinHartree QuadraticGalerkinSequence
open DynamicMassRadius GalerkinMassBalance GalerkinTerminalEffectiveFlux

private def scaledPair (s : ℝ) (P : ℝ → ℂ) (r : ℝ) : ℂ := (s:ℂ)*P r
private theorem scaledPair_integral (s : ℝ) (P : ℝ → ℂ) (a b : ℝ) :
    (∫ r in a..b, ‖scaledPair s P r‖^2)=s^2*∫ r in a..b, ‖P r‖^2 := by
  simp only [scaledPair,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    intervalIntegral.integral_const_mul]
private theorem scaledPair_current (s : ℝ) (P : ℝ → ℂ) (r : ℝ) (hp : DifferentiableAt ℝ P r) :
    current (fun _ => scaledPair s P) 0 r=s^2*current (fun _ => P) 0 r := by
  have h : deriv (scaledPair s P) r=(s:ℂ)*deriv P r := (hp.hasDerivAt.const_mul _).deriv
  unfold current
  rw [h]
  unfold scaledPair
  rw [star_mul']
  rw [show star (s:ℂ)=(s:ℂ) by simp]
  have e : (s:ℂ)*star (P r)*((s:ℂ)*deriv P r)=((s^2:ℝ):ℂ)*(star (P r)*deriv P r) := by push_cast; ring
  rw [e]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
private theorem scaledPair_transverse (s K : ℝ) (P : ℝ → ℂ) (L : ℝ) :
    transverse K (fun _ => scaledPair s P) 0 L =
      2*K*L-s^2*(2*K*L-transverse K (fun _ => P) 0 L) := by
  simp only [transverse,scaledPair,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

private theorem joint_exact_mass {l ε : ℝ} (hl : 0<l) (he : 0<ε) (τ : ℝ)
    (q : RayL2) (F : ℝ → ℂ) (sm : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F)
    (repr : ∀ r : ℝ, 0≤r → energyPrimitive q r=F r)
    (mass : massInside (fun _ => energyPrimitive q) 0 l=massFraction*l^2)
    (den : transverse massFraction (fun _ => energyPrimitive q) 0 l=(3-Real.pi)*l/2)
    (ratio : current (fun _ => energyPrimitive q) 0 l/transverse massFraction (fun _ => energyPrimitive q) 0 l=√l) :
    ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      let V := orbitField n τ z
      massInside V τ l=massFraction*l^2 ∧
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
  have massPositive : 0<massFraction*l^2 := by
    apply mul_pos _ (sq_pos_of_pos hl)
    unfold massFraction
    linarith [Real.pi_lt_four]
  let A := fun n => massInside (fun _ => P n) 0 l
  have aM : Tendsto A atTop (𝓝 (massFraction*l^2)) := mass_eq ▸ M
  let s := fun n => Real.sqrt (massFraction*l^2/A n)
  have sconv : Tendsto s atTop (𝓝 1) := by
    have quot := tendsto_const_nhds (x:=massFraction*l^2) |>.div aM massPositive.ne'
    simpa only [s,Function.comp_def,Pi.div_apply,div_self massPositive.ne',Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp quot)
  have s2 : Tendsto (fun n => (s n)^2) atTop (𝓝 1) := by simpa using sconv.pow 2
  let Q := fun n => scaledPair (s n) (P n)
  have mExact : ∀ᶠ n in atTop, massInside (fun _ => Q n) 0 l=massFraction*l^2 := by
    filter_upwards [aM.eventually (Ioi_mem_nhds massPositive)] with n ha
    change (∫ r in (0:ℝ)..l, ‖scaledPair (s n) (P n) r‖^2)=_
    rw [scaledPair_integral]
    change (Real.sqrt (massFraction*l^2/A n))^2*A n=_
    rw [Real.sq_sqrt (div_nonneg massPositive.le ha.le),div_mul_cancel₀ _ ha.ne']
  have sqobs : Tendsto (fun n => ∫r in (5:ℝ)..6, ‖Q n r‖^2) atTop
      (𝓝 (∫r in (5:ℝ)..6, ‖energyPrimitive q r‖^2)) := by
    simp only [Q,scaledPair_integral]
    simpa only [one_mul] using s2.mul S
  have dObs : Tendsto (fun n => transverse massFraction (fun _ => Q n) 0 l) atTop
      (𝓝 (transverse massFraction (fun _ => F) 0 l)) := by
    simp only [Q,scaledPair_transverse]
    have con : Tendsto (fun _ : ℕ => 2*massFraction*l) atTop (𝓝 (2*massFraction*l)) := tendsto_const_nhds
    simpa only [one_mul,sub_sub_cancel] using con.sub (s2.mul (con.sub D))
  have cObs : Tendsto (fun n => current (fun _ => Q n) 0 l) atTop (𝓝 (current (fun _ => F) 0 l)) := by
    have der (n : ℕ) : DifferentiableAt ℝ (P n) l :=
      ((Complex.ofRealCLM.contDiff.comp (family_test _).1).add
        ((Complex.ofRealCLM.contDiff.comp (family_test _).1).mul contDiff_const)).differentiable (by simp) l
    simp only [Q,scaledPair_current _ _ _ (der _)]
    simpa only [one_mul] using s2.mul J
  have R := cObs.div dObs hn
  rw [current_eq,den_eq,←den,ratio] at R
  have dne := dObs.eventually_ne hn
  rw [den_eq] at dObs
  have small {v : ℕ → ℝ} {w : ℝ} (h : Tendsto v atTop (𝓝 w)) :
      ∀ᶠ n in atTop, |v n-w|<ε := by simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp h ε he)
  have Rhalf : ∀ᶠ n in atTop, |current (fun _ => Q n) 0 l /
      transverse massFraction (fun _ => Q n) 0 l-√l|<ε/2 := by
    simpa only [Real.dist_eq,Pi.div_apply] using (Metric.tendsto_nhds.mp R (ε/2) (half_pos he))
  obtain ⟨m,hm,hd,hr,hs,hnz⟩ := (mExact.and ((small dObs).and (Rhalf.and ((small sqobs).and dne)))).exists
  let d := transverse massFraction (fun _ => Q m) 0 l
  have dpos : 0 < |d| := abs_pos.mpr hnz
  let a := fun r => s m*family (i m) r
  let b := fun r => s m*family (j m) r
  have kt (j : ℕ) : Test ((fun _ => s m)*family j) :=
    ⟨contDiff_const.mul (family_test j).1,(family_test j).2.1.mul_left,
      tsupport_mul_subset_right.trans (family_test j).2.2⟩
  have obs : Q m = fun r => (a r:ℂ)+(b r:ℂ)*Complex.I := by
    funext r
    simp only [Q,scaledPair,P,modelPair,a,b,Complex.ofReal_mul]
    ring
  filter_upwards [eventually_represented_with_effective_flux (i m) (j m) hl he τ,
    eventually_effective_flux_at_fixed_pair (f:=a) (g:=b) (kt _) (kt _) hl
      (mul_pos (half_pos he) dpos) τ] with n rep flux
  obtain ⟨w,hw,_⟩ := rep
  let z := fun k => (s m:ℂ)*w k
  have hz : massField (frame n) z=Q m := by
    funext r
    change (∑ k, ((s m:ℂ)*w k)*((frame n).test k r:ℂ))=(s m:ℂ)*P m r
    rw [show P m r = massField (frame n) w r from (congrFun hw r).symm]
    simp only [massField,Finset.mul_sum,mul_assoc]
  have hflux := flux z (hz.trans obs)
  let V := orbitField n τ z
  have term : V τ=Q m := by
    funext r
    change energyPrimitive (orbit n τ z τ) r=_
    rw [orbit_start]
    exact (primitive_model (frame n) z r).trans (congrFun hz r)
  let e := effectiveFlux V (orbitResidual n τ z) τ l
  let c := current V τ l
  have hD : transverse massFraction V τ l=d := by simp only [d,transverse,term]
  have hC : c=current (fun _ => Q m) 0 l := by unfold c current; rw [term]
  have dev : |e/d-c/d|<ε/2 := by
    rw [←sub_div,abs_div]
    exact (div_lt_iff₀ dpos).mpr hflux
  have eR : |e/d-√l|<ε := by
    rw [hC] at dev
    have s := abs_add_le (e/d-current (fun _ => Q m) 0 l/d) (current (fun _ => Q m) 0 l/d-√l)
    rw [sub_add_sub_cancel] at s
    exact s.trans_lt (by change _+|current (fun _ => Q m) 0 l/d-√l|<ε; linarith)
  refine ⟨z,?_,?_,?_,?_⟩
  · change (∫r in (0:ℝ)..l, ‖V τ r‖^2)=_
    rw [term]; exact hm
  · change |transverse massFraction V τ l-_|<ε
    rw [hD]; exact hd
  · change |e/transverse massFraction V τ l-√l|<ε
    rw [hD]; exact eR
  · change |(∫r in (5:ℝ)..6, ‖V τ r‖^2)-_|<ε
    rw [term]; exact hs

/-- The physical mass and corrected flux at a prescribed positive radius are
simultaneously realized to any requested accuracy on true finite orbits. -/
theorem eventually_exact_mass_effective_flux {l ε : ℝ} (hl : 0<l) (he : 0<ε) (τ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      let F := orbitField n τ z
      massInside F τ l=massFraction*l^2 ∧
      |transverse massFraction F τ l-(3-Real.pi)*l/2|<ε ∧
      |effectiveFlux F (orbitResidual n τ z) τ l/transverse massFraction F τ l-√l|<ε := by
  obtain ⟨q,F,sm,hc,repr,_,_,mass,den,ratio⟩ := exists_smooth_calibrated_snapshot hl
  filter_upwards [joint_exact_mass hl he τ q F sm hc repr mass den ratio] with n hn
  obtain ⟨z,h₁,h₂,h₃,_⟩ := hn
  exact ⟨z,h₁,h₂,h₃⟩

/-- On the same terminal Galerkin state, the exterior annulus carries
mass within ε of η² while the three core quantities are calibrated. -/
theorem eventually_radiative_exact_mass_effective_flux {l ε η : ℝ} (hl : 0<l) (hl1 : l<1)
    (he : 0<ε) (hη : 0<η) (τ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      let F := orbitField n τ z
      massInside F τ l=massFraction*l^2 ∧
      |transverse massFraction F τ l-(3-Real.pi)*l/2|<ε ∧
      |effectiveFlux F (orbitResidual n τ z) τ l/transverse massFraction F τ l-√l|<ε ∧
      |(∫r in (5:ℝ)..6, ‖F τ r‖^2)-η^2|<ε := by
  obtain ⟨q,F,sm,hc,repr,_,_,mass,den,ratio,_,_,shell,_⟩ :=
    RadiativeMassCalibration.exists_radiative_calibration hl hl1 hη
  simpa only [shell] using joint_exact_mass hl he τ q F sm hc repr mass den ratio

#print axioms eventually_exact_mass_effective_flux
#print axioms eventually_radiative_exact_mass_effective_flux

end HBL.TypeIIDynamicSelection.GalerkinExactCalibration
