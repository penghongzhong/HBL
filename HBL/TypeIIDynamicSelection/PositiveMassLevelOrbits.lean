import HBL.TypeIIDynamicSelection.RadiativeBoundedPacket
import HBL.TypeIIDynamicSelection.UniformLocalOrbits

/-! Arbitrary positive mass level, exact terminal crossing, a fixed unit
exterior mass and uniformly energy-bounded local clocks on true orbits. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.PositiveMassLevelOrbits
open TerminalMassRigidity QuadraticGalerkinTests QuadraticGalerkinEnergyDensity
open QuadraticGalerkinHierarchy QuadraticGalerkinSequence DynamicMassRadius
open GalerkinMassBalance GalerkinEnergyCalibration GalerkinExactCalibration
open FixedExteriorTest BoundedTerminalPacket GalerkinLocalClock LocalMassClock UniformLocalOrbits

/-- The shell is added after the interior data have been normalized to
level K; its value and energy cost are independent of that normalization. -/
theorem radiative_packets_at_level {K : ℝ} (hK : 0<K) :
    ∃ M : ℝ, ∀ {l : ℝ}, 0<l → l<1 → ∃ (p q : ℝ→ℝ) (hp : Test p) (hq : Test q),
      ‖smoothRay p hp‖+‖smoothRay q hq‖<M ∧
      massInside (fun _ => modelPair p q) 0 l=K*l^2 ∧
      transverse K (fun _ => modelPair p q) 0 l<0 ∧
      (1/2:ℝ)*√l<current (fun _ => modelPair p q) 0 l/transverse K (fun _ => modelPair p q) 0 l ∧
      current (fun _ => modelPair p q) 0 l/transverse K (fun _ => modelPair p q) 0 l<3*√l ∧
      (∫ r in (5:ℝ)..6, ‖modelPair p q r‖^2)=1 := by
  obtain ⟨M,pack⟩ := exists_uniform_packets
  let s := √K
  have hs : 0<s := Real.sqrt_pos.mpr hK
  have sq : s^2=K := Real.sq_sqrt hK.le
  refine ⟨s*M+‖smoothRay exterior exterior_test‖,?_⟩
  intro l hl h₁
  obtain ⟨f,g,hf,hg,supp,energy,mass,neg,lo,hi⟩ := pack hl h₁
  let p := multTest s f
  let q := multTest s g
  have hp : Test p := mult_test s hf
  have hq : Test q := mult_test s hg
  have pair : modelPair p q=scaledPair s (modelPair f g) := by
    funext r
    simp only [p,q,modelPair,scaledPair,multTest,Complex.ofReal_mul]
    ring
  have nr : ‖smoothRay p hp‖+‖smoothRay q hq‖<s*M := by
    rw [show smoothRay p hp=_ from mult_energy s hf,show smoothRay q hq=_ from mult_energy s hg,
      norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,←mul_add]
    exact mul_lt_mul_of_pos_left energy hs
  have normed : massInside (fun _ => modelPair p q) 0 l=K*l^2 := by
    rw [pair,massInside,scaledPair_integral,sq]
    change K*massInside (fun _ => modelPair f g) 0 l=_
    rw [mass,one_mul]
  have den : transverse K (fun _ => modelPair p q) 0 l=K*transverse 1 (fun _ => modelPair f g) 0 l := by
    rw [pair,scaledPair_transverse,sq]
    unfold transverse
    ring
  have dif : DifferentiableAt ℝ (modelPair f g) l :=
    (((Complex.ofRealCLM.contDiff.comp hf.1).add
      ((Complex.ofRealCLM.contDiff.comp hg.1).mul contDiff_const)).differentiable (by simp)) l
  have quotient : current (fun _ => modelPair p q) 0 l/transverse K (fun _ => modelPair p q) 0 l=
      current (fun _ => modelPair f g) 0 l/transverse 1 (fun _ => modelPair f g) 0 l := by
    rw [den,pair,scaledPair_current s _ _ dif,sq,mul_div_mul_left _ _ hK.ne']
  have shell_zero (r : ℝ) (hr : r∈Icc (5:ℝ) 6) : p r=0 ∧ q r=0 := by
    obtain ⟨z,w⟩ := supp r (by linarith [hr.1])
    simp [p,q,multTest,z,w]
  obtain ⟨eqM,eqD,eqJ,eqS⟩ := add_exterior_measurements p q (K:=K) hl (by linarith) shell_zero
  refine ⟨p+exterior,q,add_test hp exterior_test,hq,?_,eqM.trans normed,?_,?_,?_,eqS⟩
  · linarith only [exterior_energy hp,nr]
  · rw [eqD,den]; exact mul_neg_of_pos_of_neg hK neg
  · rwa [eqJ,eqD,quotient]
  · rwa [eqJ,eqD,quotient]

/-- Every fixed positive mass fraction occurs on a true Galerkin orbit of
each sufficiently large dimension. The controls persist on a nonzero local
window with uniform energy, exterior mass and speed constants. -/
theorem orbit_windows_at_level {K : ℝ} (hK : 0<K) :
    ∃ M : ℝ, ∀ {l ε : ℝ}, 0<l → l<1 → 0<ε → ∀ τ : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ (z : Fin (count n)→ℂ) (a d B : ℝ),
        massInside (orbitField n τ z) τ l=K*l^2 ∧
        clockOn (orbitField n τ z) (orbitResidual n τ z) K τ l (1/4) 4 a d B ∧
        ∀ t∈Icc a τ, ‖orbit n τ z t‖<M ∧ |shell (orbitField n τ z) t-1|<ε := by
  obtain ⟨M,pack⟩ := radiative_packets_at_level hK
  refine ⟨M,?_⟩
  intro l ε hl h₁ he τ
  obtain ⟨f,g,hf,hg,energy,mass,neg,lo,hi,shellMass⟩ := pack hl h₁
  let P := modelPair f g
  let D := transverse K (fun _ => P) 0 l
  let V := current (fun _ => P) 0 l/D
  let δ := min ε (min (-D) (min (V-(1/2)*√l) (3*√l-V)))
  have hδ : 0<δ := lt_min he (lt_min (neg_pos.mpr neg) (lt_min (sub_pos.mpr lo) (sub_pos.mpr hi)))
  have ed : δ≤ -D := (min_le_right _ _).trans (min_le_left _ _)
  have el : δ≤ V-(1/2)*√l :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have eu : δ≤ 3*√l-V :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [transfer_annular_tests hf hg hK hl hδ τ mass neg.ne energy] with n row
  obtain ⟨z,hm,hd,hv,hs,hM⟩ := row
  let De := transverse K (orbitField n τ z) τ l
  let U := effectiveFlux (orbitField n τ z) (orbitResidual n τ z) τ l/De
  change |De-D|<δ at hd
  change |U-V|<δ at hv
  rw [shellMass] at hs
  have cs := orbit_observations_continuous n τ z
  have hc : localClockBetween (orbitField n τ z) (orbitResidual n τ z) K τ l (1/4) 4 := by
    apply localClockBetween_of_calibration cs.1 cs.2 (fun t r => (orbit_regularity_balance n τ z t r).2)
      hl hm
    · change De<0; linarith only [(abs_lt.mp hd).2,ed]
    · change (1/4:ℝ)*√l<U
      linarith only [(abs_lt.mp hv).1,el,Real.sqrt_pos.mpr hl]
    · change U<4*√l
      linarith only [(abs_lt.mp hv).2,eu,Real.sqrt_pos.mpr hl]
  have ce := (orbit_continuous n τ z).norm
  have cr : Continuous (fun t : ℝ => |shell (orbitField n τ z) t-1|) :=
    ((shell_continuous cs.1).sub (continuous_const (y:=(1:ℝ)))).abs
  have near : ∀ᶠ t in 𝓝 τ, ‖orbit n τ z t‖<M ∧ |shell (orbitField n τ z) t-1|<ε :=
    ((ce.tendsto τ).eventually (Iio_mem_nhds hM)).and
      ((cr.tendsto τ).eventually (Iio_mem_nhds (hs.trans_le (min_le_left _ _))))
  obtain ⟨a,d,B,clock,est⟩ := restrict_clock_to_neighborhood hc near
  exact ⟨z,a,d,B,hm,clock,est⟩

#print axioms radiative_packets_at_level
#print axioms orbit_windows_at_level
end HBL.TypeIIDynamicSelection.PositiveMassLevelOrbits
