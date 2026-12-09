import HBL.TypeIIDynamicSelection.AnnularJetEnergyDensity
import HBL.TypeIIDynamicSelection.GalerkinExactCalibration

/-! Terminal observations and a strict kinetic norm bound pass together
to a single exact-mass orbit of every sufficiently large dimension. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GalerkinEnergyCalibration
open TerminalMassRigidity QuadraticGalerkinHierarchy QuadraticGalerkinTests QuadraticGalerkinEnergyDensity
open QuadraticGalerkinFlow QuadraticGalerkinHartree QuadraticGalerkinSequence
open DynamicMassRadius GalerkinMassBalance GalerkinTerminalEffectiveFlux GalerkinExactCalibration

theorem model_of_represented_pair {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) (s : ℝ)
    {n : ℕ} (z : Fin (count n) → ℂ)
    (h : massField (frame n) z=scaledPair s (modelPair f g)) :
    model (frame n) z=(s:ℂ) • (smoothRay f hf+Complex.I • smoothRay g hg) := by
  let p := smoothRay f hf
  let q := smoothRay g hg
  have deriv_eq (r : ℝ) :
      jet (frame n) z r=(s:ℂ)*(((deriv f r:ℝ):ℂ)+Complex.I*((deriv g r:ℝ):ℂ)) := by
    have d := hasDerivAt_massField (frame n) z r
    rw [h] at d
    have e := (((hf.1.differentiable (by simp) r).hasDerivAt.ofReal_comp.add
      ((hg.1.differentiable (by simp) r).hasDerivAt.ofReal_comp.mul_const Complex.I)).const_mul (s:ℂ))
    change HasDerivAt (scaledPair s (modelPair f g)) _ r at e
    rw [d.unique e]
    ring
  have eq : model (frame n) z=(s:ℂ) • (p+Complex.I • q) := by
    apply Lp.ext
    filter_upwards [model_ae (frame n) z,Lp.coeFn_smul (s:ℂ) (p+Complex.I • q),
      Lp.coeFn_add p (Complex.I • q),Lp.coeFn_smul Complex.I q,smoothRay_ae f hf,smoothRay_ae g hg]
      with r hm hs ha hi hp hq
    rw [hm,deriv_eq,hs]
    change _ = (s:ℂ)*(p+Complex.I • q) r
    rw [ha]
    change _=(s:ℂ)*(p r+(Complex.I • q) r)
    rw [hi]
    change _=(s:ℂ)*(p r+Complex.I*q r)
    rw [show p r = _ from hp,show q r = _ from hq]
  exact eq

theorem energy_of_represented_pair {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) (s : ℝ)
    {n : ℕ} (z : Fin (count n) → ℂ)
    (h : massField (frame n) z=scaledPair s (modelPair f g)) :
    ‖model (frame n) z‖ ≤ |s| *(‖smoothRay f hf‖+‖smoothRay g hg‖) := by
  let p := smoothRay f hf
  let q := smoothRay g hg
  rw [model_of_represented_pair hf hg s z h,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg s)
  exact (norm_add_le p (Complex.I • q)).trans (by rw [norm_smul,Complex.norm_I,one_mul])

theorem transfer_annular_tests_around {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) (u : RayL2)
    {K l B ε : ℝ} (hK : 0<K) (hl : 0<l) (he : 0<ε) (τ : ℝ)
    (mass : massInside (fun _ => modelPair f g) 0 l=K*l^2)
    (hn : transverse K (fun _ => modelPair f g) 0 l≠0)
    (hB : ‖smoothRay f hf+Complex.I • smoothRay g hg-u‖<B) :
    ∀ᶠ n in atTop, ∃ z : Fin (count n) → ℂ,
      let V := orbitField n τ z
      let F := modelPair f g
      massInside V τ l=K*l^2 ∧
      |transverse K V τ l-transverse K (fun _ => F) 0 l|<ε ∧
      |effectiveFlux V (orbitResidual n τ z) τ l/transverse K V τ l-
        current (fun _ => F) 0 l/transverse K (fun _ => F) 0 l|<ε ∧
      |(∫r in (5:ℝ)..6, ‖V τ r‖^2)-(∫r in (5:ℝ)..6, ‖F r‖^2)|<ε ∧
      ‖orbit n τ z τ-u‖<B := by
  let F := modelPair f g
  let v₀ := current (fun _ => F) 0 l/transverse K (fun _ => F) 0 l
  obtain ⟨i,j,M,J,D,S,EI,EJ⟩ := AnnularJetEnergyDensity.observations_with_strong_energy hf hg K l hl
  let P := fun n => modelPair (family (i n)) (family (j n))
  have massPositive := mul_pos hK (sq_pos_of_pos hl)
  let A := fun n => massInside (fun _ => P n) 0 l
  have aM : Tendsto A atTop (𝓝 (K*l^2)) := mass ▸ M
  let s := fun n => Real.sqrt (K*l^2/A n)
  have sconv : Tendsto s atTop (𝓝 1) := by
    have quot := tendsto_const_nhds (x:=K*l^2) |>.div aM massPositive.ne'
    simpa only [s,Function.comp_def,Pi.div_apply,div_self massPositive.ne',Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp quot)
  have s2 : Tendsto (fun n => (s n)^2) atTop (𝓝 1) := by simpa using sconv.pow 2
  let Q := fun n => scaledPair (s n) (P n)
  have mExact : ∀ᶠ n in atTop, massInside (fun _ => Q n) 0 l=K*l^2 := by
    filter_upwards [aM.eventually (Ioi_mem_nhds massPositive)] with n ha
    change (∫ r in (0:ℝ)..l, ‖scaledPair (s n) (P n) r‖^2)=_
    rw [scaledPair_integral]
    change (Real.sqrt (K*l^2/A n))^2*A n=_
    rw [Real.sq_sqrt (div_nonneg massPositive.le ha.le),div_mul_cancel₀ _ ha.ne']
  have sqobs : Tendsto (fun n => ∫r in (5:ℝ)..6, ‖Q n r‖^2) atTop
      (𝓝 (∫r in (5:ℝ)..6, ‖F r‖^2)) := by
    simp only [Q,scaledPair_integral]
    simpa only [one_mul] using s2.mul S
  have dObs : Tendsto (fun n => transverse K (fun _ => Q n) 0 l) atTop
      (𝓝 (transverse K (fun _ => F) 0 l)) := by
    simp only [Q,scaledPair_transverse]
    have con : Tendsto (fun _ : ℕ => 2*K*l) atTop (𝓝 (2*K*l)) := tendsto_const_nhds
    simpa only [one_mul,sub_sub_cancel] using con.sub (s2.mul (con.sub D))
  have cObs : Tendsto (fun n => current (fun _ => Q n) 0 l) atTop (𝓝 (current (fun _ => F) 0 l)) := by
    have der (n : ℕ) : DifferentiableAt ℝ (P n) l :=
      ((Complex.ofRealCLM.contDiff.comp (family_test _).1).add
        ((Complex.ofRealCLM.contDiff.comp (family_test _).1).mul contDiff_const)).differentiable (by simp) l
    simp only [Q,scaledPair_current _ _ _ (der _)]
    simpa only [one_mul] using s2.mul J
  have R := cObs.div dObs hn
  have dne := dObs.eventually_ne hn
  have small {v : ℕ → ℝ} {w : ℝ} (h : Tendsto v atTop (𝓝 w)) :
      ∀ᶠ n in atTop, |v n-w|<ε := by simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp h ε he)
  have Rhalf : ∀ᶠ n in atTop, |current (fun _ => Q n) 0 l /
      transverse K (fun _ => Q n) 0 l-v₀|<ε/2 := by
    simpa only [Real.dist_eq,Pi.div_apply] using (Metric.tendsto_nhds.mp R (ε/2) (half_pos he))
  let X := fun n => (s n:ℂ) • (smoothRay (family (i n)) (family_test (i n)) +
    Complex.I • smoothRay (family (j n)) (family_test (j n)))
  have hX : Tendsto X atTop (𝓝 (smoothRay f hf + Complex.I • smoothRay g hg)) := by
    simpa only [Function.comp_apply,Complex.ofReal_one,one_smul] using
      (((Complex.continuous_ofReal.tendsto 1).comp sconv).smul (EI.add (EJ.const_smul Complex.I)))
  have energy_event : ∀ᶠ n in atTop, ‖X n-u‖<B :=
    (hX.sub_const u).norm.eventually_lt_const hB
  obtain ⟨m,hm,hd,hr,hs,hnz,henergy⟩ := (mExact.and ((small dObs).and (Rhalf.and ((small sqobs).and (dne.and energy_event))))).exists
  let d := transverse K (fun _ => Q m) 0 l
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
  have hD : transverse K V τ l=d := by simp only [d,transverse,term]
  have hC : c=current (fun _ => Q m) 0 l := by unfold c current; rw [term]
  have dev : |e/d-c/d|<ε/2 := by
    rw [←sub_div,abs_div]
    exact (div_lt_iff₀ dpos).mpr hflux
  have eR : |e/d-v₀|<ε := by
    rw [hC] at dev
    have s := abs_add_le (e/d-current (fun _ => Q m) 0 l/d) (current (fun _ => Q m) 0 l/d-v₀)
    rw [sub_add_sub_cancel] at s
    exact s.trans_lt (by change _+|current (fun _ => Q m) 0 l/d-v₀|<ε; linarith)
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · change (∫r in (0:ℝ)..l, ‖V τ r‖^2)=_
    rw [term]; exact hm
  · change |transverse K V τ l-_|<ε
    rw [hD]; exact hd
  · change |e/transverse K V τ l-v₀|<ε
    rw [hD]; exact eR
  · change |(∫r in (5:ℝ)..6, ‖V τ r‖^2)-_|<ε
    rw [term]; exact hs


  · rw [orbit_start,model_of_represented_pair (family_test (i m)) (family_test (j m)) (s m) z hz]
    exact henergy

theorem transfer_annular_tests {f g : ℝ → ℝ} (hf : Test f) (hg : Test g)
    {K l B ε : ℝ} (hK : 0<K) (hl : 0<l) (he : 0<ε) (τ : ℝ)
    (mass : massInside (fun _ => modelPair f g) 0 l=K*l^2)
    (hn : transverse K (fun _ => modelPair f g) 0 l≠0)
    (hB : ‖smoothRay f hf‖+‖smoothRay g hg‖<B) :
    ∀ᶠ n in atTop, ∃ z : Fin (count n) → ℂ,
      let V := orbitField n τ z
      let F := modelPair f g
      massInside V τ l=K*l^2 ∧
      |transverse K V τ l-transverse K (fun _ => F) 0 l|<ε ∧
      |effectiveFlux V (orbitResidual n τ z) τ l/transverse K V τ l-
        current (fun _ => F) 0 l/transverse K (fun _ => F) 0 l|<ε ∧
      |(∫r in (5:ℝ)..6, ‖V τ r‖^2)-(∫r in (5:ℝ)..6, ‖F r‖^2)|<ε ∧
      ‖orbit n τ z τ‖<B := by
  have h : ‖smoothRay f hf + Complex.I • smoothRay g hg - 0‖<B := by
    rw [sub_zero]
    apply (norm_add_le _ _).trans_lt
    simpa only [norm_smul,Complex.norm_I,one_mul] using hB
  simpa only [sub_zero] using transfer_annular_tests_around hf hg 0 hK hl he τ mass hn h

#print axioms model_of_represented_pair
#print axioms transfer_annular_tests_around
#print axioms energy_of_represented_pair
#print axioms transfer_annular_tests
end HBL.TypeIIDynamicSelection.GalerkinEnergyCalibration
