import HBL.TypeIIDynamicSelection.QuadraticCutoffTail
import HBL.TypeIIDynamicSelection.QuadraticMatchedPotential
import HBL.TypeIIDynamicSelection.ExteriorWeightedResidual

/-! Exterior polar integrals for the matched physical field, including its
untruncated Coulomb remainder. All quantitative inputs concern the field and
its two exterior Taylor coefficients. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticIntegratedExterior
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity
open HBL.TypeIIDynamicSelection.QuadraticMatchedPotential
open HBL.TypeIIDynamicSelection.QuadraticPotentialJet
open HBL.TypeIIDynamicSelection.QuadraticMatchedShellResidual
open HBL.TypeIIDynamicSelection.ExteriorWeightedResidual
open HBL.TypeIIDynamicSelection.FullCoulombTailResidual
open HBL.TypeIIDynamicSelection.AnnularOuterCorrection
open HBL.TypeIIDynamicSelection.CoulombTailPhysical
open HBL.TypeIIDynamicSelection.QuadraticCutoffTail

/-- Pointwise bounds on physical components at the stated time. -/
structure PhysicalProfile (v : ℝ → ℝ → ℂ) (h K : ℝ → ℝ) (τ L B : ℝ) : Prop where
  measurable_field : Measurable (v τ)
  measurable_radiation : Measurable h
  real_diff : ∀ x, 0 < x → DifferentiableAt ℝ (fun y => (v τ y).re) x
  imag_diff : ∀ x, 0 < x → DifferentiableAt ℝ (fun y => (v τ y).im) x
  radiation_diff : ∀ x, 0 < x → DifferentiableAt ℝ h x
  correction_diff : ∀ x, 0 < x → DifferentiableAt ℝ K x
  radiation_bound : ∀ x, 0 < x → firstOrder h x ≤ B*radiationWeight x
  correction_bound : ∀ x, 0 < x → firstOrder K x ≤ B*radiationWeight x
  inner_bound : ∀ x, 0 < x → x ≤ L →
    firstOrder (fun y => (v τ y).re) x ≤ B*bubble (τ^2) x ∧
    firstOrder (fun y => (v τ y).im) x ≤ B*bubble (τ^2) x
  outer_bound : ∀ x, L < x → firstOrder (fun y => (v τ y).re) x ≤ B*(τ/x) ∧
    (fun y => (v τ y).im) =ᶠ[𝓝 x] fun y => h y+τ^2*K y

/-- Identities for the explicit outer approximation near the matching annulus. -/
structure ShellEquations (v : ℝ → ℝ → ℂ) (D h K : ℝ → ℝ) (τ L R B : ℝ) : Prop where
  spacetime : ∀ r ∈ Ioc L R, ∃ U : Set ℝ, IsOpen U ∧ r ∈ U ∧
    (∀ᶠ σ in 𝓝 τ, ∀ x ∈ U, v σ x = shellField D h K σ x) ∧
    (∀ x ∈ U, DifferentiableAt ℝ D x ∧ DifferentiableAt ℝ (deriv D) x ∧
      DifferentiableAt ℝ h x ∧ DifferentiableAt ℝ (deriv h) x ∧
      DifferentiableAt ℝ K x ∧ DifferentiableAt ℝ (deriv K) x) ∧
    (∀ x ∈ U, D x = radialLap h x+backgroundPotential h x*(h x)^3 ∧
      2*K x+radialLap D x+backgroundPotential h x*D x*(h x)^2=0)
  lap_diff : ∀ r ∈ Ioc L R, DifferentiableAt ℝ (radialLap K) r
  first_bound : ∀ r ∈ Ioc L R, firstOrder D r ≤ B/r
  lap_bound : ∀ r ∈ Ioc L R, firstOrder (radialLap K) r ≤ B/r

def densityConstant (c B : ℝ) := 6*((3+c^2)*B)^4

def potentialConstant (c B : ℝ) := 2+B+6*B^4+6*densityConstant c B

def exteriorConstant (c R B : ℝ) :=
  let C := potentialConstant c B
  (2*C)^4*(3+6*R^2+7*R^4)+51+11*C

private theorem envelope_bound {l r : ℝ} (hl : 0 ≤ l) (hr : 0 < r) :
    potentialEnvelope l r ≤ 3*(l*(1+1/r^2)) := by
  have h₁ : l/(l^2+r^2) ≤ l/r^2 :=
    div_le_div_of_nonneg_left hl (sq_pos_of_pos hr) (by nlinarith [sq_nonneg l])
  have h₂ : l/(1+r^2) ≤ l := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hl (sq_nonneg r)]
  unfold potentialEnvelope
  calc
    _ ≤ 3*(l/r^2+l) := by linarith
    _ = _ := by ring

private theorem weight_bound {r : ℝ} (hr : 0 < r) : radiationWeight r ≤ r := by
  unfold radiationWeight
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [pow_nonneg hr.le 3]

set_option maxHeartbeats 1300000 in
/-- Mass, variance and homogeneous energy integrals of the full physical
residual, with all potential and shell/far residual estimates discharged. -/
private theorem exterior_cases (v : ℝ → ℝ → ℂ) (h K D : ℝ → ℝ)
    {τ c R B : ℝ} (ht : 0 < τ) (ht1 : τ ≤ 1) (hc : 1 ≤ c) (hB : 0 ≤ B)
    (hLR : c*Real.sqrt τ ≤ R) (hR : 1 ≤ R)
    (hp : PhysicalProfile v h K τ (c*Real.sqrt τ) B)
    (hs : ShellEquations v D h K τ (c*Real.sqrt τ) R B)
    {extra : ℝ} (he : 0 ≤ extra)
    (hfar : (∀ᶠ σ in 𝓝 τ, ∀ x, R < x → v σ x = (tail σ x : ℂ)) ∨
      ∃ (θ : ℝ → ℝ) (W : ℝ), CutoffRows θ R W ∧
        (∀ᶠ σ in 𝓝 τ, ∀ x, R < x → v σ x = ((θ x*tail σ x : ℝ) : ℂ)) ∧
        46*W+16*potentialConstant c B*W^3 ≤ extra)
    (hreg : ContinuousOn (residual v τ) (Ioi (c*Real.sqrt τ)))
    (hreg' : ContinuousOn (deriv (residual v τ)) (Ioi (c*Real.sqrt τ))) :
    let A := exteriorConstant c R B+extra
    let J := Ioi (c*Real.sqrt τ)
    let E := residual v τ
    (∫ r in J, r^2*‖E r‖^2) ≤ A^2*(R+1)*τ^4 ∧
    (∫ r in J, r^4*‖E r‖^2) ≤ A^2*(R^3+1)*τ^4 ∧
    (∫ r in J, r^2*‖deriv E r‖^2) ≤ A^2/c*τ^3*Real.sqrt τ := by
  let Q := densityConstant c B
  let C := 2+B+6*B^4+6*Q
  let S := (2*C)^4*(3+6*R^2+7*R^4)
  let A := exteriorConstant c R B+extra
  have hQ : 0 ≤ Q := by dsimp [Q,densityConstant]; positivity
  have hC : 2 ≤ C := by dsimp [C]; linarith only [hQ,hB,pow_nonneg hB 4]
  have hC0 : 0 ≤ C := by linarith
  have hBC : B ≤ C := by dsimp [C]; nlinarith [pow_nonneg hB 4]
  have hJC : 6*Q ≤ C := by dsimp [C]; nlinarith [pow_nonneg hB 4]
  have hPC : 6*B^4 ≤ C := by dsimp [C]; linarith
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hAeq : A = S+51+11*C+extra := rfl
  have hA : 0 ≤ A := by rw [hAeq]; positivity
  have hl : 0 < τ^2 := sq_pos_of_pos ht
  have hl1 : τ^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le ht1 2
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hx := Real.sq_sqrt ht.le
  have hs0 := Real.sqrt_nonneg τ
  have hs1 : Real.sqrt τ ≤ 1 := (Real.sqrt_le_one).2 ht1
  have hls : τ^2 ≤ c*Real.sqrt τ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hs0,
      mul_nonneg ht.le (sub_nonneg.mpr ht1),mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hrscale : (c*Real.sqrt τ)^2 ≤ c^2*Real.sqrt (τ^2) := by
    rw [mul_pow,hx,Real.sqrt_sq ht.le]
  have pot (r : ℝ) (hr : 0 < r) := matched_physical_potential (v τ) h K hl hl1 hB
    (sq_nonneg c) hls hrscale hp.measurable_field hp.measurable_radiation
    hp.real_diff hp.imag_diff hp.radiation_diff hp.correction_diff hp.radiation_bound
    hp.correction_bound hp.inner_bound (by simpa [Real.sqrt_sq ht.le] using hp.outer_bound) hr
  have rows (r : ℝ) (hr : 0 < r) :
      DifferentiableAt ℝ (truePotential v τ) r ∧ DifferentiableAt ℝ (backgroundPotential h) r ∧
      firstOrder (truePotential v τ-backgroundPotential h) r ≤ 6*Q*(τ^2*(1+1/r^2)) ∧
      firstOrder (backgroundPotential h) r ≤ 6*B^4 := by
    obtain ⟨dP,dp,b,b',p,p'⟩ := pot r hr
    change DifferentiableAt ℝ (truePotential v τ) r at dP
    refine ⟨dP,dp,?_,?_⟩
    · unfold firstOrder
      rw [deriv_sub dP dp]
      have he := mul_le_mul_of_nonneg_left (envelope_bound (l:=τ^2) hl.le hr) hQ
      change |truePotential v τ r-backgroundPotential h r|+|r*(deriv (truePotential v τ) r-deriv (backgroundPotential h) r)| ≤ _
      change |truePotential v τ r-backgroundPotential h r| ≤ Q*potentialEnvelope (τ^2) r at b
      change |r*(deriv (truePotential v τ) r-deriv (backgroundPotential h) r)| ≤ Q*potentialEnvelope (τ^2) r at b'
      linarith only [b,b',he]
    · unfold firstOrder
      have k : 3*B^4/(1+r^2) ≤ 3*B^4 := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [mul_nonneg (pow_nonneg hB 4) (sq_nonneg r)]
      exact (add_le_add (p.trans k) (p'.trans k)).trans_eq (by ring)
  apply moving_exterior_rates v ht ht1 hc0 hLR hR hA hreg hreg'
  · intro r hr
    have hsqrtr : Real.sqrt τ < r := by
      have hh : Real.sqrt τ ≤ c*Real.sqrt τ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hc) hs0]
      exact hh.trans_lt hr.1
    have hr0 : 0 < r := hs0.trans_lt hsqrtr
    have htr : τ ≤ r^2 := by rw [← hx]; exact pow_le_pow_left₀ hs0 hsqrtr.le 2
    obtain ⟨U,ho,hrU,hm,hd,hcanc⟩ := hs.spacetime r hr
    obtain ⟨dP,dp,j,p⟩ := rows r hr0
    have hw := (mul_le_mul_of_nonneg_left (weight_bound hr0) hB).trans
      (mul_le_mul_of_nonneg_right hBC hr0.le)
    have k := full_matching_shell_residual_bounds v D h K (backgroundPotential h)
      hr0 ht.le ht1 htr hr.2 hC U ho hrU hm hd hcanc (hs.lap_diff r hr) dP dp
      ((hs.first_bound r hr).trans (div_le_div_of_nonneg_right hBC hr0.le))
      ((hp.radiation_bound r hr0).trans hw) ((hp.correction_bound r hr0).trans hw)
      ((hs.lap_bound r hr).trans (div_le_div_of_nonneg_right hBC hr0.le)) (p.trans hPC)
      (j.trans (mul_le_mul_of_nonneg_right hJC (by positivity)))
    have hmle : S+28+C ≤ A := by rw [hAeq]; linarith
    exact ⟨k.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmle hl.le) hr0.le),
      k.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmle hl.le) (sq_nonneg r))⟩
  · intro r hr
    have hr1 := hR.trans (le_of_lt hr)
    have hr0 := zero_lt_one.trans_le hr1
    obtain ⟨dP,dp,b,b',p,p'⟩ := pot r hr0
    have hbq : Q*potentialEnvelope (τ^2) r ≤ 6*Q := by
      have he := envelope_bound (l:=τ^2) hl.le hr0
      have hi : 1/r^2 ≤ 1 := by apply (div_le_iff₀ (sq_pos_of_pos hr0)).2; nlinarith [sq_nonneg (r-1)]
      have hg : τ^2*(1+1/r^2) ≤ 1*(1+1) := mul_le_mul hl1 (by linarith only [hi]) (by positivity) zero_le_one
      have h6 : potentialEnvelope (τ^2) r ≤ 6 := by linarith only [he,hg]
      exact (mul_le_mul_of_nonneg_left h6 hQ).trans_eq (by ring)
    have hbp : 3*B^4/(1+r^2) ≤ 3*B^4 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (pow_nonneg hB 4) (sq_nonneg r)]
    change |truePotential v τ r - backgroundPotential h r| ≤ Q*potentialEnvelope (τ^2) r at b
    change |r*(deriv (truePotential v τ) r-deriv (backgroundPotential h) r)| ≤ Q*potentialEnvelope (τ^2) r at b'
    have vB : |truePotential v τ r| ≤ C := by
      have e := abs_add_le (truePotential v τ r-backgroundPotential h r) (backgroundPotential h r)
      rw [sub_add_cancel] at e
      dsimp only [C]
      linarith [b.trans hbq,p.trans hbp,pow_nonneg hB 4]
    have dB : |deriv (truePotential v τ) r| ≤ C/r := by
      apply (le_div_iff₀ hr0).2
      have e := abs_add_le (r*(deriv (truePotential v τ) r-deriv (backgroundPotential h) r))
        (r*deriv (backgroundPotential h) r)
      rw [show r*(deriv (truePotential v τ) r-deriv (backgroundPotential h) r)+r*deriv (backgroundPotential h) r =
        r*deriv (truePotential v τ) r by ring,abs_mul,abs_of_pos hr0] at e
      dsimp only [C]
      linarith [b'.trans hbq,p'.trans hbp,pow_nonneg hB 4]
    have t4 := pow_nonneg ht.le 4
    have k₁ : 6+C ≤ A := by rw [hAeq]; linarith
    have k₂ : 23+10*C ≤ A := by rw [hAeq]; linarith
    rcases hfar with htail | ⟨θ,W,hθ,htail,hW⟩
    · have k := full_tail_residual_bounds v ht ht1 hR hr hC0 htail dP vB dB
      exact ⟨k.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k₁ t4) (pow_nonneg hr0.le 3)),
        k.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k₂ t4) (pow_nonneg hr0.le 4))⟩
    · have dW : firstOrder (truePotential v τ) r ≤ 2*C := by
        unfold firstOrder
        rw [abs_mul,abs_of_pos hr0]
        linarith only [vB,(le_div_iff₀ hr0).mp dB]
      have k := cutoff_tail_residual_bounds v θ ht ht1 hR hr hθ htail dP dW
      have k₃ : 46*W+8*(2*C)*W^3 ≤ A := by
        rw [hAeq]
        change 46*W+16*C*W^3 ≤ extra at hW
        linarith only [hW,hS,hC0]
      exact ⟨k.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k₃ t4) (pow_nonneg hr0.le 3)),
        k.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k₃ t4) (pow_nonneg hr0.le 4))⟩

/-- Squared exterior mass, variance and energy integrals with the uncut tail. -/
theorem integrated_exterior_rates (v : ℝ → ℝ → ℂ) (h K D : ℝ → ℝ)
    {τ c R B : ℝ} (ht : 0 < τ) (ht1 : τ ≤ 1) (hc : 1 ≤ c) (hB : 0 ≤ B)
    (hLR : c*Real.sqrt τ ≤ R) (hR : 1 ≤ R)
    (hp : PhysicalProfile v h K τ (c*Real.sqrt τ) B)
    (hs : ShellEquations v D h K τ (c*Real.sqrt τ) R B)
    (hfar : ∀ᶠ σ in 𝓝 τ, ∀ x, R < x → v σ x = (tail σ x : ℂ))
    (hreg : ContinuousOn (residual v τ) (Ioi (c*Real.sqrt τ)))
    (hreg' : ContinuousOn (deriv (residual v τ)) (Ioi (c*Real.sqrt τ))) :
    let A := exteriorConstant c R B
    let J := Ioi (c*Real.sqrt τ)
    let E := residual v τ
    (∫ r in J, r^2*‖E r‖^2) ≤ A^2*(R+1)*τ^4 ∧
    (∫ r in J, r^4*‖E r‖^2) ≤ A^2*(R^3+1)*τ^4 ∧
    (∫ r in J, r^2*‖deriv E r‖^2) ≤ A^2/c*τ^3*Real.sqrt τ := by
  simpa using exterior_cases v h K D ht ht1 hc hB hLR hR hp hs (extra:=0) (le_refl 0) (Or.inl hfar) hreg hreg'

/-- Squared exterior mass, variance and energy integrals for the actual
compact spatial representative, including its fixed cutoff transition. -/
theorem integrated_cutoff_exterior_rates (v : ℝ → ℝ → ℂ) (h K D : ℝ → ℝ)
    {τ c R B : ℝ} (ht : 0 < τ) (ht1 : τ ≤ 1) (hc : 1 ≤ c) (hB : 0 ≤ B)
    (hLR : c*Real.sqrt τ ≤ R) (hR : 1 ≤ R)
    (hp : PhysicalProfile v h K τ (c*Real.sqrt τ) B)
    (hs : ShellEquations v D h K τ (c*Real.sqrt τ) R B)
    (θ : ℝ → ℝ) {W : ℝ} (hW : 0 ≤ W) (hθ : CutoffRows θ R W)
    (hfar : ∀ᶠ σ in 𝓝 τ, ∀ x, R < x → v σ x = ((θ x*tail σ x : ℝ) : ℂ))
    (hreg : ContinuousOn (residual v τ) (Ioi (c*Real.sqrt τ)))
    (hreg' : ContinuousOn (deriv (residual v τ)) (Ioi (c*Real.sqrt τ))) :
    let A := exteriorConstant c R B+(46*W+16*potentialConstant c B*W^3)
    let J := Ioi (c*Real.sqrt τ)
    let E := residual v τ
    (∫ r in J, r^2*‖E r‖^2) ≤ A^2*(R+1)*τ^4 ∧
    (∫ r in J, r^4*‖E r‖^2) ≤ A^2*(R^3+1)*τ^4 ∧
    (∫ r in J, r^2*‖deriv E r‖^2) ≤ A^2/c*τ^3*Real.sqrt τ := by
  have hpC : 0 ≤ potentialConstant c B := by unfold potentialConstant densityConstant; positivity
  exact exterior_cases v h K D ht ht1 hc hB hLR hR hp hs (by positivity)
    (Or.inr ⟨θ,W,hθ,hfar,le_refl _⟩) hreg hreg'

#print axioms integrated_cutoff_exterior_rates

#print axioms integrated_exterior_rates
end HBL.TypeIIDynamicSelection.QuadraticIntegratedExterior
