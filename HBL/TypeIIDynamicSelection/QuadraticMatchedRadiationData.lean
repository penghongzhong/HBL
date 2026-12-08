import HBL.TypeIIDynamicSelection.QuadraticRadiationCoordinate

/-! Choose one small terminal radiation with its exact central matching,
physical Riesz remainder, positive physical mass and small critical energy. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticMatchedRadiationData
open HBL.Modulation.Monopole
open QuadraticRadiationCoordinate QuadraticTerminalRadiation QuadraticCentralPotential

def physicalMass (δ d : ℝ) : ℝ := ∫ r in Ioi (0:ℝ), (r*radiation δ d r)^2

structure Data {δ : ℝ} (hδ : 0<δ) (d : ℝ) : Prop where
  delta_le : δ≤1/4
  lower : -(δ^5/2)≤d
  negative : d<0
  compact : HasCompactSupport (radiation δ d)
  taylor : ∀ r, |r|≤δ → radiation δ d r=r/2+d*r^2
  matching : 6*d= -(Real.pi/8)*centralMoment (fun r => radiation δ d r^4)
  remainder : ∃ C : ℝ, ∀ r, 0<r →
    |radialHartreePotential (fun y => radiation δ d y^4) r + 48*d/Real.pi| ≤ C*r^2
  energy_small : ‖radiationCoordinate hδ d‖<1/1024
  mass_integrable : IntegrableOn (fun r => (r*radiation δ d r)^2) (Ioi (0:ℝ))
  mass_pos : 0<physicalMass δ d

private theorem mass_facts {δ d : ℝ} (hd : 0<δ) (hs : δ≤1/4) (hb : -1≤d)
    (hc : HasCompactSupport (radiation δ d))
    (ht : ∀ r, |r|≤δ → radiation δ d r=r/2+d*r^2) :
    IntegrableOn (fun r => (r*radiation δ d r)^2) (Ioi (0:ℝ)) ∧ 0<physicalMass δ d := by
  have c : Continuous (radiation δ d) := by
    unfold radiation cutoff
    exact (continuous_const.sub (Real.smoothTransition.continuous.comp
      ((continuous_abs.div_const δ).sub continuous_const))).mul
        ((continuous_id.div_const 2).add (continuous_const.mul (continuous_id.pow 2)))
  let f := fun r => (r*radiation δ d r)^2
  have cf : Continuous f := (continuous_id.mul c).pow 2
  have cp : HasCompactSupport f := (hc.mul_left (f:=id)).comp_left (g:=fun x : ℝ => x^2) (by norm_num)
  have fi : IntegrableOn f (Ioi (0:ℝ)) := (cf.integrable_of_hasCompactSupport cp).integrableOn
  have hp : 0<radiation δ d δ := by
    rw [ht δ (by rw [abs_of_pos hd])]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg δ),mul_nonneg hd.le (sub_nonneg.mpr hs)]
  have inside : 0<∫ r in (0:ℝ)..δ, f r := by
    apply intervalIntegral.integral_pos hd cf.continuousOn (fun _ _ => sq_nonneg _)
    exact ⟨δ,⟨hd.le,le_rfl⟩,sq_pos_of_pos (mul_pos hd hp)⟩
  rw [intervalIntegral.integral_of_le hd.le] at inside
  refine ⟨fi,inside.trans_le ?_⟩
  exact setIntegral_mono_set fi (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun _ h => h.1)

/-- A single pair of parameters realizes all physical conclusions. -/
theorem exists_small_matched : ∃ δ : ℝ, ∃ hδ : 0<δ, ∃ d : ℝ, Data hδ d := by
  have cd : Continuous (fun x : ℝ => radiationConstant*(x*Real.sqrt x)) :=
    continuous_const.mul (continuous_id.mul Real.continuous_sqrt)
  have lim : Tendsto (fun x : ℝ => radiationConstant*(x*Real.sqrt x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt,Real.sqrt_zero,mul_zero] using (cd.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi 0)
  have ev : ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x ∧ x≤1/4 ∧ radiationConstant*(x*Real.sqrt x)<1/1024 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/4)),
      lim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/1024))] with x hx hq he
    exact ⟨hx,le_of_lt hq,he⟩
  obtain ⟨δ,hd,hs,he⟩ := ev.exists
  obtain ⟨d,hl,hn,hc,ht,hm,hr⟩ := exists_matched_terminal_radiation hd hs
  have db : δ^5≤1 := by simpa using pow_le_pow_left₀ hd.le (show δ≤1 by linarith) 5
  have low : -1≤d := by linarith
  obtain ⟨hi,hp⟩ := mass_facts hd hs low hc ht
  exact ⟨δ,hd,d,hs,hl,hn,hc,ht,hm,hr,(radiation_bound hd (by linarith) (abs_le.mpr ⟨low,by linarith⟩)).trans_lt he,hi,hp⟩

#print axioms exists_small_matched
end HBL.TypeIIDynamicSelection.QuadraticMatchedRadiationData
