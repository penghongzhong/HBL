import HBL.TypeIIDynamicSelection.QuadraticFiniteTube

/-! A single matched terminal radiation and a terminal clock threshold work
uniformly in the inverse bubble width and in the truncation endpoint. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticTerminalBudget
open HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation
open HBL.TypeIIDynamicSelection.QuadraticRadiationCoordinate
open HBL.TypeIIDynamicSelection.QuadraticPhysicalError
open HBL.TypeIIDynamicSelection.QuadraticCentralPotential
open HBL.Modulation.Monopole HBL.Modulation.AffineTail

/-- For prescribed bounds on the physical reference-gradient error and on
the reduced energy, choose an actual matched radiation and a late clock
time. The resulting scalar budget applies at every subsequent clock time. -/
theorem exists_matched_budget (A B : ℝ) :
    ∃ δ d S : ℝ, 0<δ ∧ δ≤1/4 ∧ |d|≤1 ∧ d<0 ∧
      HasCompactSupport (radiation δ d) ∧
      (6*d=-(Real.pi/8)*centralMoment (fun y => radiation δ d y^4)) ∧
      (∃ C : ℝ, ∀ r,0<r →
        |radialHartreePotential (fun y => radiation δ d y^4) r+48*d/Real.pi|≤C*r^2) ∧
      4≤S ∧ ∀s, S≤s →
        radiationConstant*(δ*Real.sqrt δ)+A*s^(-(1/3):ℝ)+Real.sqrt errorConstant*B*s^(-(3/8):ℝ)≤1/8 := by
  have hsmall : Tendsto (fun δ : ℝ => radiationConstant*(δ*Real.sqrt δ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun δ : ℝ => radiationConstant*(δ*Real.sqrt δ)) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ ∧ δ≤1/4 ∧ radiationConstant*(δ*Real.sqrt δ)<1/16 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/4)),
      hsmall.eventually_lt_const (by norm_num : (0:ℝ)<1/16)] with δ h0 h1 h2 using ⟨h0,le_of_lt h1,h2⟩
  obtain ⟨δ,h0,hδ,hr⟩ := he.exists
  obtain ⟨d,hd,hdneg,hcpt,_,hcent,hpot⟩ := exists_matched_terminal_radiation h0 hδ
  have hdlo : -1≤d := by
    have h := pow_le_pow_left₀ h0.le hδ 5
    norm_num at h
    linarith
  have hdec : Tendsto (fun s : ℝ => A*s^(-(1/3):ℝ)+Real.sqrt errorConstant*B*s^(-(3/8):ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).const_mul A
    have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/8)).const_mul (Real.sqrt errorConstant*B)
    simpa using h1.add h2
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hdec.eventually_lt_const (by norm_num : (0:ℝ)<1/16))
  refine ⟨δ,d,max 4 S,h0,hδ,abs_le.mpr ⟨hdlo,by linarith⟩,hdneg,hcpt,hcent,hpot,le_max_left _ _,?_⟩
  intro s hs
  linarith [hS s ((le_max_right _ _).trans hs)]

#print axioms exists_matched_budget
end HBL.TypeIIDynamicSelection.QuadraticTerminalBudget
