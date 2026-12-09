import HBL.TypeIIDynamicSelection.HartreeFirstMassBlowup
import HBL.TypeIIDynamicSelection.QuadraticGalerkinPhysicalMass

/-! The mass that must be present outside the terminal first crossing on an
actual finite orbit is bounded below by its duration and inward current.
The estimate is independent of its kinetic energy and its dimension. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace HBL.TypeIIDynamicSelection.FirstCrossingMassBudget
open TerminalMassRigidity QuadraticGalerkinHartree QuadraticGalerkinFlow QuadraticGalerkinSequence
open QuadraticGalerkinHierarchy QuadraticGalerkinPhysicalMass GalerkinFluxCriterion
open DynamicMassRadius GalerkinFluxBlowup GalerkinMassBalance HartreeFirstMassBlowup

/-- Local physical mass is bounded by the total coefficient mass at any
other time, including the terminal time. -/
theorem ball_le_terminal_mass (k : ℕ) (b : ℝ) (z : Fin (count k) → ℂ) (t R : ℝ)
    (hR : 0≤R) :
    massInside (fun s r => energyPrimitive (orbit k b z s) r) t R ≤ QuadraticGalerkinODE.mass z := by
  let x := coordinate k b z t
  have mm : MemLp (massField (frame k) x) 2 volume := by
    apply memLp_finsetSum Finset.univ
    intro j _
    exact ((Complex.continuous_ofReal.comp ((frame k).smooth j).continuous).memLp_of_hasCompactSupport
      (((frame k).compact j).comp_left (g:=Complex.ofReal) rfl)).const_mul' _
  rw [massInside,intervalIntegral.integral_of_le hR]
  change (∫ r in Ioc (0:ℝ) R, ‖energyPrimitive (model (frame k) x) r‖^2) ≤ _
  simp only [primitive_model]
  rw [←coordinate_mass k b z t,←physical_mass]
  exact setIntegral_le_integral (mm.integrable_norm_pow (by norm_num : (2:ℕ)≠0))
    (Eventually.of_forall fun _ => sq_nonneg _)

/-- On each finite orbit the fourth power budget is exact in the terminal
radius, with the same lower flux constant as the clock inequality. -/
theorem duration_budget {m : ℕ → ℕ} {τ d B seed : ℕ → ℝ}
    {z : (n : ℕ) → Fin (count (m n)) → ℂ} {a K c C : ℝ}
    (hK : 0≤K) (hc : 0≤c) (data : LevelTests (τ:=τ) z d B seed a K c C)
    (n : ℕ) (hn : a<τ n) :
    let r := firstMassRadius (τ:=τ) z K d B n (τ n)
    K*(√r+c*(τ n-a))^4 ≤ QuadraticGalerkinODE.mass (z n) := by
  let ρ := firstMassRadius (τ:=τ) z K d B
  obtain ⟨_,track⟩ := tracking_at_first_mass_level data
  let b := τ n
  let g (s : ℝ) := K*(√(ρ n b)+c*(b-s))^4
  have bound (s : ℝ) (hs : s∈Ioo a b) : g s ≤ QuadraticGalerkinODE.mass (z n) := by
    have sub : Ioo s b ⊆ Ioo a b := fun _ h => ⟨hs.1.trans h.1,h.2⟩
    have win := mass_radius_window hs.2 ((track.cont n).mono (Icc_subset_Icc_left hs.1.le))
      (fun y h => track.pos n y (sub h)) (fun y h => track.regular n y (sub h))
      (fun y h => track.balance n y (sub h)) (fun y h => track.level n y (sub h))
      (fun y h => track.transverse_ne n y (sub h)) (fun y h => track.flux n y (sub h))
    have w : √(ρ n b)+c*(b-s) ≤ √(ρ n s) := win.1
    have hp := track.pos n s hs
    have fourth := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hc (sub_nonneg.mpr hs.2.le))) w 4
    have sqr : √(ρ n s)^4=(ρ n s)^2 := by
      calc
        _ = (√(ρ n s)^2)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hp.le]
    rw [sqr] at fourth
    have lev := track.level n s hs
    exact (mul_le_mul_of_nonneg_left fourth hK).trans (lev.ge.trans
      (ball_le_terminal_mass _ _ _ _ _ hp.le))
  have cg : Continuous g := continuous_const.mul
    ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).pow 4)
  apply le_of_tendsto_of_tendsto (cg.continuousAt.continuousWithinAt (s:=Ioi a)) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn) :
    Iio b ∈ 𝓝[>] a)] with s hs hsb
  exact bound s ⟨hs,hsb⟩

/-- Consequence for small terminal cores with arbitrary rank and energy.
Only their conserved finite masses occur in the obstruction. -/
theorem terminal_mass_limit_lower {m : ℕ → ℕ} {τ d B seed : ℕ → ℝ}
    {z : (n : ℕ) → Fin (count (m n)) → ℂ} {a T K c C μ : ℝ}
    (hK : 0≤K) (hc : 0≤c) (ha : a<T) (hτ : Tendsto τ atTop (𝓝 T))
    (data : LevelTests (τ:=τ) z d B seed a K c C)
    (hm : Tendsto (fun n => QuadraticGalerkinODE.mass (z n)) atTop (𝓝 μ)) :
    K*(c*(T-a))^4 ≤ μ := by
  obtain ⟨last,_⟩ := tracking_at_first_mass_level data
  have lim := ((last.add ((hτ.sub_const a).const_mul c)).pow 4).const_mul K
  simp only [zero_add] at lim
  apply le_of_tendsto_of_tendsto lim hm
  filter_upwards [hτ.eventually (Ioi_mem_nhds ha)] with n hn
  exact duration_budget hK hc data n hn

theorem excludes_vanishing_mass {m : ℕ → ℕ} {τ d B seed : ℕ → ℝ}
    {z : (n : ℕ) → Fin (count (m n)) → ℂ} {a T K c C : ℝ}
    (hK : 0<K) (hc : 0<c) (ha : a<T) (hτ : Tendsto τ atTop (𝓝 T))
    (hm : Tendsto (fun n => QuadraticGalerkinODE.mass (z n)) atTop (𝓝 0)) :
    ¬ LevelTests (τ:=τ) z d B seed a K c C := by
  intro data
  exact (not_le_of_gt (mul_pos hK (pow_pos (mul_pos hc (sub_pos.mpr ha)) 4)))
    (terminal_mass_limit_lower hK.le hc.le ha hτ data hm)

#print axioms ball_le_terminal_mass
#print axioms duration_budget
#print axioms terminal_mass_limit_lower
#print axioms excludes_vanishing_mass
end HBL.TypeIIDynamicSelection.FirstCrossingMassBudget
