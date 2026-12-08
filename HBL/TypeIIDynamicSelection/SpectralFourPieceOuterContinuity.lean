import HBL.TypeIIDynamicSelection.SpectralFourPieceOuterResidual
import HBL.AffineTailLogFarBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection
open HBL.Modulation.Monopole HBL.Modulation.AffineTail

private theorem compact_density_outer_row_bound (D : ℝ → ℝ) (R A x y : ℝ)
    (hRA : R < A) (hAx : A < x) (hy : 0 < y) (hz : ∀ z, R < z → D z = 0) :
    ‖y * hartreeRadialLog x y * D y‖ ≤ (2 / (A-R)) * (y^2 * |D y|) := by
  by_cases hRy : y ≤ R
  · have hxy : y < x := (hRy.trans_lt hRA).trans hAx
    have hlog := radialLog_far_nonneg_le y x hy hxy
    have hs : hartreeRadialLog x y = Real.log ((y+x)/|y-x|) := by
      unfold hartreeRadialLog
      rw [add_comm x y,abs_sub_comm x y]
    have hden : 2 * y / (x-y) ≤ 2 * y / (A-R) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hRA) (by linarith)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hy,hs,abs_of_nonneg hlog.1]
    calc
      _ ≤ y * (2*y/(A-R)) * |D y| := by
        gcongr
        exact hlog.2.trans hden
      _ = _ := by ring
  · rw [hz y (lt_of_not_ge hRy)]
    simp

private theorem compact_density_outer_row_meas (D : ℝ → ℝ) (hD : Measurable D) (x : ℝ) :
    Measurable (fun y => y * hartreeRadialLog x y * D y) := by
  unfold hartreeRadialLog
  fun_prop

/-- Integrability and continuity of the actual normalized radial Riesz potential
outside the support of an arbitrary signed density of finite three-dimensional mass. -/
theorem compact_density_outer_potential_continuous (D : ℝ → ℝ) {R r : ℝ}
    (hR : 0 ≤ R) (hr : R < r) (hD : Measurable D) (hz : ∀ z, R < z → D z = 0)
    (hm : IntegrableOn (fun y => y^2 * |D y|) (Ioi (0:ℝ))) :
    IntegrableOn (fun y => y * hartreeRadialLog r y * D y) (Ioi (0:ℝ)) ∧
    ContinuousAt (radialHartreePotential D) r := by
  let A := (R+r)/2
  have hRA : R < A := by dsimp [A]; linarith
  have hAr : A < r := by dsimp [A]; linarith
  let ν : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have hdom : Integrable (fun y => (2/(A-R)) * (y^2*|D y|)) ν := hm.const_mul _
  have hb (x : ℝ) (hx : A < x) : ∀ᵐ y ∂ν,
      ‖y * hartreeRadialLog x y * D y‖ ≤ (2/(A-R)) * (y^2 * |D y|) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
    exact compact_density_outer_row_bound D R A x y hRA hx hy hz
  refine ⟨hdom.mono' (compact_density_outer_row_meas D hD r).aestronglyMeasurable (hb r hAr), ?_⟩
  have hcont : ContinuousAt (fun x => ∫ y, y * hartreeRadialLog x y * D y ∂ν) r := by
    refine continuousAt_of_dominated (bound := fun y => (2/(A-R)) * (y^2 * |D y|))
      (Eventually.of_forall (fun x => (compact_density_outer_row_meas D hD x).aestronglyMeasurable)) ?_ hdom ?_
    · filter_upwards [Ioi_mem_nhds hAr] with x hx
      exact hb x hx
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
      by_cases hRy : y ≤ R
      · have hy' : 0 < y := hy
        have hd : |r-y| ≠ 0 := abs_ne_zero.mpr (by linarith)
        have hn : r+y ≠ 0 := by linarith
        unfold hartreeRadialLog
        exact (continuousAt_const.mul (((continuousAt_id.add continuousAt_const).div
          (continuousAt_id.sub continuousAt_const).abs hd).log (div_ne_zero hn hd))).mul continuousAt_const
      · simp [hz y (lt_of_not_ge hRy),continuousAt_const]
  have hr0 : r ≠ 0 := ne_of_gt (hR.trans_lt hr)
  exact (continuousAt_const.div continuousAt_id hr0).mul hcont

/-- The full nonlinear residual difference of the actual spectral four-piece
correction and its background is continuous throughout the outer collar.
The input is the volume mass of the same global quartic density difference. -/
theorem spectral_four_piece_outer_residual_gap_continuous
    (P : ActualHartreeSpectralFourPieceMovingPacket) (U : ℝ → ℝ → ℂ)
    (b omega s r : ℝ) (ha : 0 < P.physical.a s) (hB : 0 < P.physical.B)
    (hL : ContinuousAt P.physical.L s) (hA : ContinuousAt P.physical.a s)
    (hr : spectralFourPieceOuterRadius P s < r) (hU : ContinuousAt (U s) r)
    (hbase : ∀ x, spectralFourPieceOuterRadius P s < x → IntegrableOn
      (fun y => y * hartreeRadialLog x y * ‖U s y‖^4) (Ioi (0:ℝ)))
    (hD : Measurable (fun y => ‖U s y + actualHartreeSpectralFullFourPieceMovingField P s y‖^4 - ‖U s y‖^4))
    (hm : IntegrableOn (fun y => y^2 * |‖U s y + actualHartreeSpectralFullFourPieceMovingField P s y‖^4
      - ‖U s y‖^4|) (Ioi (0:ℝ))) :
    ContinuousAt (fun x => complexRadialRenormalizedResidual
      (fun t y => U t y + actualHartreeSpectralFullFourPieceMovingField P t y) b omega s x -
      complexRadialRenormalizedResidual U b omega s x) r := by
  let Q := actualHartreeSpectralFullFourPieceMovingField P
  let R := spectralFourPieceOuterRadius P s
  let D := fun y => ‖U s y + Q s y‖^4 - ‖U s y‖^4
  have hR : 0 ≤ R := (mul_nonneg ha.le (by positivity : 0 ≤ P.physical.B + 2*(P.physical.B / 3))).trans (le_max_right _ _)
  have hZ (z : ℝ) (hz : R < z) : D z = 0 := by
    have hQ : Q s z = 0 := spectral_four_piece_zero_on_outer_collar P s z ha hB hz
    simp [D,hQ]
  have hc := (compact_density_outer_potential_continuous D hR hr hD hZ hm).2
  have hpot (x : ℝ) (hx : R < x) :
      radialHartreePotential (fun y => ‖U s y + Q s y‖^4) x -
      radialHartreePotential (fun y => ‖U s y‖^4) x = radialHartreePotential D x := by
    have hi := (compact_density_outer_potential_continuous D hR hx hD hZ hm).1
    have hsplit : (fun y => y * hartreeRadialLog x y * ‖U s y + Q s y‖^4) =
        (fun y => y * hartreeRadialLog x y * ‖U s y‖^4 + y * hartreeRadialLog x y * D y) := by
      funext y
      dsimp [D]
      ring
    unfold radialHartreePotential
    rw [hsplit,integral_add (hbase x hx) hi]
    ring
  have he : (fun x => complexRadialRenormalizedResidual (fun t y => U t y + Q t y) b omega s x -
      complexRadialRenormalizedResidual U b omega s x) =ᶠ[𝓝 r]
      (fun x => (radialHartreePotential D x : ℂ) * ((‖U s x‖^2 : ℝ) : ℂ) * U s x) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have h := spectral_four_piece_outer_residual_gap P U b omega s x ha hB hL hA hx
    change _ = ((radialHartreePotential (fun y => ‖U s y + Q s y‖^4) x
      - radialHartreePotential (fun y => ‖U s y‖^4) x : ℝ) : ℂ) * (‖U s x‖^2 : ℝ) * U s x at h
    rw [hpot x hx] at h
    exact h
  exact (((Complex.continuous_ofReal.continuousAt.comp hc).mul
    (Complex.continuous_ofReal.continuousAt.comp (hU.norm.pow 2))).mul hU).congr_of_eventuallyEq he

#print axioms compact_density_outer_potential_continuous
#print axioms spectral_four_piece_outer_residual_gap_continuous
end HBL.TypeIIDynamicSelection
