import HBL.TypeIIDynamicSelection.ActualHartreeSpectralFourPieceFinitePDETelescoping
import Mathlib.Tactic

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection
open HBL.Modulation.Monopole HBL.Modulation.AffineTail

/-- The physical repair has already vanished after five thirds of the
upper Kummer radius. The maximum also accounts for the Fredholm region. -/
def spectralFourPieceOuterRadius (P : ActualHartreeSpectralFourPieceMovingPacket) (t : ℝ) : ℝ :=
  max (P.physical.L t) (P.physical.a t * (P.physical.B + 2 * (P.physical.B / 3)))

theorem spectral_four_piece_zero_on_outer_collar (P : ActualHartreeSpectralFourPieceMovingPacket)
    (t r : ℝ) (ha : 0 < P.physical.a t) (hB : 0 < P.physical.B)
    (hr : spectralFourPieceOuterRadius P t < r) :
    actualHartreeSpectralFullFourPieceMovingField P t r = 0 := by
  have hL : P.physical.L t < r := (le_max_left _ _).trans_lt hr
  have hcut : P.physical.a t * (P.physical.B + 2 * (P.physical.B / 3)) < r :=
    (le_max_right _ _).trans_lt hr
  have hK : P.physical.a t * P.physical.B < r := by
    exact (mul_lt_mul_of_pos_left (by linarith : P.physical.B <
      P.physical.B + 2 * (P.physical.B / 3)) ha).trans hcut
  have hz : P.physical.B + 2 * (P.physical.B / 3) < r / P.physical.a t :=
    (lt_div_iff₀ ha).2 (by simpa only [mul_comm] using hcut)
  have hχ := cutoff_one_of_two_le ((r / P.physical.a t - P.physical.B) / (P.physical.B / 3))
    ((le_div_iff₀ (by positivity : 0 < P.physical.B / 3)).2 (by linarith))
  simp [actualHartreeSpectralFullFourPieceMovingField, actualHartreeInnerKummerSpectralFourPiece,
    actualPhysicalMatchedKummerC1Splice, not_le.mpr hL, not_le.mpr hK,
    actualKummerPhysicalInterfaceRepair, actualKummerInterfaceRepair, actualKummerRepairCutoff,
    actualOneLayerInnerOverlapCutoff, hχ]

private theorem spectral_four_piece_outer_germs (P : ActualHartreeSpectralFourPieceMovingPacket)
    (s r : ℝ) (ha : 0 < P.physical.a s) (hB : 0 < P.physical.B)
    (hL : ContinuousAt P.physical.L s) (hA : ContinuousAt P.physical.a s)
    (hr : spectralFourPieceOuterRadius P s < r) :
    (fun t => actualHartreeSpectralFullFourPieceMovingField P t r) =ᶠ[𝓝 s] (fun _ => 0) ∧
    actualHartreeSpectralFullFourPieceMovingField P s =ᶠ[𝓝 r] (fun _ => 0) := by
  have hc : ContinuousAt (spectralFourPieceOuterRadius P) s :=
    hL.max (hA.mul continuousAt_const)
  constructor
  · filter_upwards [hA.eventually (Ioi_mem_nhds ha), hc.eventually (Iio_mem_nhds hr)]
      with t hat hrt
    exact spectral_four_piece_zero_on_outer_collar P t r hat hB hrt
  · filter_upwards [Ioi_mem_nhds hr] with y hy
    exact spectral_four_piece_zero_on_outer_collar P s y ha hB hy

/-- The original full PDE residual of the actual moving correction is zero
on an open collar including its nominal last interface. -/
theorem spectral_four_piece_full_residual_outer_zero (P : ActualHartreeSpectralFourPieceMovingPacket)
    (b omega s r : ℝ) (ha : 0 < P.physical.a s) (hB : 0 < P.physical.B)
    (hL : ContinuousAt P.physical.L s) (hA : ContinuousAt P.physical.a s)
    (hr : spectralFourPieceOuterRadius P s < r) :
    complexRadialRenormalizedResidual (actualHartreeSpectralFullFourPieceMovingField P) b omega s r = 0 := by
  obtain ⟨ht,hx⟩ := spectral_four_piece_outer_germs P s r ha hB hL hA hr
  have h0 := spectral_four_piece_zero_on_outer_collar P s r ha hB hr
  simp only [complexRadialRenormalizedResidual, complexRadialLaplacian, complexRadialDilation,
    complexRadialHartreeNonlinearity, ht.deriv_eq, hx.deriv.deriv_eq, hx.deriv_eq, h0]
  simp

/-- Against any background the actual full residual retains its globally
computed difference of Hartree potentials on this whole exterior region. -/
theorem spectral_four_piece_outer_residual_gap (P : ActualHartreeSpectralFourPieceMovingPacket)
    (U : ℝ → ℝ → ℂ) (b omega s r : ℝ) (ha : 0 < P.physical.a s) (hB : 0 < P.physical.B)
    (hL : ContinuousAt P.physical.L s) (hA : ContinuousAt P.physical.a s)
    (hr : spectralFourPieceOuterRadius P s < r) :
    let Q := actualHartreeSpectralFullFourPieceMovingField P
    complexRadialRenormalizedResidual (fun t y => U t y + Q t y) b omega s r -
      complexRadialRenormalizedResidual U b omega s r =
    ((radialHartreePotential (fun y => ‖U s y + Q s y‖^4) r -
      radialHartreePotential (fun y => ‖U s y‖^4) r : ℝ) : ℂ) * (‖U s r‖^2 : ℝ) * U s r := by
  let Q := actualHartreeSpectralFullFourPieceMovingField P
  obtain ⟨ht,hx⟩ := spectral_four_piece_outer_germs P s r ha hB hL hA hr
  have ht' : (fun t => U t r + Q t r) =ᶠ[𝓝 s] (fun t => U t r) := by
    filter_upwards [ht] with t ht
    change Q t r = 0 at ht
    rw [ht,add_zero]
  have hx' : (fun y => U s y + Q s y) =ᶠ[𝓝 r] U s := by
    filter_upwards [hx] with y hy
    change Q s y = 0 at hy
    rw [hy,add_zero]
  have hv : Q s r = 0 := spectral_four_piece_zero_on_outer_collar P s r ha hB hr
  dsimp only
  change complexRadialRenormalizedResidual (fun t y => U t y + Q t y) b omega s r -
      complexRadialRenormalizedResidual U b omega s r = _
  simp only [complexRadialRenormalizedResidual,complexRadialLaplacian,complexRadialDilation,
    complexRadialHartreeNonlinearity, ht'.deriv_eq,hx'.deriv.deriv_eq,hx'.deriv_eq,hv,
    add_zero,Complex.ofReal_sub]
  ring

/-- In physical three-space, the nominal outer sphere has an entire open
neighborhood on which the moving packet's full residual is exactly zero. -/
theorem spectral_four_piece_outer_sphere_residual_germ (P : ActualHartreeSpectralFourPieceMovingPacket)
    (b omega s : ℝ) (ha : 0 < P.physical.a s) (hB : 0 < P.physical.B)
    (horder : P.physical.L s < 2 * P.physical.a s * P.physical.B)
    (hL : ContinuousAt P.physical.L s) (hA : ContinuousAt P.physical.a s)
    (x : EuclideanSpace ℝ (Fin 3)) (hsphere : ‖x‖ = 2 * P.physical.a s * P.physical.B) :
    (fun y : EuclideanSpace ℝ (Fin 3) => complexRadialRenormalizedResidual
      (actualHartreeSpectralFullFourPieceMovingField P) b omega s ‖y‖) =ᶠ[𝓝 x] (fun _ => 0) := by
  have hc : spectralFourPieceOuterRadius P s < ‖x‖ := by
    rw [hsphere]
    refine max_lt_iff.mpr ⟨horder, ?_⟩
    have h := mul_pos ha hB
    nlinarith
  filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hc)] with y hy
  exact spectral_four_piece_full_residual_outer_zero P b omega s ‖y‖ ha hB hL hA hy

#print axioms spectral_four_piece_zero_on_outer_collar
#print axioms spectral_four_piece_full_residual_outer_zero
#print axioms spectral_four_piece_outer_residual_gap
#print axioms spectral_four_piece_outer_sphere_residual_germ
end HBL.TypeIIDynamicSelection
