import HBL.V7.KernelAudit
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
V7 environment 3 on the genuine unit sphere with its Haar surface measure.
The separated bound is established directly by reverse triangle inequality;
no angular-logarithm integration identity is assumed.
-/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace HBL.V7.Spherical
open HBL.Modulation.AffineTail

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S2 := sphere (0 : E3) 1

def surface : Measure S2 := (volume : Measure E3).toSphere

instance : IsFiniteMeasure surface := by
  unfold surface
  infer_instance

theorem surface_mass : surface.real univ = 4 * Real.pi := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hvol : (volume : Measure E3).real (ball (0 : E3) 1) =
      Real.pi * 4 / 3 := by
    simp [measureReal_def, EuclideanSpace.volume_ball_fin_three,
      (by positivity : 0 ≤ Real.pi * 4 / 3)]
  unfold surface
  rw [Measure.toSphere_real_apply_univ,hdim,hvol]
  norm_num
  ring

def pointKernel (e : E3) (r ρ : ℝ) (ω : S2) : ℝ :=
  ‖r • e - ρ • (ω : E3)‖⁻¹ ^ 2

def angularIntegral (e : E3) (r ρ : ℝ) : ℝ :=
  ∫ ω : S2, pointKernel e r ρ ω ∂surface

theorem norm_sphere_point (ω : S2) : ‖(ω : E3)‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using ω.property

theorem separated_distance_lower (e : E3) (he : ‖e‖ = 1)
    (r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ)
    (hsep : 2 * min r ρ ≤ max r ρ) (ω : S2) :
    max r ρ / 2 ≤ ‖r • e - ρ • (ω : E3)‖ := by
  have h := abs_norm_sub_norm_le (r • e) (ρ • (ω : E3))
  rw [norm_smul,norm_smul,he,norm_sphere_point ω,Real.norm_eq_abs,
    abs_of_pos hr,abs_of_pos hρ,mul_one,mul_one] at h
  rcases le_total ρ r with hle | hle
  · rw [max_eq_left hle,min_eq_right hle] at hsep
    rw [max_eq_left hle]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
    linarith
  · rw [max_eq_right hle,min_eq_left hle] at hsep
    rw [max_eq_right hle]
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
    linarith

theorem separated_point_bound (e : E3) (he : ‖e‖ = 1)
    (r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ)
    (hsep : 2 * min r ρ ≤ max r ρ) (ω : S2) :
    pointKernel e r ρ ω ≤ 4 * (max r ρ)⁻¹ ^ 2 := by
  have hM : 0 < max r ρ := lt_max_of_lt_left hr
  have h := separated_distance_lower e he r ρ hr hρ hsep ω
  have hd : 0 < ‖r • e - ρ • (ω : E3)‖ := by linarith
  have hinv := (inv_le_inv₀ hd (show 0 < max r ρ / 2 by positivity)).2 h
  unfold pointKernel
  calc
    _ ≤ (max r ρ / 2)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hinv 2
    _ = _ := by field_simp [hM.ne']; ring

theorem angular_separated (e : E3) (he : ‖e‖ = 1)
    (r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ)
    (hsep : 2 * min r ρ ≤ max r ρ) :
    angularIntegral e r ρ ≤ 16 * Real.pi * (max r ρ)⁻¹ ^ 2 := by
  let C : ℝ := 4 * (max r ρ)⁻¹ ^ 2
  have hb (ω : S2) : pointKernel e r ρ ω ≤ C :=
    separated_point_bound e he r ρ hr hρ hsep ω
  have hc : Integrable (fun _ : S2 => C) surface := integrable_const _
  have hmeas : AEStronglyMeasurable (pointKernel e r ρ) surface := by
    have hm : Measurable (pointKernel e r ρ) := by
      unfold pointKernel
      fun_prop
    exact hm.aestronglyMeasurable
  have hi : Integrable (pointKernel e r ρ) surface := by
    refine hc.mono' hmeas ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hb ω
  unfold angularIntegral
  calc
    _ ≤ ∫ _ : S2, C ∂surface := integral_mono hi hc hb
    _ = _ := by rw [integral_const,surface_mass,smul_eq_mul]; unfold C; ring

theorem separated_radii_environment :
    ∃ C : ℝ, 0 < C ∧
      ∀ (e : E3), ‖e‖ = 1 →
      ∀ r ρ : ℝ, 0 < r → 0 < ρ → 2 * min r ρ ≤ max r ρ →
      angularIntegral e r ρ ≤ C * (max r ρ)⁻¹ ^ 2 ∧
      |hartreeKernel r ρ| ≤ C * (max r ρ)⁻¹ ^ 4 * min r ρ *
        (kernelBracket (min r ρ))⁻¹ ^ 3 := by
  let C : ℝ := 16 * Real.pi + 4 * |8 * Real.pi * hartreeKappa|
  have hπ : 0 < 16 * Real.pi := by positivity
  have hK : 0 ≤ 4 * |8 * Real.pi * hartreeKappa| := by positivity
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro e he r ρ hr hρ hsep
  have hm : 0 < min r ρ := lt_min hr hρ
  have hC₁ : 16 * Real.pi ≤ C := by dsimp [C]; linarith
  have hC₂ : 4 * |8 * Real.pi * hartreeKappa| ≤ C := by dsimp [C]; linarith
  constructor
  · exact (angular_separated e he r ρ hr hρ hsep).trans
      (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _))
  · have hpow : 0 ≤ (max r ρ)⁻¹ ^ 4 := by positivity
    have hbr : 0 ≤ (kernelBracket (min r ρ))⁻¹ ^ 3 :=
      pow_nonneg (inv_nonneg.mpr (kernelBracket_pos _).le) _
    exact (hartreeKernel_separated r ρ hr hρ hsep).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₂ hpow) hm.le) hbr)

#print axioms surface_mass
#print axioms separated_distance_lower
#print axioms angular_separated
#print axioms separated_radii_environment
end HBL.V7.Spherical
