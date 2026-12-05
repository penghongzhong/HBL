import HBL.V7.SphericalSeparated
import HBL.V7.PositiveConeVolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
Transport the genuine Euclidean volume of a cone to its product slices.
Then use Mathlib's definition of Haar surface measure to compute the
positive coordinate cap, rather than assume a spherical Jacobian.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped Pointwise ENNReal
namespace HBL.V7.Spherical
open HBL.V7.Cone

def split3 : E3 ≃ᵐ ℝ × E2 :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

theorem split3_preserves_volume :
    MeasurePreserving split3
      (volume : Measure E3) ((volume : Measure ℝ).prod (volume : Measure E2)) := by
  have h₁ := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h₃ := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have h₄ : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      (volume : Measure (ℝ × (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure E2)) :=
    MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ)) h₃
  exact h₁.trans (h₂.trans h₄)

theorem split3_fst (x : E3) : (split3 x).1 = x 0 := rfl

theorem split3_snd (x : E3) (i : Fin 2) :
    (split3 x).2 i = x i.succ := by
  change x ((0 : Fin 3).succAbove i) = x i.succ
  rw [Fin.succAbove_zero]

theorem split3_norm_sq (x : E3) :
    ‖x‖^2 = (split3 x).1^2+‖(split3 x).2‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ,split3_fst]
  simp_rw [split3_snd]

def coord (ω : S2) : ℝ := (ω : E3) 0

theorem coord_measurable : Measurable coord := by
  unfold coord
  fun_prop

def cap (s : ℝ) : Set S2 := {ω | s < coord ω}

theorem cap_measurable (s : ℝ) : MeasurableSet (cap s) := by
  exact coord_measurable measurableSet_Ioi

theorem cone_split_characterization (s : ℝ) (hs : 0 < s) (x : E3) :
    split3 x ∈ HBL.V7.Cone.cone s ↔
      0 < ‖x‖ ∧ ‖x‖ < 1 ∧ s*‖x‖ < x 0 := by
  have hn := split3_norm_sq x
  rw [split3_fst] at hn
  change ((split3 x).1 ∈ Ioc (0:ℝ) 1 ∧
    ‖(split3 x).2‖^2 < 1-(split3 x).1^2 ∧
    s^2*‖(split3 x).2‖^2 < (1-s^2)*(split3 x).1^2) ↔ _
  rw [split3_fst]
  have hnorm : ‖x‖^2 < 1 ↔ ‖x‖ < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg x) (zero_le_one : (0:ℝ) ≤ 1))
  have hcoord : (x 0)^2 ≤ ‖x‖^2 := by nlinarith [sq_nonneg ‖(split3 x).2‖]
  have hcross : s^2*‖(split3 x).2‖^2 < (1-s^2)*(x 0)^2 ↔
      (s*‖x‖)^2 < (x 0)^2 := by
    have he : s^2*‖x‖^2 = s^2*((x 0)^2+‖(split3 x).2‖^2) :=
      congrArg (fun y : ℝ => s^2*y) hn
    rw [mul_pow]
    constructor <;> intro h <;> nlinarith
  rw [hcross]
  constructor
  · rintro ⟨hx,hball,hc⟩
    have hx0 := hx.1
    have hn0 : 0 < ‖x‖ := by
      by_contra! h
      have he : ‖x‖ = 0 := le_antisymm h (norm_nonneg x)
      rw [he] at hcoord
      nlinarith [sq_pos_of_ne_zero hx0.ne']
    exact ⟨hn0,hnorm.mp (by linarith),
      (sq_lt_sq₀ (mul_nonneg hs.le (norm_nonneg x)) hx0.le).1 hc⟩
  · rintro ⟨hn0,hn1,hc⟩
    have hx0 : 0 < x 0 := (mul_pos hs hn0).trans hc
    have hx1 : x 0 ≤ 1 := by
      have h := hnorm.mpr hn1
      by_contra! hbad
      nlinarith [sq_nonneg (x 0-1)]
    exact ⟨⟨hx0,hx1⟩,by linarith [hnorm.mpr hn1],
      (sq_lt_sq₀ (mul_nonneg hs.le (norm_nonneg x)) hx0.le).2 hc⟩

theorem cap_cone_characterization (s : ℝ) (x : E3) :
    x ∈ (Ioo (0:ℝ) 1) • ((↑) '' cap s) ↔
      0 < ‖x‖ ∧ ‖x‖ < 1 ∧ s*‖x‖ < x 0 := by
  constructor
  · rintro ⟨t,ht,y,⟨ω,hω,rfl⟩,rfl⟩
    have hn : ‖t • (ω : E3)‖ = t := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,norm_sphere_point,mul_one]
    rw [hn,PiLp.smul_apply,smul_eq_mul]
    have hc : s < (ω : E3) 0 := hω
    exact ⟨ht.1,ht.2,by nlinarith [mul_lt_mul_of_pos_left hc ht.1]⟩
  · rintro ⟨hn0,hn1,hc⟩
    let y : E3 := (‖x‖)⁻¹ • x
    have hy : ‖y‖ = 1 := by
      unfold y
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn0),
        inv_mul_cancel₀ hn0.ne']
    let ω : S2 := ⟨y,by simpa only [mem_sphere,dist_zero_right] using hy⟩
    have hω : ω ∈ cap s := by
      change s < ((‖x‖)⁻¹ • x) 0
      rw [PiLp.smul_apply,smul_eq_mul,← div_eq_inv_mul]
      exact (lt_div_iff₀ hn0).2 hc
    refine ⟨‖x‖,⟨hn0,hn1⟩,y,⟨ω,hω,rfl⟩,?_⟩
    change ‖x‖ • ((‖x‖)⁻¹ • x) = x
    rw [smul_smul,mul_inv_cancel₀ hn0.ne',one_smul]

theorem cap_cone_preimage (s : ℝ) (hs : 0 < s) :
    split3 ⁻¹' HBL.V7.Cone.cone s =
      (Ioo (0:ℝ) 1) • ((↑) '' cap s) := by
  ext x
  exact (cone_split_characterization s hs x).trans (cap_cone_characterization s x).symm

theorem positive_cap_measure (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    surface (cap s) = ENNReal.ofReal (2*Real.pi*(1-s)) := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hp := split3_preserves_volume.measure_preimage (cone_measurable s).nullMeasurableSet
  rw [cap_cone_preimage s hs,positive_cone_volume s hs hs1] at hp
  unfold surface
  rw [Measure.toSphere_apply' _ (cap_measurable s),hdim,hp]
  have hnon : 0 ≤ 2*Real.pi*(1-s)/3 := by positivity
  rw [show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  congr 1
  ring

#print axioms split3_preserves_volume
#print axioms split3_norm_sq
#print axioms cone_split_characterization
#print axioms cap_cone_characterization
#print axioms positive_cap_measure
end HBL.V7.Spherical
