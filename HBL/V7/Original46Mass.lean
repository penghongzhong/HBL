module
public import HBL.V7.Original38Decay
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A differentiated quartic moment test before the change of scale.
It permits moving cutoffs: only the integrated derivative is compared to
the mass. No positive mass lower bound is used. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item46
open Original38

abbrev Radiation := ℝ → ℝ → ℂ
def d (ν κ : ℝ) (z : Radiation) := coefficient ν (fun t => κ * moment0 (z t))

variable {ν κ θ M H s : ℝ} {z : Radiation}

structure Jet (z : Radiation) (H s : ℝ) where
  g : ℝ → ℝ → ℝ
  U : Set ℝ
  B : ℝ → ℝ
  nbhd : U ∈ 𝓝 s
  meas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (fourth (z t)) (volume.restrict (Ioi (0:ℝ)))
  mg : AEStronglyMeasurable (g s) (volume.restrict (Ioi (0:ℝ)))
  diff : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ∀ t ∈ U,
    HasDerivAt (fun u => fourth (z u) r) (g t r) t
  localBound : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ∀ t ∈ U, ‖g t r‖ ≤ B r
  integrable : IntegrableOn B (Ioi 0)
  variation : (∫ r in Ioi (0:ℝ), ‖s * g s r‖) ≤ H * ∫ r in Ioi (0:ℝ), fourth (z s) r

theorem Jet.rate (h : Jet z H s)
    (hi : IntegrableOn (fourth (z s)) (Ioi 0)) (hk : 0 ≤ κ) :
    ∃ m', HasDerivAt (fun t => κ * moment0 (z t)) m' s ∧
      |s*m'| ≤ H * (κ * moment0 (z s)) := by
  obtain ⟨_,hh⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u => fourth (z u)) (F' := h.g) (bound := h.B)
    h.nbhd h.meas hi h.mg h.localBound h.integrable h.diff
  refine ⟨_,(hh.const_mul (4*Real.pi)).const_mul κ,?_⟩
  have ht : |s * ∫ r in Ioi (0:ℝ), h.g s r| ≤ H * ∫ r in Ioi (0:ℝ), fourth (z s) r := by
    rw [← integral_const_mul,← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans h.variation
  rw [mul_left_comm s κ,mul_left_comm s (4*Real.pi),abs_mul,abs_mul,abs_of_nonneg hk,
      abs_of_pos (by positivity : 0 < 4*Real.pi)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 4*Real.pi)) hk).trans_eq
  unfold moment0
  ring

structure Exterior (z : Radiation) (ν θ M H : ℝ) : Prop where
  angle : 0 < θ
  nonneg : 0 ≤ M
  mass : ∀ s ≥ 256, moment0 (z s) ≤ M
  second : ∀ s ≥ 256, moment2 (z s) ≤ M
  finite : ∀ s ≥ 256, IntegrableOn (fourth (z s)) (Ioi (exteriorRadius ν θ s))
  gap : ∀ s ≥ 256, ∀ r ∈ Ioo 0 (exteriorRadius ν θ s), z s r = 0
  jet : ∀ s ≥ 256, Nonempty (Jet z H s)

theorem mass_nonneg (z : ℝ → ℂ) : 0 ≤ moment0 z := by
  unfold moment0
  exact mul_nonneg (by positivity) (integral_nonneg (fun _ => by unfold fourth; positivity))

theorem Exterior.slow (F : Exterior z ν θ M H) (hν : 1 < ν) (hk : 0 ≤ κ)
    (hs : 256 ≤ s) :
    d ν κ z s = κ * potential (lengthScale ν s) (z s) 0 ∧
    DifferentiableAt ℝ (d ν κ z) s ∧
    0 ≤ d ν κ z s ∧
    d ν κ z s ≤ (2*ν)^(-exponent ν) * (κ*M) * s^(-exponent ν) ∧
    |s * deriv (d ν κ z) s| ≤ (H + exponent ν) * d ν κ z s := by
  obtain ⟨hL,_,_,hi,_,_,_,_,h0,_⟩ :=
    (original38_exterior_monopole hν F.angle).2.1 s hs (z s) (F.finite s hs) (F.gap s hs)
  obtain ⟨J⟩ := F.jet s hs
  obtain ⟨m',hd,hv⟩ := J.rate hi hk
  have hpos := mul_nonneg hk (mass_nonneg (z s))
  have hs' : 0 < s := by linarith
  obtain ⟨he,hb⟩ := coefficient_derivative hν hs' hd hpos hv
  refine ⟨?_,he.differentiableAt,mul_nonneg hL.le hpos,?_,hb⟩
  · rw [h0,d,coefficient]
    ring
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (F.mass s hs) hk) hL.le).trans_eq (by rw [length_factor hν hs']; ring)

theorem Exterior.square (F : Exterior z ν θ M H) (hν : 1 < ν) (hk : 0 ≤ κ) :
    IntegrableOn (fun t => (d ν κ z t)^2) (Ioi 256) := by
  have hu : ContinuousOn (fun t => κ * moment0 (z t)) (Ioi 256) := by
    intro s hs
    have hs' : 256 ≤ s := (mem_Ioi.mp hs).le
    obtain ⟨_,_,_,hi,_⟩ :=
      (original38_exterior_monopole hν F.angle).2.1 s hs' (z s) (F.finite s hs') (F.gap s hs')
    obtain ⟨J⟩ := F.jet s hs'
    obtain ⟨_,hd,_⟩ := J.rate hi hk
    exact hd.continuousAt.continuousWithinAt
  apply slow_upper (M := κ*M) hν (by norm_num) (fun t => κ * moment0 (z t))
    (hu.aestronglyMeasurable measurableSet_Ioi) _ 2 (by decide)
  intro s hs
  rw [abs_of_nonneg (mul_nonneg hk (mass_nonneg (z s)))]
  exact mul_le_mul_of_nonneg_left (F.mass s (mem_Ioi.mp hs).le) hk

#print axioms Jet.rate
#print axioms Exterior.slow
#print axioms Exterior.square
end HBL.V7.Item46
