import HBL.TypeIIDynamicSelection.ActualHartreeComplexTaylorBubbleBound
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! Full first phase variation of the physical Hartree linearization, including
the local multiplier and the real and imaginary directions of a complex test. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.FullPhaseHessian
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def background (B : ℝ → ℝ) (b x : ℝ) : ℂ := ⟨bubble x, b * B x⟩

/-- The real and imaginary components of the first phase variation are both
retained. All radial potentials use the original Hartree normalization. -/
def firstVariation (B : ℝ → ℝ) (h : ℝ → ℂ) (r : ℝ) : ℂ :=
  (radialHartreePotential (fun x => bubble x ^ 4) r : ℂ) *
    ((2 * bubble r * B r : ℝ) * (⟨(h r).im, (h r).re⟩ : ℂ)) +
  (radialHartreePotential (fun x => 4 * bubble x ^ 2 * B x * (h x).im) r : ℂ) *
    (bubble r : ℂ) ^ 3 +
  (radialHartreePotential (fun x => 4 * bubble x ^ 3 * (h x).re) r : ℂ) *
    ((bubble r ^ 2 * B r : ℝ) * Complex.I)

private def Row (r : ℝ) (F : ℝ → ℝ) : Prop :=
  IntegrableOn (fun x => x * hartreeRadialLog r x * F x) (Ioi 0)

private theorem row_mix {r : ℝ} {F G : ℝ → ℝ} (b : ℝ) (hF : Row r F) (hG : Row r G) :
    Row r (fun x => F x + b * G x) ∧
      radialHartreePotential (fun x => F x + b * G x) r =
        radialHartreePotential F r + b * radialHartreePotential G r := by
  have eq (x : ℝ) : x * hartreeRadialLog r x * (F x + b * G x) =
      x * hartreeRadialLog r x * F x + b * (x * hartreeRadialLog r x * G x) := by ring
  unfold Row at hF hG
  constructor
  · unfold Row
    simp only [eq]
    exact hF.add (hG.const_mul b)
  · unfold radialHartreePotential
    simp only [eq, integral_add hF (hG.const_mul b), integral_const_mul]
    ring

private def bg2 (B : ℝ → ℝ) (x : ℝ) : ℝ := 2 * bubble x ^ 2 * B x ^ 2
private def bg4 (B : ℝ → ℝ) (x : ℝ) : ℝ := B x ^ 4
private def d0 (h : ℝ → ℂ) (x : ℝ) : ℝ := 4 * bubble x ^ 3 * (h x).re
private def d1 (B : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ) : ℝ := 4 * bubble x ^ 2 * B x * (h x).im
private def d2 (B : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ) : ℝ := 4 * bubble x * B x ^ 2 * (h x).re
private def d3 (B : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ) : ℝ := 4 * B x ^ 3 * (h x).im

private theorem compact_row {F : ℝ → ℝ} (hF : Continuous F) (hS : HasCompactSupport F)
    {r : ℝ} (hr : 0 < r) : Row r F := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hF.continuousOn
  apply radialHartreePotential_integrable F hF.measurable hS (M := max M 0) _ hr
  intro x
  by_cases hx : x ∈ tsupport F
  · exact (hM x hx).trans (le_max_left _ _)
  · have hz : F x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support F from hn))
    rw [hz, abs_zero]
    exact le_max_right _ _

private theorem polynomial_rows (B : ℝ → ℝ) (h : ℝ → ℂ)
    (hB : Continuous B) (sB : HasCompactSupport B)
    (hh : Continuous h) (sh : HasCompactSupport h) (b r : ℝ) (hr : 0 < r) :
    radialHartreePotential (fun x => ‖background B b x‖ ^ 4) r =
      radialHartreePotential (fun x => bubble x ^ 4) r +
        b ^ 2 * (radialHartreePotential (bg2 B) r + b ^ 2 * radialHartreePotential (bg4 B) r) ∧
    radialHartreePotential (fun x => actualHartreeComplexDensityLinear (background B b x) (h x)) r =
      radialHartreePotential (d0 h) r + b * (radialHartreePotential (d1 B h) r +
        b * (radialHartreePotential (d2 B h) r + b * radialHartreePotential (d3 B h) r)) := by
  have hW : Continuous bubble := by
    unfold bubble
    fun_prop (discharger := intros; positivity)
  have s₂ : HasCompactSupport (fun x => B x ^ 2) :=
    sB.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  have s₄ : HasCompactSupport (bg4 B) :=
    sB.comp_left (g := fun x : ℝ => x ^ 4) (by norm_num)
  have sr : HasCompactSupport (fun x => (h x).re) := sh.comp_left (g := Complex.re) Complex.zero_re
  have si : HasCompactSupport (fun x => (h x).im) := sh.comp_left (g := Complex.im) Complex.zero_im
  have a0 : Row r (fun x => bubble x ^ 4) := radialHartreeBubble_four_integrable hr
  have a2 : Row r (bg2 B) := compact_row (F := bg2 B) (by unfold bg2; fun_prop) s₂.mul_left hr
  have a4 : Row r (bg4 B) := compact_row (F := bg4 B) (by unfold bg4; fun_prop) s₄ hr
  have e0 : Row r (d0 h) := compact_row (F := d0 h) (by unfold d0; fun_prop) sr.mul_left hr
  have e1 : Row r (d1 B h) := compact_row (F := d1 B h) (by unfold d1; fun_prop) si.mul_left hr
  have e2 : Row r (d2 B h) := compact_row (F := d2 B h) (by unfold d2; fun_prop) sr.mul_left hr
  have e3 : Row r (d3 B h) := compact_row (F := d3 B h) (by unfold d3; fun_prop) si.mul_left hr
  have ea (x : ℝ) : ‖background B b x‖ ^ 4 =
        bubble x ^ 4 + b ^ 2 * (bg2 B x + b ^ 2 * bg4 B x) := by
    rw [show ‖background B b x‖ ^ 4 = (‖background B b x‖ ^ 2) ^ 2 by ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, background, bg2, bg4]
    ring
  have ed (x : ℝ) : actualHartreeComplexDensityLinear (background B b x) (h x) =
      d0 h x + b * (d1 B h x + b * (d2 B h x + b * d3 B h x)) := by
    simp only [actualHartreeComplexDensityLinear, actualHartreeComplexRealPair,
      Complex.sq_norm, Complex.normSq_apply, background, d0, d1, d2, d3]
    ring
  have A := row_mix (b^2) a2 a4
  have D := row_mix b e2 e3
  have E := row_mix b e1 D.1
  constructor
  · simp only [ea, (row_mix (b^2) a0 A.1).2, A.2]
  · simp only [ed, (row_mix b e0 E.1).2, E.2, D.2]

private def q0 (w : ℝ) (u : ℂ) : ℂ := (w^2 : ℝ) * u + (2*w^2*u.re : ℝ)
private def q1 (w v : ℝ) (u : ℂ) : ℂ := (2*w*v : ℝ) * (⟨u.im, u.re⟩ : ℂ)
private def q2 (v : ℝ) (u : ℂ) : ℂ := (v^2 : ℝ) * u + (2*v^2*u.im : ℝ) * Complex.I
private def c0 (w : ℝ) : ℂ := (w : ℂ)^3
private def c1 (w v : ℝ) : ℂ := (w^2*v : ℝ) * Complex.I
private def c2 (w v : ℝ) : ℂ := (w*v^2 : ℝ)
private def c3 (v : ℝ) : ℂ := (v^3 : ℝ) * Complex.I

private theorem local_factors (w v b : ℝ) (u : ℂ) :
    actualHartreeComplexCubicLinear (⟨w,b*v⟩ : ℂ) u =
        q0 w u + b * (q1 w v u + b * q2 v u) ∧
    actualHartreeComplexCubic (⟨w,b*v⟩ : ℂ) =
        c0 w + b * (c1 w v + b * (c2 w v + b * c3 v)) := by
  constructor <;> apply Complex.ext <;>
    simp [actualHartreeComplexCubicLinear, actualHartreeComplexRealPair,
      actualHartreeComplexCubic, q0, q1, q2, c0, c1, c2, c3, Complex.sq_norm,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow] <;> ring

/-- Seven real observations determine the complete operator family on each test. -/
theorem degree_six_model (B : ℝ → ℝ) (h : ℝ → ℂ)
    (hB : Continuous B) (sB : HasCompactSupport B)
    (hh : Continuous h) (sh : HasCompactSupport h) (r : ℝ) (hr : 0 < r) :
    ∃ a₂ a₃ a₄ a₅ a₆ : ℂ, ∀ b : ℝ,
      actualHartreeComplexLinearization (background B b) h r =
        actualHartreeComplexLinearization (fun x => (bubble x : ℂ)) h r +
        (b : ℂ) * (firstVariation B h r + b * (a₂ + b * (a₃ + b * (a₄ + b * (a₅ + b * a₆))))) := by
  let A : ℂ := radialHartreePotential (fun x => bubble x ^ 4) r
  let E : ℂ := radialHartreePotential (bg2 B) r
  let F : ℂ := radialHartreePotential (bg4 B) r
  let D : ℂ := radialHartreePotential (d0 h) r
  let H : ℂ := radialHartreePotential (d1 B h) r
  let J : ℂ := radialHartreePotential (d2 B h) r
  let K : ℂ := radialHartreePotential (d3 B h) r
  let w := bubble r
  let v := B r
  let u := h r
  let Q (z : ℂ) := q0 w u + z * (q1 w v u + z * q2 v u)
  let C (z : ℂ) := c0 w + z * (c1 w v + z * (c2 w v + z * c3 v))
  have hp (b : ℝ) : actualHartreeComplexLinearization (background B b) h r =
      (A + (b:ℂ)^2 * (E + (b:ℂ)^2 * F)) * Q b +
      (D + b * (H + b * (J + b * K))) * C b := by
    obtain ⟨hA, hD⟩ := polynomial_rows B h hB sB hh sh b r hr
    have hl := local_factors w v b u
    unfold actualHartreeComplexLinearization
    rw [hA, hD, show actualHartreeComplexCubicLinear (background B b r) (h r) = Q b from hl.1,
      show actualHartreeComplexCubic (background B b r) = C b from hl.2]
    push_cast
    rfl
  have hz : background B 0 = fun x => (bubble x : ℂ) := by
    funext x
    apply Complex.ext <;> simp [background]
  have hbase : actualHartreeComplexLinearization (fun x => (bubble x : ℂ)) h r =
      A * q0 w u + D * c0 w := by
    simpa only [hz, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
      add_zero, Q, C] using hp 0
  refine ⟨A * q2 v u + E * q0 w u + D * c2 w v + H * c1 w v + J * c0 w,
    E * q1 w v u + D * c3 v + H * c2 w v + J * c1 w v + K * c0 w,
    E * q2 v u + F * q0 w u + H * c3 v + J * c2 w v + K * c1 w v,
    F * q1 w v u + J * c3 v + K * c2 w v,
    F * q2 v u + K * c3 v, fun b => ?_⟩
  rw [hp, hbase]
  change _ = _ + (b:ℂ) * ((A * q1 w v u + H * c0 w + D * c1 w v) + _)
  dsimp only [C, Q]
  ring

/-- For every positive radius, the full complex Hessian along the cut-off phase
core equals its bubble value, the explicit first-order operator, and b² times
a complex polynomial function of b. This includes observations inside the test support. -/
theorem full_expansion (B : ℝ → ℝ) (h : ℝ → ℂ)
    (hB : Continuous B) (sB : HasCompactSupport B)
    (hh : Continuous h) (sh : HasCompactSupport h) (r : ℝ) (hr : 0 < r) :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ ∀ b : ℝ,
      actualHartreeComplexLinearization (background B b) h r =
        actualHartreeComplexLinearization (fun x => (bubble x : ℂ)) h r +
        (b : ℂ) * firstVariation B h r + (b : ℂ) ^ 2 * R b := by
  obtain ⟨a₂, a₃, a₄, a₅, a₆, hpoly⟩ := degree_six_model B h hB sB hh sh r hr
  let R (z : ℂ) := a₂ + z * (a₃ + z * (a₄ + z * (a₅ + z * a₆)))
  refine ⟨R, by dsimp [R]; fun_prop, fun b => ?_⟩
  rw [hpoly b]
  dsimp only [R]
  ring

/-- Real-parameter derivative in the phase direction for arbitrary complex input. -/
theorem full_derivative (B : ℝ → ℝ) (h : ℝ → ℂ)
    (hB : Continuous B) (sB : HasCompactSupport B)
    (hh : Continuous h) (sh : HasCompactSupport h) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun b => actualHartreeComplexLinearization (background B b) h r)
      (firstVariation B h r) 0 := by
  obtain ⟨R, hR, hpoly⟩ := full_expansion B h hB sB hh sh r hr
  let V := firstVariation B h r
  have hc : Continuous (fun t : ℝ => V + (t:ℂ) * R t) :=
    continuous_const.add (Complex.continuous_ofReal.mul (hR.continuous.comp Complex.continuous_ofReal))
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hl : Tendsto (fun t : ℝ => V + (t:ℂ) * R t) (𝓝 0) (𝓝 V) := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using (hc.continuousAt (x := (0:ℝ))).tendsto
  apply (hl.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv, hpoly t, hpoly 0]
  simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
  dsimp only [V]
  field_simp
  all_goals ring

#print axioms degree_six_model
#print axioms full_expansion
#print axioms full_derivative
end HBL.TypeIIDynamicSelection.FullPhaseHessian
