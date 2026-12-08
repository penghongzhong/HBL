import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Finite physical-time rigidity of squared-cutoff radial mass. The weak
local flux identity is exposed as an analytic input for the energy class.
The complex Hilbert current is the pairing of the cut-off field and the
cutoff-derivative-weighted radial gradient. There is no global mass
conservation hypothesis or finite total initial mass hypothesis. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.TerminalMassRigidity

private theorem amplitude_segment {m w : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (hm : ∀ z ∈ Icc u v, 0 ≤ m z)
    (hd : ∀ z ∈ Icc u v, HasDerivAt m (w z) z)
    (hc : 0 ≤ c) (hb : ∀ z ∈ Icc u v, |w z| ≤ 2*c*Real.sqrt (m z)) :
    |Real.sqrt (m v) - Real.sqrt (m u)| ≤ c*(v-u) := by
  have he (e : ℝ) (he : 0 < e) :
      |Real.sqrt (m v + e) - Real.sqrt (m u + e)| ≤ c*(v-u) := by
    let d := fun z => w z / (2*Real.sqrt (m z+e))
    have hd' (z : ℝ) (hz : z ∈ Icc u v) :
        HasDerivAt (fun x => Real.sqrt (m x + e)) (d z) z := by
      exact ((hd z hz).add_const e).sqrt (ne_of_gt (add_pos_of_nonneg_of_pos (hm z hz) he))
    have hbound (z : ℝ) (hz : z ∈ Ico u v) : ‖d z‖ ≤ c := by
      have hz' : z ∈ Icc u v := Ico_subset_Icc_self hz
      have hp := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hm z hz') he)
      have hmono : Real.sqrt (m z) ≤ Real.sqrt (m z+e) := Real.sqrt_le_sqrt (by linarith)
      dsimp [d]
      rw [abs_div, abs_of_pos (by positivity : 0 < 2*Real.sqrt (m z+e))]
      apply (div_le_iff₀ (by positivity)).2
      exact ((hb z hz').trans (mul_le_mul_of_nonneg_left hmono (by positivity))).trans_eq (by ring)
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z hz => (hd' z hz).hasDerivWithinAt) hbound v (right_mem_Icc.mpr huv)
  have hlim (a : ℝ) : Tendsto (fun e : ℝ => Real.sqrt (a+e)) (𝓝[>] 0) (𝓝 (Real.sqrt a)) := by
    have hcont : Continuous (fun e : ℝ => Real.sqrt (a+e)) := by fun_prop
    simpa only [add_zero] using (hcont.continuousAt.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  apply le_of_tendsto ((hlim (m v)).sub (hlim (m u))).abs
  filter_upwards [self_mem_nhdsWithin] with e he' using he e he'

/-- The sharp one-cutoff bound at the actual finite physical time endpoint.
The two arguments of the current may be any complex Hilbert realization
of the squared-cutoff mass balance. -/
theorem endpoint_cutoff_flux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Y G : ℝ → E) (t₀ T R K L : ℝ) (hR : 0 < R) (hK : 0 ≤ K)
    (hflux : ∀ t ∈ Ico t₀ T, HasDerivAt (fun v => ‖Y v‖^2)
      ((4/R) * (⟪Y t, G t⟫_ℂ).im) t)
    (hen : ∀ t ∈ Ico t₀ T, ‖G t‖ ≤ K)
    (hterm : Tendsto (fun t => ‖Y t‖) (𝓝[<] T) (𝓝 L)) :
    ∀ t ∈ Ico t₀ T, |‖Y t‖ - L| ≤ (2*K/R) * (T-t) := by
  intro t ht
  have hstep (v : ℝ) (h1 : t ≤ v) (h2 : v < T) :
      |‖Y t‖ - ‖Y v‖| ≤ (2*K/R) * (v-t) := by
    have incl (z : ℝ) (hz : z ∈ Icc t v) : z ∈ Ico t₀ T := ⟨ht.1.trans hz.1, hz.2.trans_lt h2⟩
    have h := amplitude_segment (m := fun z => ‖Y z‖^2)
      (w := fun z => (4/R) * (⟪Y z, G z⟫_ℂ).im) h1 (fun _ _ => sq_nonneg _)
      (fun z hz => hflux z (incl z hz)) (show 0 ≤ 2*K/R by positivity) (by
        intro z hz
        rw [abs_mul, abs_of_pos (by positivity : 0 < 4/R), Real.sqrt_sq (norm_nonneg _)]
        have hinner := (Complex.abs_im_le_norm ⟪Y z, G z⟫_ℂ).trans (norm_inner_le_norm _ _)
        have he := mul_le_mul_of_nonneg_left (hen z (incl z hz)) (norm_nonneg (Y z))
        exact (mul_le_mul_of_nonneg_left (hinner.trans he) (by positivity : 0 ≤ 4/R)).trans_eq (by ring))
    simpa only [Real.sqrt_sq (norm_nonneg _), abs_sub_comm ‖Y v‖ ‖Y t‖] using h
  have hconst : Tendsto (fun _ : ℝ => ‖Y t‖) (𝓝[<] T) (𝓝 ‖Y t‖) := tendsto_const_nhds
  have hright : Tendsto (fun v : ℝ => (2*K/R) * (v-t)) (𝓝[<] T) (𝓝 ((2*K/R)*(T-t))) :=
    tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.sub tendsto_const_nhds)
  apply le_of_tendsto_of_tendsto ((hconst.sub hterm).abs) hright
  filter_upwards [Ioo_mem_nhdsLT ht.2] with v hv using hstep v hv.1.le hv.2

/-- A family of genuine localized weak currents preserves the terminal
mass in the limit of increasing radii. For zero terminal mass the
quantitative estimate bounds every finite cutoff by O(1/R).
No norm or space for a global-in-radius state is assumed in this argument. -/
theorem terminal_mass_rigidity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Y G : ℝ → ℝ → E) (Z : ℝ → ℝ) (t₀ T K L : ℝ) (hK : 0 ≤ K)
    (hflux : ∀ R, 0 < R → ∀ t ∈ Ico t₀ T, HasDerivAt (fun v => ‖Y R v‖^2)
      ((4/R) * (⟪Y R t, G R t⟫_ℂ).im) t)
    (hen : ∀ R, 0 < R → ∀ t ∈ Ico t₀ T, ‖G R t‖ ≤ K)
    (hterm : ∀ R, 0 < R → Tendsto (fun t => ‖Y R t‖) (𝓝[<] T) (𝓝 (Z R)))
    (hZ : Tendsto Z atTop (𝓝 L)) :
    ∀ t ∈ Ico t₀ T,
      (∀ R, 0 < R → |‖Y R t‖ - Z R| ≤ (2*K/R)*(T-t)) ∧
      Tendsto (fun R => ‖Y R t‖) atTop (𝓝 L) := by
  intro t ht
  have he (R : ℝ) (hR : 0 < R) := endpoint_cutoff_flux (Y R) (G R) t₀ T R K (Z R)
    hR hK (hflux R hR) (hen R hR) (hterm R hR) t ht
  refine ⟨he, ?_⟩
  have h0 : Tendsto (fun R : ℝ => (2*K/R)*(T-t)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := 2*K)).mul tendsto_inv_atTop_zero).mul (tendsto_const_nhds (x := T-t))
  have hdiff : Tendsto (fun R => ‖Y R t‖ - Z R) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ h0
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR using he R hR
  simpa using hdiff.add hZ

#print axioms terminal_mass_rigidity
end HBL.TypeIIDynamicSelection.TerminalMassRigidity
