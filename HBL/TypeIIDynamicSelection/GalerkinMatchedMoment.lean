import HBL.TypeIIDynamicSelection.GalerkinMatchedVelocity
import HBL.TypeIIDynamicSelection.QuadraticGalerkinMatchedOrbit

/-! One fixed retained test detects a strictly decreasing real physical
moment for every sufficiently fine matched terminal orbit. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace HBL.TypeIIDynamicSelection.GalerkinMatchedMoment
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticGalerkinTests
open QuadraticGalerkinDefect QuadraticGalerkinSequence QuadraticGalerkinHierarchy
open QuadraticRadiationCoordinate QuadraticBubbleCoordinate QuadraticMatchedRadiationData
open GalerkinMatchedVelocity QuadraticGalerkinMatchedOrbit

private theorem select_trial {δ M : ℝ} (hδ : 0<δ) (hM : 0≤M) :
    ∃ φ : ℝ → ℝ, Test φ ∧ tsupport φ ⊆ Ioo 0 δ ∧ (∀ r,0≤φ r) ∧
      0<(∫ r, φ r) ∧ ∃ j : ℕ, ∀ q : RayL2, ‖q‖≤M →
        ‖testedRHS φ q-testedRHS (family j) q‖ ≤ (∫ r, φ r)/8 := by
  obtain ⟨φ,hs,hc,hd,hr,hv⟩ := exists_contDiff_tsupport_subset (n:=(⊤:ℕ∞))
    (Ioo_mem_nhds (show (0:ℝ)<δ/2 by linarith) (show δ/2<δ by linarith))
  have ht : Test φ := ⟨hd,hc,fun _ h => (hs h).1⟩
  have hn (r : ℝ) : 0≤φ r := (hr (mem_range_self r)).1
  let I := ∫ r, φ r
  have hp : 0<I := integral_pos_of_integrable_nonneg_nonzero hd.continuous
    (hd.continuous.integrable_of_hasCompactSupport hc) hn (x:=δ/2) (by rw [hv]; norm_num)
  obtain ⟨k,hk,near⟩ := dense_tests ht
  let D := cost k M
  have hD : 0≤D := cost_nonneg k hM
  let ε := I/(8*(D+1))
  have he : 0<ε := by dsimp [ε]; positivity
  obtain ⟨j,hj,approx⟩ := near ε he
  refine ⟨φ,ht,hs,hn,hp,j,?_⟩
  intro q hq
  have hh := (tested_difference hq he.le ht (family_test j) hk hj approx).2
  change _ ≤ I/8
  refine hh.trans ?_
  change D*ε≤I/8
  have eq : ε*(8*(D+1))=I := div_mul_cancel₀ I (by positivity)
  nlinarith only [eq,he.le]

private theorem reference_bound {δ b : ℝ} (hδ : 0<δ) {l : ℝ} (hl : 0<l) :
    ‖ground hl + Complex.I • radiationCoordinate hδ b‖ ≤ Real.sqrt Real.pi+‖radiationCoordinate hδ b‖ := by
  refine (norm_add_le _ _).trans (add_le_add (ground_bound hl) ?_)
  rw [norm_smul,Complex.norm_I,one_mul]

/-- One test index and one strict negative speed work at the terminal
times of all sufficiently fine levels, and on a neighborhood of each
terminal time along its actual projected orbit. -/
theorem retained_moment_falls {d : ℝ → ℝ} {τ : ℕ → ℝ} {hp : ∀ n, 0<d (τ n)}
    {δ b : ℝ} {hδ : 0<δ} (data : Data hδ b) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {z : ∀ n, Fin (count (m n)) → ℂ} (h : matchedBehavior d τ hp hδ b m z) :
    ∃ j : ℕ, ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (τ n),
      HasDerivAt (fun s => (testedField (family j) (orbit (m n) (τ n) (z n) s)).re)
        (testedRHS (family j) (orbit (m n) (τ n) (z n) t)).re t ∧
      (testedRHS (family j) (orbit (m n) (τ n) (z n) t)).re < -c := by
  let M := Real.sqrt Real.pi + ‖radiationCoordinate hδ b‖
  have hM : 0≤M := by dsimp [M];positivity
  let B := fun n => ground (inv_pos.mpr (hp n)) + Complex.I • radiationCoordinate hδ b
  let A := fun n => orbit (m n) (τ n) (z n) (τ n)
  have bd (n : ℕ) : ‖B n‖≤M := reference_bound hδ _
  obtain ⟨φ,ht,hs,hn,hI,j,hj⟩ := select_trial hδ hM
  let I := ∫ r, φ r
  have bs : -(1/8:ℝ)≤b := by
    have q := pow_le_pow_left₀ hδ.le data.delta_le 5
    norm_num at q
    linarith [data.lower]
  have neg (n : ℕ) : (testedRHS (family j) (B n)).re≤ -(3*I/8) := by
    have sm := hj (B n) (bd n)
    rw [norm_sub_rev] at sm
    have lr := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans sm)
    rw [Complex.sub_re] at lr
    have dir := matched_inward_rhs hδ data.delta_le bs (inv_pos.mpr (hp n)) data.taylor ht hs hn
    change (testedRHS φ (B n)).re≤ -(1/2:ℝ)*I at dir
    linarith
  have cv := rhs_difference_vanishes (family_test j) bd (show Tendsto (fun n => ‖A n-B n‖) atTop (𝓝 0) from h.1)
  have e : ∀ᶠ n in atTop, ‖testedRHS (family j) (A n)-testedRHS (family j) (B n)‖<I/8 :=
    cv.norm.eventually (Iio_mem_nhds (by rw [norm_zero]; exact div_pos hI (by norm_num)))
  refine ⟨j,I/8,div_pos hI (by norm_num),?_⟩
  filter_upwards [e,orbit_eventually_retained hm τ z j] with n he hd
  have less : (testedRHS (family j) (A n)).re < -(I/8) := by
    have ze := (le_abs_self _).trans_lt ((Complex.abs_re_le_norm _).trans_lt he)
    rw [Complex.sub_re] at ze
    linarith [neg n]
  have cr : Continuous (fun s => (testedRHS (family j) (orbit (m n) (τ n) (z n) s)).re) :=
    Complex.continuous_re.comp ((rhs_continuous (family_test j)).comp (orbit_continuous _ _ _))
  filter_upwards [cr.continuousAt.eventually (Iio_mem_nhds less)] with t ht'
  exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t),ht'⟩

/-- At prescribed preterminal times there exist true matched orbits with a fixed
retained moment. Its finite difference drops faster than c times the
elapsed time everywhere in an open interval around each late endpoint. -/
theorem quadratic_orbits_with_decreasing_moment {T : ℝ} (τ : ℕ → ℝ)
    (ht : ∀ n, τ n<T) (hτ : Tendsto τ atTop (𝓝 T)) :
    ∃ δ : ℝ, ∃ hδ : 0<δ, ∃ b : ℝ, Data hδ b ∧ ∃ m : ℕ → ℕ, StrictMono m ∧
      ∃ z : ∀ n, Fin (count (m n)) → ℂ,
        matchedBehavior (fun t => (T-t)^2) τ (fun n => pow_pos (sub_pos.mpr (ht n)) 2) hδ b m z ∧
        ∃ j : ℕ, ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, ∃ a v : ℝ, τ n∈Ioo a v ∧
          ∀ x∈Ioo a v, ∀ y∈Ioo a v, x<y →
            (testedField (family j) (orbit (m n) (τ n) (z n) y)).re + c*(y-x) <
              (testedField (family j) (orbit (m n) (τ n) (z n) x)).re := by
  obtain ⟨δ,hδ,b,data,m,hm,z,beh⟩ := quadratic_matched_orbits τ ht hτ
  obtain ⟨j,c,hc,localFall⟩ := retained_moment_falls data hm.tendsto_atTop beh
  refine ⟨δ,hδ,b,data,m,hm,z,beh,j,c,hc,?_⟩
  filter_upwards [localFall] with n hn
  obtain ⟨a,v,hτn,hs⟩ := hn.exists_Ioo_subset
  let f := fun t => (testedField (family j) (orbit (m n) (τ n) (z n) t)).re
  have ct : ContinuousOn f (Ioo a v) := fun u hu => (hs hu).1.continuousAt.continuousWithinAt
  have df : DifferentiableOn ℝ f (interior (Ioo a v)) := fun u hu =>
    (hs (interior_subset hu)).1.differentiableAt.differentiableWithinAt
  have neg (u : ℝ) (hu : u∈interior (Ioo a v)) : deriv f u < -c :=
    (hs (interior_subset hu)).1.deriv.trans_lt (hs (interior_subset hu)).2
  refine ⟨a,v,hτn,?_⟩
  intro x hx y hy hxy
  have dec := (convex_Ioo a v).image_sub_lt_mul_sub_of_deriv_lt ct df neg x hx y hy hxy
  change f y+c*(y-x)<f x
  linarith

#print axioms quadratic_orbits_with_decreasing_moment
#print axioms retained_moment_falls
end HBL.TypeIIDynamicSelection.GalerkinMatchedMoment
