import HBL.V7.MultipoleAngularEndpoint
import HBL.V7.MultipoleZeroRatio
import Mathlib.Tactic

/-!
Verify the two-sided regularity of the actual spherical integral at the
zero radius, not just the value of a totalized derivative there.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace HBL.V7.TwoRadius
open HBL.V7.Multipole HBL.V7.EulerTail HBL.V7.Spherical HBL.V7.Angular

theorem coordMeasure_neg_map :
    coordMeasure.map (fun x : ℝ => -x) = coordMeasure := by
  apply Measure.ext
  intro A hA
  have hn : Measurable (fun x : ℝ => -x) := measurable_id.neg
  rw [Measure.map_apply hn hA,coordMeasure_reflection A hA]

theorem angular_even (M m : ℝ) :
    angularIntegral axis M (-m) = angularIntegral axis M m := by
  let F : ℝ → ℝ := fun u => (denominator M m u)⁻¹
  have hm : Measurable F := by unfold F denominator; fun_prop
  have he (ω : S2) :
      pointKernel axis M (-m) ω = F (-coord ω) := by
    rw [pointKernel_axis]
    unfold F denominator
    congr 1
    ring
  have he' (ω : S2) :
      pointKernel axis M m ω = F (coord ω) := pointKernel_axis M m ω
  unfold angularIntegral
  simp_rw [he,he']
  have hn : Measurable (fun x : ℝ => -x) := measurable_id.neg
  have h1 := integral_map_of_stronglyMeasurable (μ := surface)
    coord_measurable (hm.comp hn).stronglyMeasurable
  have h2 := integral_map_of_stronglyMeasurable (μ := surface)
    coord_measurable hm.stronglyMeasurable
  have h3 := integral_map_of_stronglyMeasurable (μ := coordMeasure)
    hn hm.stronglyMeasurable
  change (∫ u, F (-u) ∂coordMeasure) = _ at h1
  change (∫ u, F u ∂coordMeasure) = _ at h2
  rw [coordMeasure_neg_map] at h3
  exact h1.symm.trans (h3.symm.trans h2)

theorem partialSum_even (N : ℕ) (z : ℝ) :
    partialSum N (-z) = partialSum N z := by
  unfold partialSum
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  rw [pow_mul,neg_sq,pow_mul]

theorem tailSeries_even (N j l : ℕ) (z : ℝ) :
    tailSeries N j l (-z) = tailSeries N j l z := by
  unfold tailSeries
  apply tsum_congr
  intro k
  dsimp only [term]
  rw [pow_mul,neg_sq,pow_mul]

theorem angularRemainder_signed (N : ℕ) (M m : ℝ)
    (_hM : 0 < M) (hm : |m| < M) :
    angularRemainder N M m = lift (tailSeries N 0 0) M m := by
  rcases lt_trichotomy m 0 with hn | hz | hp
  · have hpos : 0 < -m := neg_pos.mpr hn
    have hlt : -m < M := by rwa [abs_of_neg hn] at hm
    have h := angularRemainder_eq_lift N M (-m) hpos hlt
    unfold angularRemainder lift at h ⊢
    rw [angular_even,neg_div,partialSum_even,tailSeries_even] at h
    exact h
  · subst m
    rw [angularRemainder_zero,lift,zero_div,tailSeries_zero,mul_zero]
  · exact angularRemainder_eq_lift N M m hp (by rwa [abs_of_pos hp] at hm)

theorem angularRemainder_hasDerivAt_zero (N : ℕ) (M : ℝ) (hM : 0 < M) :
    HasDerivAt (fun m => angularRemainder N M m) 0 0 := by
  have ht := tailSeries_hasDerivAt_abs N 0 0 0 (by norm_num)
  simp_rw [derivativeTerm_zero,tsum_zero] at ht
  have harg : HasDerivAt (fun x : ℝ => x/M) (1/M) 0 :=
    (hasDerivAt_id 0).div_const M
  have ht' : HasDerivAt (tailSeries N 0 0) 0 ((0:ℝ)/M) := by
    rw [zero_div]
    exact ht
  have hh := (ht'.comp 0 harg).const_mul ((4*Real.pi)*(M⁻¹)^2)
  have h : HasDerivAt (fun m => lift (tailSeries N 0 0) M m) 0 0 := by
    change HasDerivAt (fun m => lift (tailSeries N 0 0) M m)
      ((4*Real.pi)*(M⁻¹)^2*(0*(1/M))) 0 at hh
    simpa only [mul_zero,zero_mul] using hh
  apply h.congr_of_eventuallyEq
  have hn : Ioo (-M) M ∈ nhds (0:ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith,hM⟩
  filter_upwards [hn] with m hm
  exact angularRemainder_signed N M m hM (abs_lt.mpr hm)

#print axioms coordMeasure_neg_map
#print axioms angular_even
#print axioms angularRemainder_signed
#print axioms angularRemainder_hasDerivAt_zero
end HBL.V7.TwoRadius
