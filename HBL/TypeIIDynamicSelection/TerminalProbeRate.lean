import HBL.TypeIIDynamicSelection.QuadraticWeakCompactness

/-! Persistence of a normalized primitive measurement over a parabolic
time window bounds every sufficiently small detected radius. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.TerminalProbeRate
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticWeakCompactness

/-- The small-radius threshold is uniform in the radius once the limiting
energy snapshot is fixed. -/
theorem fixed_snapshot_small (z : RayL2) :
    ∃ r₀ : ℝ, 0<r₀ ∧ ∀ r : ℝ, 0<r → r<r₀ → probe (energyPrimitive z) r<1/4 := by
  have flip : Tendsto (fun t : ℝ => -t) (𝓝[<] (0:ℝ)) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))
  have pos : ∀ᶠ t in 𝓝[<] (0:ℝ), 0 < -t := by
    filter_upwards [self_mem_nhdsWithin] with t ht using neg_pos.mpr ht
  have zero := shrinking_probe_of_strong_limit (Q:=fun _ => z) tendsto_const_nhds flip pos
  have small := zero.eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  obtain ⟨r₀,hr₀,win⟩ := Metric.mem_nhdsWithin_iff.mp small
  refine ⟨r₀,hr₀,fun r hr h => ?_⟩
  have hd : -r ∈ Metric.ball (0:ℝ) r₀ := by simpa [Real.dist_eq,abs_of_pos hr] using h
  simpa using win (show -r ∈ Metric.ball (0:ℝ) r₀ ∩ Iio 0 from ⟨hd,neg_lt_zero.mpr hr⟩)

/-- For all sufficiently small threshold radii the entire persistence
window must fit before the terminal time. Only the energy bound and
persistence of the directly measured observable enter this argument. -/
theorem detected_radius_time_bound {Q : ℝ → RayL2} {a T M δ : ℝ} (ha : a<T)
    (energy : ∀ t ∈ Ioo a T, ‖Q t‖≤M)
    (persist : ∀ r : ℝ, 0<r → ∀ x ∈ Ioo a T, ∀ y ∈ Ioo a T, ‖y-x‖<δ*r^2 →
      |probe (energyPrimitive (Q y)) r - probe (energyPrimitive (Q x)) r| < 1/8) :
    ∃ r₀ : ℝ, 0<r₀ ∧ ∀ r : ℝ, 0<r → r<r₀ → ∀ t ∈ Ioo a T,
      1/2≤probe (energyPrimitive (Q t)) r → δ*r^2≤T-t := by
  obtain ⟨s,_,sin,send⟩ := exists_seq_strictMono_tendsto' ha
  obtain ⟨k,hk,z,hz⟩ := countable_energy_subsequence (q:=fun n _ => Q (s n))
    (M:=fun _ => M) (fun n _ => energy _ (sin n))
  obtain ⟨r₀,hr₀,small⟩ := fixed_snapshot_small (z 0)
  refine ⟨r₀,hr₀,?_⟩
  intro r hr hsmall t ht hdet
  by_contra! short
  have tend : Tendsto (fun n => s (k n)) atTop (𝓝 T) := send.comp hk.tendsto_atTop
  have after := tend.eventually (Ioi_mem_nhds ht.2)
  have signal : ∀ᶠ n in atTop, 3/8≤probe (energyPrimitive (Q (s (k n)))) r := by
    filter_upwards [after] with n htime
    have close : ‖s (k n)-t‖<δ*r^2 := by
      rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (show t<s (k n) from htime))]
      linarith [(sin (k n)).2]
    have h := (abs_lt.mp (persist r hr t ht _ (sin (k n)) close)).1
    linarith
  have conv := ((primitive_at_of_weak (hz 0).2 r).norm.div_const (Real.sqrt r))
  have impossible : 3/8 ≤ probe (energyPrimitive (z 0)) r :=
    le_of_tendsto_of_tendsto tendsto_const_nhds conv signal
  linarith [small r hr hsmall]

#print axioms detected_radius_time_bound
end HBL.TypeIIDynamicSelection.TerminalProbeRate
