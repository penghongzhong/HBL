import HBL.TypeIIDynamicSelection.StationaryGalerkinSlab
import Mathlib.Analysis.ODE.ExistUnique

/-! Restarting the exact finite flow iterates the rank-uniform stationary estimate
to every prescribed bounded physical time interval. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace HBL.TypeIIDynamicSelection.StationaryGalerkinHorizons
open TerminalMassRigidity QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open QuadraticGalerkinFlow QuadraticGalerkinHartree QuadraticGalerkinODE QuadraticGalerkinGroundCutoff
open GroundRelativeEnergy StationaryGalerkinSlab

theorem restart (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ) (s : ℝ) :
    orbit k s (coordinate k T z s)=orbit k T z := by
  let X := coordinate k T z
  let Y := coordinate k s (X s)
  let M := mass z
  have pos : 0≤M := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let B := closedBall (0:Fin (count k)→ℂ) (M+2)
  have smooth : ContDiff ℝ 1 (rhs (frame k)) := (smooth_rhs _).of_le (by simp)
  obtain ⟨K,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:Fin (count k)→ℂ) (M+2)) smooth.locallyLipschitz.locallyLipschitzOn
  have xin (r : ℝ) : X r∈B := norm_of_mass pos (by
    change mass (coordinate k T z r)≤mass z+1
    rw [coordinate_mass]
    linarith)
  have yin (r : ℝ) : Y r∈B := norm_of_mass pos (by
    change mass (coordinate k s (coordinate k T z s) r)≤mass z+1
    rw [coordinate_mass,coordinate_mass]
    linarith)
  have eq : Y=X := ODE_solution_unique_univ (v:=fun _ => rhs (frame k)) (s:=fun _ => B)
    (fun _ => lip) (fun r => ⟨coordinate_equation k s (X s) r,yin r⟩)
    (fun r => ⟨coordinate_equation k T z r,xin r⟩) (coordinate_start k s (X s))
  exact congrArg (fun u : ℝ→Fin (count k)→ℂ => fun t => model (frame k) (u t)) eq

theorem on_compact_of_slab (w : RayL2)
    (slab : ∃ H : ℝ, 0<H ∧ ∀ δ : ℝ, 0<δ → ∃ ξ : ℝ, 0<ξ ∧
      ∀ (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ), ‖model (frame k) z-w‖<ξ →
        ∀ t∈Icc (T-H) T, ‖orbit k T z t-w‖<δ) (L δ : ℝ) (hδ : 0<δ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ), ‖model (frame k) z-w‖<ξ →
      ∀ t∈Icc (T-L) T, ‖orbit k T z t-w‖<δ := by
  obtain ⟨H,hH,B⟩ := slab
  have iter (n : ℕ) : ∀ d : ℝ, 0<d → ∃ ξ : ℝ, 0<ξ ∧
      ∀ (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ), ‖model (frame k) z-w‖<ξ →
        ∀ t∈Icc (T-(n:ℝ)*H) T, ‖orbit k T z t-w‖<d := by
    induction n with
    | zero =>
      intro d hd
      refine ⟨d,hd,fun k T z hz t ht => ?_⟩
      have eq : t=T := le_antisymm ht.2 (by simpa using ht.1)
      simpa only [eq,orbit_start] using hz
    | succ n ih =>
      intro d hd
      obtain ⟨ξ,hξ,step⟩ := B d hd
      obtain ⟨ω,hω,first⟩ := ih (min d ξ) (lt_min hd hξ)
      refine ⟨ω,hω,fun k T z hz t ht => ?_⟩
      let s := T-(n:ℝ)*H
      have hst : s≤T := sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) hH.le)
      by_cases h : s≤t
      · exact (first k T z hz t ⟨h,ht.2⟩).trans_le (min_le_left ..)
      · have v := (first k T z hz s ⟨le_rfl,hst⟩).trans_le (min_le_right ..)
        have i : t∈Icc (s-H) s := by
          refine ⟨?_,le_of_not_ge h⟩
          dsimp [s]
          have low := ht.1
          rw [Nat.cast_succ,add_mul,one_mul] at low
          linarith
        have b := step k s (coordinate k T z s) v t i
        rwa [restart] at b
  obtain ⟨n,hn⟩ := exists_nat_ge (L/H)
  have big := (div_le_iff₀ hH).mp hn
  obtain ⟨ξ,hξ,ok⟩ := iter n δ hδ
  exact ⟨ξ,hξ,fun k T z hz t ht => ok k T z hz t ⟨by linarith only [big,ht.1],ht.2⟩⟩

theorem stable_on_compact_time (L δ : ℝ) (hδ : 0<δ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ), ‖model (frame k) z-W‖<ξ →
      ∀ t∈Icc (T-L) T, ‖orbit k T z t-W‖<δ := by
  exact on_compact_of_slab W uniform_stationary_slab L δ hδ

/-- Lengths and target errors may vary independently. A single actual
orbit at each stage shadows the stationary continuum bubble over that whole length. -/
theorem exists_growing_horizons (L ε T : ℕ→ℝ) (he : ∀ n, 0<ε n) :
    ∃ (N : ℕ→ℕ) (z : ∀ n, Fin (count (N n))→ℂ), (∀ n, n≤N n) ∧
      ∀ n, ∀ t∈Icc (T n-L n) (T n), ‖orbit (N n) (T n) (z n) t-W‖<ε n := by
  have row (n : ℕ) : ∃ (k : ℕ) (z : Fin (count k)→ℂ), n≤k ∧
      ∀ t∈Icc (T n-L n) (T n), ‖orbit k (T n) z t-W‖<ε n := by
    obtain ⟨ξ,hξ,st⟩ := stable_on_compact_time (L n) (ε n) (he n)
    obtain ⟨k,hk,z,hz⟩ := ((eventually_ge_atTop n).and
      (eventually_approximate_ground (l:=1) zero_lt_one hξ)).exists
    exact ⟨k,z,hk,st k (T n) z hz⟩
  choose N z hN hz using row
  exact ⟨N,z,hN,hz⟩

#print axioms restart
#print axioms on_compact_of_slab
#print axioms stable_on_compact_time
#print axioms exists_growing_horizons
end HBL.TypeIIDynamicSelection.StationaryGalerkinHorizons
