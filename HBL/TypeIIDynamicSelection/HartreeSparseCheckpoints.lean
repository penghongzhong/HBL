import HBL.TypeIIDynamicSelection.ParabolicCheckpointTimes
import HBL.TypeIIDynamicSelection.ParabolicProbePersistence
import HBL.TypeIIDynamicSelection.HartreeMeasuredBlowup
import HBL.TypeIIDynamicSelection.SingleMeshExtraction

/-! Discrete scalar observations on true projected orbits yield two-sided
rates for the continuous Hartree solution between every pair of checkpoints. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.HartreeSparseCheckpoints
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit
open QuadraticGalerkinHierarchy GalerkinDataBlowup GalerkinFluxBlowup GalerkinFluxCriterion
open GalerkinRadialDifferences HartreeMeasuredBlowup ParabolicProbePersistence
open ParabolicCheckpointTimes

def observed (Q : ℝ → RayL2) (T η d : ℝ) (i : ℕ) : Prop :=
  let w := remaining η d (i+1)
  1/2 ≤ probe (energyPrimitive (Q (T-w))) (w^2)

private theorem no_trace {a T : ℝ} {Q : ℝ→RayL2} (ha : a<T)
    (points : ∀ t ∈ Ioo a T, ∃ r ∈ Icc ((1/4)*(T-t)^2) ((T-t)^2),
      (1/4:ℝ)≤probe (energyPrimitive (Q t)) r) :
    ∀ z : RayL2, ¬Tendsto Q (𝓝[<] T) (𝓝 z) := by
  classical
  let R := fun t => if h : t∈Ioo a T then (points t h).choose else 0
  have times : ∀ᶠ t in 𝓝[<] T, t∈Ioo a T := by
    filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha) :
      Ioi a∈𝓝[<] T)] with t h₁ h₂ using ⟨h₂,h₁⟩
  have good := times.mono (fun t ht =>
    (show R t∈Icc ((1/4)*(T-t)^2) ((T-t)^2) ∧ (1/4:ℝ)≤probe (energyPrimitive (Q t)) (R t)
      by simpa only [R,dite_eq_left ht] using (points t ht).choose_spec))
  have hp : ∀ᶠ t in 𝓝[<] T, 0<R t := by
    filter_upwards [times, good] with t ht hg
    exact (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ht.2))).trans_le hg.1.1
  have ct : Continuous (fun t : ℝ => (T-t)^2) := by fun_prop
  have lim : Tendsto (fun t : ℝ => (T-t)^2) (𝓝[<] T) (𝓝 0) := by
    simpa using (ct.tendsto T).mono_left (nhdsWithin_le_nhds (s:=Iio T))
  have hl := squeeze_zero' (hp.mono fun _ h => h.le) (good.mono fun _ h => h.1.2) lim
  intro z hz
  have vanish := shrinking_probe_of_strong_limit hz hl hp
  have impossible : (1/4:ℝ)≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds vanish (good.mono fun _ h => h.2)
  norm_num at impossible

/-- A single grid spacing coefficient works for the entire energy ball.
At stage n a single finite orbit is observed at only the first n+1 times. -/
theorem strong_blowup_of_finite_observations {M : ℝ} (hM : 0≤M) :
    ∃ η : ℝ, 0<η ∧ η≤1/2 ∧ ∀ {d T : ℝ}, 0<d → d≤1 →
      ∀ {m : ℕ→ℕ} {τ : ℕ→ℝ} (z : (n : ℕ) → Fin (count (m n)) → ℂ),
      Tendsto m atTop atTop → Tendsto τ atTop (𝓝 T) →
      (∀ n t, t∈Ioo (T-d) (τ n) → ‖fields m τ z n t‖≤M) →
      SingleMeshExtraction.compactMaster (fields m τ z) (T-d) T →
      (∀ n i : ℕ, i≤n → observed (fields m τ z n) T η d i) →
      measuredBlowupAt (1/4) (T-d) T := by
  obtain ⟨δ,hδ,persist⟩ := parabolic_persistence M (1/4) (by norm_num)
  let η := min (1/2:ℝ) (δ/32)
  have he : 0<η := lt_min (by norm_num) (by positivity)
  have he' : η≤1/2 := min_le_left _ _
  have hs : 16*η<δ := by linarith only [min_le_right (1/2:ℝ) (δ/32),hδ]
  refine ⟨η,he,he',?_⟩
  intro d T hd hd' m τ z hm hτ ball mesh observations
  obtain ⟨k,hk,Q,hQ,cont,law,space,weak⟩ := strong_limit_of_sampled_orbits z hm hτ hM ball
    (SingleMeshExtraction.sampledBound_of_compact_master mesh)
  have energy : ∀ t∈Ioo (T-d) T, ‖Q t‖≤M := fun t _ => (hQ t).1
  have pt (t : ℝ) (ht : t∈Ioo (T-d) T) :
      ∃ r ∈ Icc ((1/4)*(T-t)^2) ((T-t)^2),
        (1/4:ℝ)≤probe (energyPrimitive (Q t)) r ∧
        (1/4:ℝ)≤(T-t)*‖rayField (Q t) r‖ ∧ (T-t)*‖rayField (Q t) r‖≤2*M := by
    obtain ⟨i,inter,p,lo,hi,gap⟩ := checkpoint_cover he he' hs hd hd' ht
    let w := remaining η d (i+1)
    have pos : 0<w := p
    have hq := primitive_at_of_weak (weak (T-w) inter) (w^2)
    have tick : (1/2:ℝ)≤probe (energyPrimitive (Q (T-w))) (w^2) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (hq.norm.div_const _)
      filter_upwards [hk.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
      exact observations (k n) i hn
    have hR := sq_pos_of_pos pos
    have move := persist Q (T-d) T law energy (w^2) hR (T-w) inter t ht gap
    have lower : (1/4:ℝ)≤probe (energyPrimitive (Q t)) (w^2) := by linarith only [tick,(abs_lt.mp move).1]
    have upper : probe (energyPrimitive (Q t)) (w^2) ≤ M := by
      apply (div_le_iff₀ (Real.sqrt_pos.mpr hR)).2
      rw [mul_comm M]
      exact (primitive_estimate _ _).trans (mul_le_mul_of_nonneg_left (energy t ht) (Real.sqrt_nonneg _))
    have ident := amplitude_probe_identity (Q t) hR
    rw [Real.sqrt_sq pos.le] at ident
    have timePos := sub_pos.mpr ht.2
    have hrlo : (1/4)*(T-t)^2≤w^2 := by
      nlinarith only [(sq_le_sq₀ timePos.le (by positivity : 0≤2*w)).2 hi]
    refine ⟨w^2,⟨hrlo,(sq_le_sq₀ pos.le timePos.le).2 lo⟩,lower,?_,?_⟩
    · nlinarith only [lower,ident,mul_le_mul_of_nonneg_left lo (norm_nonneg (rayField (Q t) (w^2)))]
    · nlinarith only [upper,ident,mul_le_mul_of_nonneg_left hi (norm_nonneg (rayField (Q t) (w^2)))]
  have sing := no_trace (Q:=Q) (sub_lt_self T hd) (fun t ht => by
    obtain ⟨r,hr,h,_⟩ := pt t ht
    exact ⟨r,hr,h⟩)
  refine ⟨Q,fun t _ => (hQ t).2,cont,law,space,⟨M,energy⟩,sing,1/4,1,1/4,2*M,
    by norm_num,by norm_num,by norm_num,?_⟩
  simpa only [one_mul] using pt

#print axioms strong_blowup_of_finite_observations
end HBL.TypeIIDynamicSelection.HartreeSparseCheckpoints
