import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneConvergence

/-! Discrete observation times adapted to the parabolic lifetime of a
radius equal to the square of the time to concentration. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.ParabolicCheckpointTimes

def remaining (η d : ℝ) : ℕ → ℝ
  | 0 => d
  | n+1 => remaining η d n - η*(remaining η d n)^4

theorem remaining_bounds {η d : ℝ} (he : 0<η) (he' : η≤1/2) (hd : 0<d) (hd' : d≤1) :
    ∀ n, 0<remaining η d n ∧ remaining η d n≤d ∧
      remaining η d n/2≤remaining η d (n+1) ∧ remaining η d (n+1)<remaining η d n := by
  have step {x : ℝ} (hx : 0<x) (hx' : x≤1) :
      x/2≤x-η*x^4 ∧ x-η*x^4<x := by
    have hc : x^4≤x := by
      calc
        x^4 = x^3*x := by ring
        _ ≤ 1*x := mul_le_mul_of_nonneg_right (pow_le_one₀ hx.le hx' (n:=3)) hx.le
        _ = x := one_mul _
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hc he.le,
      mul_le_mul_of_nonneg_right he' hx.le],sub_lt_self _ (mul_pos he (pow_pos hx 4))⟩
  intro n
  induction n with
  | zero => exact ⟨hd,le_rfl,step hd hd'⟩
  | succ n ih =>
    have hp := (half_pos ih.1).trans_le ih.2.2.1
    have upper := ih.2.2.2.le.trans ih.2.1
    exact ⟨hp,upper,step hp (upper.trans hd')⟩

theorem remaining_tendsto {η d : ℝ} (he : 0<η) (he' : η≤1/2) (hd : 0<d) (hd' : d≤1) :
    Tendsto (remaining η d) atTop (𝓝 0) := by
  let w := remaining η d
  have bounds := remaining_bounds he he' hd hd'
  have anti : Antitone w := antitone_nat_of_succ_le (fun n => (bounds n).2.2.2.le)
  have below : BddBelow (range w) := ⟨0,fun _ ⟨n,hn⟩ => hn ▸ (bounds n).1.le⟩
  let L := ⨅ n, w n
  have lim : Tendsto w atTop (𝓝 L) := tendsto_atTop_ciInf anti below
  have next : Tendsto (fun n => w (n+1)) atTop (𝓝 L) := lim.comp (tendsto_add_atTop_nat 1)
  have diff : Tendsto (fun n => w (n+1)) atTop (𝓝 (L-η*L^4)) := lim.sub ((lim.pow 4).const_mul η)
  have eq := tendsto_nhds_unique next diff
  have eq' : η*L^4=0 := by linarith only [eq]
  have hz : L=0 := pow_eq_zero_iff (by norm_num : 4≠0) |>.mp ((mul_eq_zero.mp eq').resolve_left he.ne')
  rwa [hz] at lim

/-- The later endpoint of each cell is an interior time and a single
parabolic persistence estimate covers the entire preceding cell. -/
theorem checkpoint_cover {η d δ T : ℝ} (he : 0<η) (he' : η≤1/2) (hs : 16*η<δ)
    (hd : 0<d) (hd' : d≤1) {t : ℝ} (ht : t∈Ioo (T-d) T) :
    ∃ n : ℕ, let w := remaining η d (n+1)
      T-w∈Ioo (T-d) T ∧ 0<w ∧ w≤T-t ∧ T-t≤2*w ∧ ‖t-(T-w)‖<δ*(w^2)^2 := by
  classical
  let w := remaining η d
  have b := remaining_bounds he he' hd hd'
  have xx : 0<T-t := sub_pos.mpr ht.2
  obtain ⟨i,hi⟩ := ((remaining_tendsto he he' hd hd').eventually_lt_const xx).exists
  have someBelow : ∃ i, w i<T-t := ⟨i,hi⟩
  obtain ⟨n,hn⟩ : ∃ n, Nat.find someBelow=n+1 := by
    cases hh : Nat.find someBelow with
    | zero =>
      have h := Nat.find_spec someBelow
      rw [hh] at h
      change d < T-t at h
      exact False.elim (by linarith [ht.1])
    | succ n => exact ⟨n,rfl⟩
  have small := Nat.find_spec someBelow
  rw [hn] at small
  have big : T-t≤w n := le_of_not_gt (Nat.find_min someBelow (by omega : n<Nat.find someBelow))
  have lower : w n≤2*w (n+1) := by linarith only [(b n).2.2.1]
  have p : 0<w (n+1) := (b (n+1)).1
  have less : w (n+1)<d := (b n).2.2.2.trans_le (b n).2.1
  refine ⟨n,⟨by linarith,by linarith⟩,p,small.le,big.trans lower,?_⟩
  change ‖t-(T-w (n+1))‖<δ*((w (n+1))^2)^2
  rw [Real.norm_eq_abs,abs_of_nonpos (by linarith)]
  have gap : w (n+1)=w n-η*(w n)^4 := rfl
  have powBd := pow_le_pow_left₀ (b n).1.le lower 4
  calc
    -(t-(T-w (n+1))) ≤ η*(w n)^4 := by linarith only [big,gap]
    _ ≤ η*(2*w (n+1))^4 := mul_le_mul_of_nonneg_left powBd he.le
    _ = (16*η)*((w (n+1))^2)^2 := by ring
    _ < _ := mul_lt_mul_of_pos_right hs (by positivity)

#print axioms remaining_bounds
#print axioms remaining_tendsto
#print axioms checkpoint_cover
end HBL.TypeIIDynamicSelection.ParabolicCheckpointTimes
