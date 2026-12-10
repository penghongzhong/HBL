module
public import HBL.V7.Original46Operator

/-! The borderline term q/s cannot be absorbed by increasing the initial
time. All other terms have a common late threshold independent of the
path space at which the inverse is realized. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item46
open Original38

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]
  {D ν κ θ M H p s : ℝ} {z : Radiation} {V : Op E} {K W : ℝ → Op E}

theorem Exterior.late (F : Exterior z ν θ M H)
    (hν : 1 < ν) (hk : 0 ≤ κ) (hH : 0 ≤ H) :
    Tendsto (fun s => s*((d ν κ z s)^2 + |deriv (d ν κ z) s|)) atTop (𝓝 0) := by
  let L := (2*ν)^(-exponent ν) * (κ*M)
  have hb := (exponent_range hν).2.1
  have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2*exponent ν - 1)).const_mul (L^2)).add
    ((tendsto_rpow_neg_atTop (by linarith : 0 < exponent ν)).const_mul ((H+exponent ν)*L))
  simp only [mul_zero,add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht' using by positivity
  filter_upwards [eventually_ge_atTop (256:ℝ)] with t ht'
  have hp : 0 < t := by linarith
  obtain ⟨_,_,hn,hu,hd⟩ := F.slow hν hk ht'
  change t * (_ + _) ≤ _ + _
  rw [mul_add]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu 2) hp.le).trans_eq
    change t*(L*t^(-exponent ν))^2 = _
    rw [mul_pow,mul_left_comm,← Real.rpow_mul_natCast hp.le,mul_comm t, ← Real.rpow_add_one hp.ne']
    congr 2
    push_cast
    ring
  · rw [abs_mul,abs_of_pos hp] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ H+exponent ν)).trans_eq
      (by unfold L; ring))

theorem Hessian.late (G : Hessian E Ω D ν κ p z V K W) (F : Exterior z ν θ M H)
    (hν : 1 < ν) (hk : 0 ≤ κ) :
    Tendsto (fun s => s*size (moving ν κ z V K W) W s) atTop (𝓝 0) := by
  obtain ⟨C,_,_,hh⟩ := G.decay F hν hk
  have ht := (tendsto_rpow_neg_atTop G.gain).const_mul C
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht' using by unfold size; positivity
  filter_upwards [eventually_ge_atTop (256:ℝ)] with t ht'
  have hp : 0 < t := by linarith
  apply (mul_le_mul_of_nonneg_left (hh t ht').2.2 hp.le).trans_eq
  rw [mul_left_comm,mul_comm t,← Real.rpow_add_one hp.ne']
  rw [show -1-p+1 = -p by ring]

def shortSize (ν κ : ℝ) (z : Radiation) (V : Op E) (K W : ℝ → Op E) (s : ℝ) :=
  (d ν κ z s)^2 + |deriv (d ν κ z) s| + size (moving ν κ z V K W) W s

theorem coupling (G : Hessian E Ω D ν κ p z V K W) (F : Exterior z ν θ M H)
    (hν : 1 < ν) (hk : 0 ≤ κ) (hH : 0 ≤ H) {b q J : ℝ} (hb : q < b)
    (P : ℝ → Op E)
    (hP : ∀ᶠ s in atTop, ‖P s‖ ≤ q/s + J*shortSize ν κ z V K W s) :
    ∀ᶠ S : ℝ in atTop, ∀ s ≥ S, ∀ x : E, s * ‖P s x‖ ≤ b * ‖x‖ := by
  have ht := (((F.late hν hk hH).add (G.late F hν hk)).const_mul J).const_add q
  simp only [add_zero,mul_zero] at ht
  have h : ∀ᶠ s : ℝ in atTop, s*‖P s‖ ≤ b := by
    filter_upwards [ht.eventually (gt_mem_nhds hb),hP,eventually_gt_atTop (0:ℝ)] with t hh hp ht'
    apply (mul_le_mul_of_nonneg_left hp ht'.le).trans
    rw [mul_add,mul_div_cancel₀ _ ht'.ne',mul_left_comm t J,shortSize,mul_add t]
    exact hh.le
  obtain ⟨S,hS⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop S,eventually_ge_atTop (0:ℝ)] with R hR hR'
  intro s hs x
  apply (mul_le_mul_of_nonneg_left ((P s).le_opNorm x) (hR'.trans hs)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hS s (hR.trans hs)) (norm_nonneg _)

#print axioms Exterior.late
#print axioms Hessian.late
#print axioms coupling
end HBL.V7.Item46
