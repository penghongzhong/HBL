module
public import HBL.V7.Original42Osc
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Frequency differentiation and finite-interval integration by parts across the logarithmic pole. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Complex Filter Topology
namespace HBL.V7.Item42
variable (d : Direction) {H x : ℝ}
def V (x : ℝ) (f : Row) : Row := fun u => ((u:ℂ)-x)*f u
def logRow (x : ℝ) (f : Row) : Row := fun u => -(Real.log (u-x) : ℂ)*f u

theorem wInt {f : Row} (h : IntervalIntegrable f volume 0 H) (x t : ℝ) :
    IntervalIntegrable (fun u => wave d x t u * f u) volume 0 H :=
  h.continuousOn_mul (wave_cont d x t).continuousOn

theorem vInt {f : Row} (h : IntervalIntegrable f volume 0 H) (x : ℝ) :
    IntervalIntegrable (V x f) volume 0 H :=
  h.continuousOn_mul (by fun_prop)

theorem freq {f : Row} (hh : 0 ≤ H) (h : IntervalIntegrable f volume 0 H)
    (x t : ℝ) : HasDerivAt (coef d H x f) (d.p * coef d H x (V x f) t) t := by
  let F := fun t u => wave d x t u * f u
  let G := fun t u => d.p * (wave d x t u * V x f u)
  have hF (v : ℝ) : Integrable (F v) (volume.restrict (Ioc 0 H)) := (wInt d h x v).1
  have hG (v : ℝ) : Integrable (G v) (volume.restrict (Ioc 0 H)) :=
    ((wInt d (vInt h x) x v).const_mul _).1
  have a : ∀ᵐ u ∂volume.restrict (Ioc 0 H), ∀ z ∈ (univ : Set ℝ), ‖G z u‖ ≤ ‖V x f u‖ := by
    exact Eventually.of_forall fun u z _ => by simp [G,d.unit,norm_wave]
  have b : ∀ᵐ u ∂volume.restrict (Ioc 0 H), ∀ z ∈ (univ : Set ℝ),
      HasDerivAt (fun v => F v u) (G z u) z := by
    refine Eventually.of_forall fun u z _ => ?_
    have h' := ((((hasDerivAt_id' z).ofReal_comp.const_mul d.p).mul_const
      ((u:ℂ)-x)).cexp).mul_const (f u)
    convert h' using 1
    · rfl
    unfold G wave V
    push_cast
    ring
  have a' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (univ_mem (f := 𝓝 t)) (Eventually.of_forall fun v => (hF v).aestronglyMeasurable)
    (hF t) (hG t).aestronglyMeasurable a (vInt h x).1.norm b).2
  unfold coef
  simp only [intervalIntegral.integral_of_le hh]
  unfold G at a'
  rw [integral_const_mul] at a'
  exact a'

theorem split_parts {f g : Row} (hx : 0 < x) (hx' : x < H)
    (hf : ContinuousOn f (uIcc 0 H)) (he : f 0 = 0 ∧ f H = 0)
    (hg : IntervalIntegrable g volume 0 H)
    (hd : ∀ u ∈ Ioo 0 H, u ≠ x → HasDerivAt f (g u) u) (t : ℝ) :
    coef d H x g t = -(d.p*t) * coef d H x f t := by
  let h := fun u => wave d x t u * g u
  let k := fun u => wave d x t u * f u
  have hi := wInt d hg x t
  have hk := wInt d (hf.intervalIntegrable) x t
  have aux (a b : ℝ) (h0 : 0 ≤ a) (hb : b ≤ H) (hab : a ≤ b)
      (ho : b ≤ x ∨ x ≤ a) :
      (∫ u in a..b, h u) = k b - k a - d.p*t*(∫ u in a..b, k u) := by
    have hs : uIcc a b ⊆ uIcc 0 H := by
      rw [uIcc_of_le hab,uIcc_of_le (hx.trans hx').le]
      exact Icc_subset_Icc h0 hb
    have he' := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u' := fun u => d.p * t * wave d x t u) (v' := g)
      (wave_cont d x t).continuousOn (hf.mono hs) (fun u _ => wave_deriv d x t u)
      (fun u hu => by
        rw [min_eq_left hab,max_eq_right hab] at hu
        exact hd u ⟨h0.trans_lt hu.1,hu.2.trans_le hb⟩
          (ho.elim (fun q => (hu.2.trans_le q).ne) (fun q => (q.trans_lt hu.1).ne')))
      ((continuous_const.mul (wave_cont d x t)).intervalIntegrable _ _) (hg.mono_set hs)
    unfold h k
    simp_rw [mul_assoc (d.p * t)] at he'
    rw [he',intervalIntegral.integral_const_mul]
  have h1 : uIcc 0 x ⊆ uIcc 0 H := by
    rw [uIcc_of_le hx.le,uIcc_of_le (hx.trans hx').le]
    exact Icc_subset_Icc le_rfl hx'.le
  have h2 : uIcc x H ⊆ uIcc 0 H := by
    rw [uIcc_of_le hx'.le,uIcc_of_le (hx.trans hx').le]
    exact Icc_subset_Icc hx.le le_rfl
  change (∫ u in (0:ℝ)..H, h u) = _ * (∫ u in (0:ℝ)..H, k u)
  have kh : k H = 0 := by simp [k,he.2]
  have ko : k 0 = 0 := by simp [k,he.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set h1) (hi.mono_set h2),
      ← intervalIntegral.integral_add_adjacent_intervals (hk.mono_set h1) (hk.mono_set h2),
      aux 0 x le_rfl hx'.le hx.le (.inl le_rfl),aux x H hx.le le_rfl hx'.le (.inr le_rfl),kh,ko]
  ring

#print axioms freq
#print axioms split_parts
end HBL.V7.Item42
