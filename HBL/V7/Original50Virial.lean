import HBL.V7.Original41Weight
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-! Coercivity of the localized virial quadratic forms at β = 2/3.
The variable t is (1 + ρ²/M²)⁻¹. In the radial momentum term
|v| = t √w₂. The same margin works for both signs of the flux. -/
noncomputable section
namespace HBL.V7.Item50.Virial

def kin (t : ℝ) : ℝ := 3/2 + 4/3*t^2*(4*t-3)
def mass (t : ℝ) : ℝ := 11/36*(3/2+2/3*t)
def flux (t : ℝ) : ℝ := (4/9-26/9*t)*t

theorem weights (t : ℝ) :
    let β : ℝ := 2/3
    let k : ℝ := 3/2
    let a : ℝ := 11/36
    let d := 4*t-4
    let c := β-1/2
    kin t = k+2*β*t^2*(1+d) ∧
    mass t = a*(k+4*β-2+c*d) ∧
    flux t = (β*(1-2*β-k-c*d)-2*a*(2+d))*t := by
  dsimp [kin,mass,flux]
  constructor
  · ring
  constructor <;> ring

theorem det_bernstein (t : ℝ) :
    4*kin t*mass t-flux t^2 =
      11/4*(1-t)^4 + 55/18*4*t*(1-t)^3 + 2047/972*6*t^2*(1-t)^2 +
      176/81*4*t^3*(1-t) + 55/36*t^4 := by
  unfold kin mass flux
  ring

theorem det_lower {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    55/36 ≤ 4*kin t*mass t-flux t^2 := by
  have ha : 0 ≤ 1-t := sub_nonneg.mpr hu
  rw [det_bernstein]
  linarith only [show 0 ≤ (1-t)^4 by positivity,
    show 0 ≤ t*(1-t)^3 by positivity, show 0 ≤ t^2*(1-t)^2 by positivity,
    show 0 ≤ t^3*(1-t) by positivity]

theorem kin_lower {t : ℝ} (ht : 0 ≤ t) : 7/6 ≤ kin t := by
  unfold kin
  linarith only [show 0 ≤ (4*t+1)*(t-1/2)^2 by positivity]

theorem trace_bound {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    kin t + mass t ≤ 4 := by
  have ha : 0 ≤ 1-t := sub_nonneg.mpr hu
  unfold kin mass
  linarith only [ha,show 0 ≤ (1-t)*(4*t^2+t+1) by positivity]

theorem square_bound {e j p c : ℝ} (he : c < e)
    (hd : p^2 ≤ 4*(e-c)*(j-c)) (x y : ℝ) :
    c*(x^2+y^2) ≤ e*x^2+j*y^2-p*x*y := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [sq_nonneg (2*(e-c)*x-p*y),
    mul_le_mul_of_nonneg_right hd (sq_nonneg y)]

theorem virial_positive {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (x y : ℝ) :
    1/12*(x^2+y^2) ≤ kin t*x^2+mass t*y^2-flux t*x*y := by
  apply square_bound
  · linarith only [kin_lower ht]
  · linarith only [det_lower ht hu,trace_bound ht hu]

theorem energy_positive {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (x y : ℝ) :
    1/12*(x^2+y^2) ≤ x^2+11/36*y^2-(-2/3*t)*x*y := by
  have h := square_bound (e := 1) (j := 11/36) (p := -2/3*t) (c := 1/12)
    (by norm_num) (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]) x y
  simpa only [one_mul] using h

theorem weighted_im {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (x y w : ℝ)
    (hw : |w| ≤ |x*y|) :
    1/12*(x^2+y^2) ≤ kin t*x^2+mass t*y^2-flux t*w := by
  have h := mul_le_mul_of_nonneg_left hw (abs_nonneg (flux t))
  rw [← abs_mul,← abs_mul] at h
  have hk := (le_abs_self (flux t*w)).trans h
  rcases le_total 0 (flux t*(x*y)) with hp|hp
  · rw [abs_of_nonneg hp] at hk
    linarith only [hk,virial_positive ht hu x y]
  · rw [abs_of_nonpos hp] at hk
    linarith only [hk,virial_positive ht hu (-x) y]

#print axioms weights
#print axioms det_bernstein
#print axioms det_lower
#print axioms kin_lower
#print axioms trace_bound
#print axioms square_bound
#print axioms virial_positive
#print axioms energy_positive
#print axioms weighted_im
end HBL.V7.Item50.Virial
end

/-! Shooting with a partial lifespan. Time runs backward from the terminal
datum. Values of u outside segments on which Alive holds are immaterial. -/
noncomputable section
namespace HBL.V7.Item50.Backward
open Set
open scoped Topology

def SegmentDependence (Alive : ℝ → ℝ → Prop) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ a t, 0 ≤ t → Alive a t → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ b : ℝ, dist b a < δ → Alive b t ∧ ∀ r ∈ Icc (0:ℝ) t, |u b r - u a r| < ε

def exitUp (Alive : ℝ → ℝ → Prop) (u : ℝ → ℝ → ℝ) : Set ℝ :=
  {a | ∃ t : ℝ, 0 ≤ t ∧ Alive a t ∧ ∃ ε : ℝ, 0 < ε ∧ 1+ε < u a t ∧
    ∀ r ∈ Icc (0:ℝ) t, -1+ε < u a r}

variable {Alive : ℝ → ℝ → Prop} {u : ℝ → ℝ → ℝ}

theorem SegmentDependence.neg (h : SegmentDependence Alive u) :
    SegmentDependence Alive (fun a r => -u a r) := by
  intro a t ht ha ε hε
  obtain ⟨δ,hδ,hb⟩ := h a t ht ha ε hε
  refine ⟨δ,hδ,?_⟩
  intro b hba
  obtain ⟨hy,he⟩ := hb b hba
  refine ⟨hy,?_⟩
  intro r hr
  rw [neg_sub_neg,abs_sub_comm]
  exact he r hr

theorem exit_open (h : SegmentDependence Alive u) : IsOpen (exitUp Alive u) := by
  rw [Metric.isOpen_iff]
  rintro a ⟨t,ht,ha,ε,hε,hu,hl⟩
  obtain ⟨δ,hδ,hb⟩ := h a t ht ha (ε/2) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro b hba
  obtain ⟨hy,he⟩ := hb b (Metric.mem_ball.mp hba)
  refine ⟨t,ht,hy,ε/2,half_pos hε,?_,?_⟩
  · linarith only [hu,(abs_lt.mp (he t ⟨ht,le_rfl⟩)).1]
  · intro r hr
    linarith only [hl r hr,(abs_lt.mp (he r hr)).1]

theorem exit_disjoint (a : ℝ) (hp : a ∈ exitUp Alive u)
    (hn : a ∈ exitUp Alive (fun b t => -u b t)) : False := by
  obtain ⟨t,ht,_,ε,hε,hu,hl⟩ := hp
  obtain ⟨r,hr,_,δ,hδ,hu',hl'⟩ := hn
  rcases le_total r t with h|h
  · linarith only [hl r ⟨hr,h⟩,hu',hε,hδ]
  · linarith only [hl' t ⟨ht,h⟩,hu,hε,hδ]

/-- A surviving segment exists even when the arrival time is not given
as a continuous function of the shooting parameter. -/
theorem shooting (h : SegmentDependence Alive u)
    (hp : (1:ℝ) ∈ exitUp Alive u)
    (hn : (-1:ℝ) ∈ exitUp Alive (fun b t => -u b t))
    (Survives : ℝ → Prop)
    (escape : ∀ a ∈ Icc (-1:ℝ) 1, ¬ Survives a →
      a ∈ exitUp Alive u ∪ exitUp Alive (fun b t => -u b t)) :
    ∃ a ∈ Icc (-1:ℝ) 1, Survives a := by
  by_contra bad
  have cover : Icc (-1:ℝ) 1 ⊆ exitUp Alive u ∪ exitUp Alive (fun b t => -u b t) :=
    fun a ha => escape a ha (fun hs => bad ⟨a,ha,hs⟩)
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  obtain ⟨a,_,ha,hb⟩ := isPreconnected_Icc _ _ (exit_open h) (exit_open h.neg) cover
    ⟨1,right_mem_Icc.mpr hab,hp⟩ ⟨-1,left_mem_Icc.mpr hab,hn⟩
  exact exit_disjoint a ha hb

/-- Sign at contact for Y = s^(5/4) y₋. -/
theorem transverse {ω b y e dy : ℝ} (hb : b ≤ ω/4) (hy : y^2 = 1)
    (he : |e| < ω/4) (h : dy = (b-ω)*y + e) : y*dy < -ω/2 := by
  have ht : y = 1 ∨ y = -1 := by
    have : (y-1)*(y+1) = 0 := by linarith only [hy]
    rcases mul_eq_zero.mp this with ha|ha
    · left; linarith
    · right; linarith
  rcases ht with h1|h1 <;> rw [h,h1] <;>
    linarith only [hb,(abs_lt.mp he).1,(abs_lt.mp he).2]

#print axioms SegmentDependence.neg
#print axioms exit_open
#print axioms exit_disjoint
#print axioms shooting
#print axioms transverse
end HBL.V7.Item50.Backward
end

/-! Terminal estimates after multiplication by s^(2 m). In the PDE
application d is the rescaled norm of the radiation and the zero modes,
and F is the rescaled, possibly indefinite, energy. -/
noncomputable section
namespace HBL.V7.Item50.Backward
open Set Filter
open scoped Topology

theorem increase {F : ℝ → ℝ} {x y v : ℝ} (hx : x < y)
    (hf : HasDerivAt F v x) (hv : 0 < v) :
    ∃ z ∈ Ioc x y, F x < F z := by
  have h := hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hv)
  obtain ⟨t,hg,ht⟩ := (h.and (Ioo_mem_nhdsGT (sub_pos.mpr hx))).exists
  change 0 < t⁻¹ • (F (x+t) - F x) at hg
  rw [smul_eq_mul] at hg
  have hp : 0 < t := ht.1
  refine ⟨x+t,⟨by linarith, by linarith only [ht.2]⟩,?_⟩
  by_contra! hh
  exact hg.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (sub_nonpos.mpr hh))

/-- Bound a rescaled energy by its terminal value and the normalized error.
Only rightward growth is needed if the energy overshoots the threshold. -/
theorem terminal_bound {S N κ A B : ℝ} {F : ℝ → ℝ}
    (hS : 0 < S) (hk : 0 < κ) (hAB : A ≤ κ*B)
    (hc : ContinuousOn F (Icc S N)) (hn : F N ≤ B)
    (hf : ∀ s ∈ Ico S N, ∃ v : ℝ, HasDerivAt F v s ∧ κ*F s - A ≤ s*v) :
    ∀ s ∈ Icc S N, F s ≤ B := by
  intro s hs
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ hc
  have hmax : F s ≤ F x := hm hs
  by_contra! he
  have hgt := he.trans_le hmax
  have hlt : x < N := lt_of_le_of_ne hx.2 (by
    intro h
    rw [h] at hgt
    exact hgt.not_ge hn)
  obtain ⟨v,hv,hb⟩ := hf x ⟨hx.1,hlt⟩
  have hp : 0 < x*v := (sub_pos.mpr
    (hAB.trans_lt (mul_lt_mul_of_pos_left hgt hk))).trans_le hb
  have hvp : 0 < v := pos_of_mul_pos_right hp (hS.le.trans hx.1)
  obtain ⟨z,hz,hh⟩ := increase hlt hv hvp
  exact hh.not_ge (hm (show z ∈ Icc S N from ⟨hx.1.trans hz.1.le,hz.2⟩))

theorem absorb {S N κ A B c E r : ℝ} {F d : ℝ → ℝ}
    (hS : 0 < S) (hk : 0 < κ) (hAB : A ≤ κ*B)
    (hc : ContinuousOn F (Icc S N)) (hn : F N ≤ B)
    (hf : ∀ s ∈ Ico S N, ∃ v : ℝ, HasDerivAt F v s ∧ κ*F s - A ≤ s*v)
    (hco : ∀ s ∈ Icc S N, c*d s^2 ≤ F s + E)
    (hpos : 0 < c) (hr : 0 ≤ r) (hsmall : B+E ≤ c*r^2) :
    ∀ s ∈ Icc S N, d s ≤ r := by
  intro s hs
  have h := terminal_bound hS hk hAB hc hn hf s hs
  have hh := (hco s hs).trans ((add_le_add_left h E).trans hsmall)
  have hsq := le_of_mul_le_mul_left hh hpos
  nlinarith

theorem radiation {S N A B c E r : ℝ} {F d : ℝ → ℝ}
    (hS : 0 < S) (hAB : A ≤ 9/16*B)
    (hc : ContinuousOn F (Icc S N)) (hn : F N ≤ B)
    (hf : ∀ s ∈ Ico S N, ∃ v : ℝ, HasDerivAt F v s ∧
      (2*(33/32)-3/2)*F s - A ≤ s*v)
    (hco : ∀ s ∈ Icc S N, c*d s^2 ≤ F s + E)
    (hpos : 0 < c) (hr : 0 ≤ r) (hsmall : B+E ≤ c*r^2) :
    ∀ s ∈ Icc S N, d s ≤ r :=
  absorb hS (by norm_num : (0:ℝ) < 2*(33/32)-3/2)
    (by linarith only [hAB]) hc hn hf hco hpos hr hsmall

theorem high_frequency {S N A B c E r : ℝ} {F d : ℝ → ℝ}
    (hS : 0 < S) (hAB : A ≤ 137/192*B)
    (hc : ContinuousOn F (Icc S N)) (hn : F N ≤ B)
    (hf : ∀ s ∈ Ico S N, ∃ v : ℝ, HasDerivAt F v s ∧
      (2*(131/128)-4/3)*F s - A ≤ s*v)
    (hco : ∀ s ∈ Icc S N, c*d s^2 ≤ F s + E)
    (hpos : 0 < c) (hr : 0 ≤ r) (hsmall : B+E ≤ c*r^2) :
    ∀ s ∈ Icc S N, d s ≤ r :=
  absorb hS (by norm_num : (0:ℝ) < 2*(131/128)-4/3)
    (by linarith only [hAB]) hc hn hf hco hpos hr hsmall

#print axioms increase
#print axioms terminal_bound
#print axioms absorb
#print axioms radiation
#print axioms high_frequency
end HBL.V7.Item50.Backward
end

noncomputable section
namespace HBL.V7.Item50.Backward
open Filter
open scoped Topology

/-- Decay in the renormalized variables pays for the physical dilation. -/
theorem rate_gain {F : ℝ → ℝ} {C a b : ℝ} (h : b < a)
    (hb : ∀ᶠ t in atTop, 0 ≤ F t ∧ t ^ a * F t ≤ C) :
    Tendsto (fun t => t ^ b * F t) atTop (𝓝 0) := by
  have hp : 0 < a-b := sub_pos.mpr h
  have ht : Tendsto (fun x : ℝ => x ^ (a-b)) atTop atTop := by
    rw [(atTop_basis' 0).tendsto_right_iff]
    intro y hy
    filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop (y ^ (a-b)⁻¹)] with x hx hz
    exact (Real.rpow_inv_le_iff_of_pos (by positivity) hx hp).mp hz
  have hn : Tendsto (fun x : ℝ => x ^ (-(a-b))) atTop (𝓝 0) := by
    refine ht.inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (Real.rpow_neg hx.le (a-b)).symm
  have h0 := hn.mul_const C
  rw [zero_mul] at h0
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with t ht hp
    exact mul_nonneg (Real.rpow_nonneg hp.le _) ht.1
  · filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with t ht hp
    have hg := mul_le_mul_of_nonneg_left ht.2 (Real.rpow_nonneg hp.le (-(a-b)))
    rwa [← mul_assoc, ← Real.rpow_add hp, show -(a-b)+a=b by ring] at hg

/-- The physical Laplacian of the correction tends to zero, including its neutral modes. -/
theorem laplacian_error {E : Type*} [NormedAddCommGroup E]
    {q : ℝ → E} {C : ℝ}
    (hb : ∀ᶠ s in atTop, s ^ (25/32 : ℝ) * ‖q s‖ ≤ C) :
    Tendsto (fun s => (3*s) ^ (2/3 : ℝ) * ‖q s‖) atTop (𝓝 0) := by
  have h := (rate_gain (F := fun s => ‖q s‖) (C := C)
    (show (2/3 : ℝ) < 25/32 by norm_num)
    (hb.mono fun _ hs => ⟨norm_nonneg _,hs⟩)).const_mul ((3:ℝ) ^ (2/3 : ℝ))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) ht.le, mul_assoc]

/-- An absolute o(1) error stays absolute after adding the solution correction. -/
theorem transfer {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E} {a : ℝ → ℝ}
    (h : Tendsto (fun t => ‖f t‖ - a t) atTop (𝓝 0))
    (hg : Tendsto (fun t => ‖g t‖) atTop (𝓝 0)) :
    Tendsto (fun t => ‖f t + g t‖ - a t) atTop (𝓝 0) := by
  have h1 := h.sub hg
  have h2 := h.add hg
  rw [sub_zero] at h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 ?_ ?_
  · intro t
    change ‖f t‖ - a t - ‖g t‖ ≤ ‖f t + g t‖ - a t
    have ht := norm_sub_le (f t + g t) (g t)
    rw [add_sub_cancel_right] at ht
    linarith
  · intro t
    change ‖f t + g t‖ - a t ≤ ‖f t‖ - a t + ‖g t‖
    linarith [norm_add_le (f t) (g t)]

/-- Apply both estimates to the very same family. Here f is the physical
approximate Laplacian, g the physical correction and q its unscaled form.
The coefficient K is kept general so this also applies to other cores. -/
theorem absolute_rate {E : Type*} [NormedAddCommGroup E]
    {f g q : ℝ → E} {C K : ℝ}
    (hf : Tendsto (fun s => ‖f s‖ - K * (3*s) ^ (2/3 : ℝ)) atTop (𝓝 0))
    (hg : ∀ᶠ s in atTop, ‖g s‖ = (3*s) ^ (2/3 : ℝ) * ‖q s‖)
    (hq : ∀ᶠ s in atTop, s ^ (25/32 : ℝ) * ‖q s‖ ≤ C) :
    Tendsto (fun s => ‖f s + g s‖ - K * (3*s) ^ (2/3 : ℝ)) atTop (𝓝 0) := by
  apply transfer hf
  exact (laplacian_error hq).congr' (hg.mono fun _ h => h.symm)

#print axioms absolute_rate
#print axioms rate_gain
#print axioms laplacian_error
#print axioms transfer
end HBL.V7.Item50.Backward
end

/-! Work directly on the normed predual of the solution space.
The test space needs no topology. All pairings are real. -/
noncomputable section
namespace HBL.V7.Item50.Adjoint
open Filter
open scoped Topology
variable {T X : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exact adjoint criterion for a single forcing. No injectivity or
closed range of the tested operator is assumed. -/
theorem lift_iff (D : T →ₗ[ℝ] X) (f : T →ₗ[ℝ] ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∀ t, ‖f t‖ ≤ r * ‖D t‖) ↔
    ∃ z : X →L[ℝ] ℝ, ‖z‖ ≤ r ∧ ∀ t, z (D t) = f t := by
  constructor
  · intro h
    have he (x y : T) (hxy : D x = D y) : f x = f y := by
      have g := h (x-y)
      rw [map_sub,map_sub,hxy,sub_self,norm_zero,mul_zero] at g
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm g (norm_nonneg _)))
    have hp (u : LinearMap.range D) : ∃ t, D t = (u : X) := u.property
    choose p hp using hp
    let a : LinearMap.range D →ₗ[ℝ] ℝ := {
      toFun := fun u => f (p u)
      map_add' := by
        intro x y
        rw [← map_add]
        apply he
        rw [hp,map_add,hp,hp]
        rfl
      map_smul' := by
        intro c x
        change f (p (c • x)) = c • f (p x)
        rw [← map_smul]
        apply he
        rw [hp,map_smul,hp]
        rfl }
    have ha (u : LinearMap.range D) : ‖a u‖ ≤ r * ‖u‖ := by
      change ‖f (p u)‖ ≤ r * ‖(u : X)‖
      simpa only [hp] using h (p u)
    obtain ⟨z,hz,hn⟩ := exists_extension_norm_eq (LinearMap.range D) (a.mkContinuous r ha)
    refine ⟨z,hn.trans_le (a.mkContinuous_norm_le hr ha),?_⟩
    intro t
    let u : LinearMap.range D := ⟨D t,t,rfl⟩
    exact (hz u).trans (he (p u) t (hp u))
  · rintro ⟨z,hz,h⟩ t
    rw [← h]
    exact (z.le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

/-- Extend only the difference in the measured right hand sides.
There is no selection map in the hypotheses. -/
theorem lift_step (D : T →ₗ[ℝ] X) (f g : T →ₗ[ℝ] ℝ)
    {r : ℝ} (hr : 0 ≤ r) (x : X →L[ℝ] ℝ) (hx : ∀ t, x (D t) = f t)
    (h : ∀ t, ‖g t - f t‖ ≤ r * ‖D t‖) :
    ∃ y : X →L[ℝ] ℝ, ‖y-x‖ ≤ r ∧ ∀ t, y (D t) = g t := by
  obtain ⟨z,hz,he⟩ := (lift_iff D (g-f) hr).mp h
  refine ⟨z+x,by rwa [add_sub_cancel_right],?_⟩
  intro t
  rw [add_apply,he,LinearMap.sub_apply,hx,sub_add_cancel]

#print axioms lift_iff
#print axioms lift_step
end HBL.V7.Item50.Adjoint
end

/-! Accumulate Hahn--Banach lifts of successive defects. -/
noncomputable section
namespace HBL.V7.Item50.Adjoint
open Filter
open scoped Topology
variable {T X : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The norm ledger leaves room to lift every later defect. -/
theorem step_budget {Y : Type*} [NormedAddCommGroup Y]
    {x y z : Y} {d : ℝ} (h : ‖x‖ + 2 * ‖y-x‖ ≤ 2*d)
    (hg : ‖z-y‖ ≤ (1/2:ℝ) * ‖y-x‖) :
    ‖y‖ + 2 * ‖z-y‖ ≤ 2*d := by
  linarith only [h,hg,norm_le_norm_sub_add y x]

/-- A dual solution to the nonlinear equation follows from inequalities
on test vectors. A right inverse, a compatible family of extensions,
and uniqueness of the linear lifts are not assumed. -/
theorem dual_iteration (D : T →ₗ[ℝ] X)
    (F : (X →L[ℝ] ℝ) → T →ₗ[ℝ] ℝ)
    {d : ℝ} (hd : 0 ≤ d)
    (h0 : ∀ t, ‖F 0 t‖ ≤ d * ‖D t‖)
    (hl : ∀ x y, ‖x‖ ≤ 2*d → ‖y‖ ≤ 2*d →
      ∀ t, ‖F x t - F y t‖ ≤ (1/2:ℝ) * ‖x-y‖ * ‖D t‖) :
    ∃ x : X →L[ℝ] ℝ, ‖x‖ ≤ 2*d ∧ ∀ t, x (D t) = F x t := by
  obtain ⟨v,hv,hv'⟩ := (lift_iff D (F 0) hd).mp h0
  let P := {p : (X →L[ℝ] ℝ) × (X →L[ℝ] ℝ) //
    ‖p.1‖ + 2 * ‖p.2-p.1‖ ≤ 2*d ∧ ∀ t, p.2 (D t) = F p.1 t}
  have h₁ (p : P) : ‖p.val.1‖ ≤ 2*d := by
    linarith only [p.property.1,norm_nonneg (p.val.2-p.val.1)]
  have h₂ (p : P) : ‖p.val.2‖ ≤ 2*d := by
    linarith only [p.property.1,norm_nonneg (p.val.2-p.val.1),
      norm_le_norm_sub_add p.val.2 p.val.1]
  have hstep (p : P) : ∃ q : P, q.val.1 = p.val.2 ∧
      ‖q.val.2-q.val.1‖ ≤ 1/2 * ‖p.val.2-p.val.1‖ := by
    obtain ⟨z,hz,he⟩ := lift_step D (F p.val.1) (F p.val.2)
      (by positivity : (0:ℝ) ≤ 1/2 * ‖p.val.2-p.val.1‖) p.val.2
      p.property.2 (hl _ _ (h₂ p) (h₁ p))
    exact ⟨⟨(p.val.2,z),step_budget p.property.1 hz,he⟩,rfl,hz⟩
  choose step hs hdif using hstep
  let start : P := ⟨(0,v),by
    change ‖(0 : X →L[ℝ] ℝ)‖ + 2 * ‖v-0‖ ≤ 2*d
    rw [sub_zero,norm_zero,zero_add]
    exact mul_le_mul_of_nonneg_left hv (by norm_num),hv'⟩
  let u : ℕ → P := fun n => (step^[n]) start
  let z : ℕ → X →L[ℝ] ℝ := fun n => (u n).val.1
  have hu (n : ℕ) : u (n+1) = step (u n) := Function.iterate_succ_apply' step n start
  have hz (n : ℕ) : z (n+1) = (u n).val.2 := by
    unfold z
    rw [hu,hs]
  have decay (n : ℕ) : ‖(u n).val.2-(u n).val.1‖ ≤ d * (1/2:ℝ)^n := by
    induction n with
    | zero =>
      change ‖v-0‖ ≤ d * (1/2:ℝ)^0
      rwa [sub_zero,pow_zero,mul_one]
    | succ n ih =>
      rw [hu,pow_succ]
      exact (hdif (u n)).trans (by linarith only [ih])
  have hc : CauchySeq z := by
    refine cauchySeq_of_le_geometric (1/2:ℝ) d (by norm_num) fun n => ?_
    rw [dist_comm,dist_eq_norm,hz]
    exact decay n
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  have hb : ‖x‖ ≤ 2*d := le_of_tendsto hx.norm (Eventually.of_forall fun n => h₁ (u n))
  refine ⟨x,hb,?_⟩
  intro t
  have ht : Tendsto (fun n => z (n+1) (D t)) atTop (𝓝 (x (D t))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hu' := (tendsto_iff_norm_sub_tendsto_zero.mp (hx.comp (tendsto_add_atTop_nat 1))).mul_const ‖D t‖
    rw [zero_mul] at hu'
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hu'
    exact (z (n+1) - x).le_opNorm (D t)
  have he : Tendsto (fun n => F (z n) t) atTop (𝓝 (x (D t))) := by
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    change z (n+1) (D t) = F (z n) t
    rw [hz]
    exact (u n).property.2 t
  have hf : Tendsto (fun n => F (z n) t) atTop (𝓝 (F x t)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hu' := (((hx.sub_const x).norm).const_mul (1/2:ℝ)).mul_const ‖D t‖
    rw [sub_self,norm_zero,mul_zero,zero_mul] at hu'
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => hl _ _ (h₁ (u n)) hb t) hu'
  exact tendsto_nhds_unique he hf

#print axioms step_budget
#print axioms dual_iteration
end HBL.V7.Item50.Adjoint
end

/-! The transversality test, including hits at the terminal datum,
implies the open exits used in the connectedness argument. -/
noncomputable section
namespace HBL.V7.Item50.Backward
open Set
variable {Alive : ℝ → ℝ → Prop} {u : ℝ → ℝ → ℝ}

theorem positive_contact {a t v : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn (u a) (Icc 0 t))
    (hprev : ∀ r ∈ Ico 0 t, -1 < u a r)
    (hext : ∃ T > t, ∀ r ∈ Ioc t T, Alive a r)
    (hy : u a t = 1) (hd : HasDerivAt (u a) v t) (hv : 0 < v) :
    a ∈ exitUp Alive u := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht,le_rfl⟩ hc
  have hx' : -1 < u a x := by
    rcases hx.2.eq_or_lt with h|h
    · rw [h,hy]
      norm_num
    exact hprev x ⟨hx.1,h⟩
  obtain ⟨T,hT,ha⟩ := hext
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp hd.continuousAt 1 one_pos
  have ht' : t < min T (t+δ/2) := lt_min hT (by linarith)
  obtain ⟨z,hz,hz'⟩ := increase ht' hd hv
  obtain ⟨hzT,hzδ⟩ := le_min_iff.mp hz.2
  let ε := min 1 (min ((1+u a x)/2) ((u a z-1)/2))
  have e1 : ε ≤ 1 := min_le_left _ _
  have e2 : ε ≤ (1+u a x)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ (u a z-1)/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨z,ht.trans hz.1.le,ha z ⟨hz.1,hzT⟩,ε,?_,?_,?_⟩
  · exact lt_min one_pos (lt_min (by linarith) (by linarith))
  · linarith
  · intro r hr
    rcases le_total r t with h|h
    · exact lt_of_lt_of_le (show -1 + ε < u a x by linarith only [e2,hx'])
        (hmin (show r ∈ Icc (0:ℝ) t from ⟨hr.1,h⟩))
    · have hdist : dist r t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [hr.2,hzδ,hδ]
      have hval := hc' hdist
      rw [Real.dist_eq, hy] at hval
      linarith only [(abs_lt.mp hval).1,e1]

def Contact (u : ℝ → ℝ → ℝ) (a t : ℝ) : Prop :=
  0 ≤ t ∧ (u a t)^2 = 1 ∧ ∀ r ∈ Ico 0 t, |u a r| < 1

/-- The sign of the derivative is reversed since r = N-s. -/
theorem shoot_from_contact
    (h : SegmentDependence Alive u)
    (hi : ∀ a ∈ Icc (-1:ℝ) 1, u a 0 = a)
    (hc : ∀ a ∈ Icc (-1:ℝ) 1, ∀ t, Contact u a t →
      ContinuousOn (u a) (Icc 0 t) ∧ (∃ T > t, ∀ r ∈ Ioc t T, Alive a r) ∧
      ∃ ω b e v : ℝ, b ≤ ω/4 ∧ |e| < ω/4 ∧ HasDerivAt (u a) v t ∧
        -v = (b-ω)*u a t + e)
    (Survives : ℝ → Prop)
    (hstop : ∀ a ∈ Icc (-1:ℝ) 1, ¬ Survives a → ∃ t, Contact u a t) :
    ∃ a ∈ Icc (-1:ℝ) 1, Survives a := by
  have key : ∀ a ∈ Icc (-1:ℝ) 1, ∀ t, Contact u a t →
      (u a t = 1 → a ∈ exitUp Alive u) ∧
      (u a t = -1 → a ∈ exitUp Alive (fun b r => -u b r)) := by
    intro a ha t ht
    obtain ⟨hcont,hext,ω,b,e,v,hb,he,hd,eq⟩ := hc a ha t ht
    have he' := transverse hb ht.2.1 he eq
    have hw := (abs_nonneg e).trans_lt he
    constructor
    · intro hy
      rw [hy] at he'
      exact positive_contact ht.1 hcont
        (fun r hr => (abs_lt.mp (ht.2.2 r hr)).1) hext hy hd (by linarith)
    · intro hy
      rw [hy] at he'
      exact positive_contact (u := fun b r => -u b r) ht.1 hcont.neg
        (fun r hr => neg_lt_neg (abs_lt.mp (ht.2.2 r hr)).2) hext
        (by simp [hy]) hd.neg (by linarith)
  have h0 : ∀ a ∈ Icc (-1:ℝ) 1, a^2 = 1 → Contact u a 0 := by
    intro a ha hs
    exact ⟨le_rfl,by rw [hi a ha,hs],fun r hr => False.elim (hr.2.not_ge hr.1)⟩
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hn : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  refine shooting h ((key 1 hp 0 (h0 1 hp (by norm_num))).1 (hi 1 hp))
    ((key (-1) hn 0 (h0 (-1) hn (by norm_num))).2 (hi (-1) hn)) Survives ?_
  intro a ha hbad
  obtain ⟨t,ht⟩ := hstop a ha hbad
  have hy : (u a t - 1)*(u a t + 1) = 0 := by linarith only [ht.2.1]
  rcases mul_eq_zero.mp hy with hh|hh
  · exact Or.inl ((key a ha t ht).1 (by linarith))
  · exact Or.inr ((key a ha t ht).2 (by linarith))

#print axioms positive_contact
#print axioms shoot_from_contact
end HBL.V7.Item50.Backward
end
