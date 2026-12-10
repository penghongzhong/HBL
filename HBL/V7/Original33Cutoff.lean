module
public import HBL.V7.Original33Frames
public import HBL.V7.Original27Localized
import all HBL.V7.Original27Localized
import all HBL.V7.Original35Corrected
import all HBL.V7.Original36Kummer

/-! Item 33 in the radial energies used for the gluing estimate.
The weighted endpoint norm of the draft cannot be used as an unweighted
annular norm. No estimate for the Green operator is postulated here. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item33
open Item36 Item40

def Cutoff (χ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 5 χ ∧ (∀ x : ℝ, x < 1 → χ x = 1) ∧ ∀ x : ℝ, 2 < x → χ x = 0

def cutA (χ : ℝ → ℂ) (x : ℝ) : ℂ := x * deriv χ x
def cutB (χ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x:ℂ)^2 * deriv (deriv χ) x + 2*(x:ℂ) * deriv χ x

theorem cut_A_B {χ : ℝ → ℂ} (hc : Cutoff χ) : Annular (cutA χ) ∧ Annular (cutB χ) := by
  have h1 : ContDiff ℝ 4 (deriv χ) := (show ContDiff ℝ (4+1) χ from hc.1).deriv'
  have h2 : ContDiff ℝ 3 (deriv (deriv χ)) := (show ContDiff ℝ (3+1) (deriv χ) from h1).deriv'
  have hh : ContDiff ℝ 3 (deriv χ) := h1.of_le (by norm_num)
  have h3 : ContDiff ℝ 3 (cutA χ) := Complex.ofRealCLM.contDiff.mul hh
  have h4 : ContDiff ℝ 3 (cutB χ) :=
    ((Complex.ofRealCLM.contDiff.pow 2).mul h2).add
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul hh)
  have hz (x : ℝ) (c : ℂ) (h : χ =ᶠ[𝓝 x] fun _ => c) : cutA χ x = 0 ∧ cutB χ x = 0 := by
    rw [cutA,cutB,h.deriv_eq,h.deriv.deriv_eq]
    simp
  have hlo (x : ℝ) (hx : x < 1) := hz x 1
    (eventually_of_mem (Iio_mem_nhds hx) fun t ht => hc.2.1 t ht)
  have hhi (x : ℝ) (hx : 2 < x) := hz x 0
    (eventually_of_mem (Ioi_mem_nhds hx) fun t ht => hc.2.2 t ht)
  exact ⟨⟨h3,fun x h => (hlo x h).1,fun x h => (hhi x h).1⟩,
    h4,fun x h => (hlo x h).2,fun x h => (hhi x h).2⟩

def lead (F : ℝ → ℂ) (y : ℝ) : ℂ := 2*deriv F y / y + Complex.I/2 * F y
def low (F : ℝ → ℂ) (y : ℝ) : ℂ := F y / (y:ℂ)^2

/-- Only the far values of the two extensions are specified.
No regularity of the raw divisions at zero is imposed. -/
def Tail (F : ℝ → ℂ) (N : ℝ) : Prop :=
  Regular F ∧ ∃ P Q : ℝ → ℂ, Strong P N ∧ Strong Q N ∧
    (∀ y : ℝ, 1/2 ≤ y → P y = lead F y ∧ Q y = low F y)

def error (χ F : ℝ → ℂ) (Y : ℝ) : ℝ → ℂ :=
  Original27.comm (fun y => χ (y/Y)) F

theorem exact_cutoff {χ F : ℝ → ℂ} {Y y : ℝ} (hc : Cutoff χ) (hf : Regular F)
    (hY : 1/2 ≤ Y) (hy : 0 < y) (γ : ℝ) (q : ℂ) :
    Original22.radialOp γ q (fun x => χ (x/Y)*F x) y -
      χ (y/Y) * Original22.radialOp γ q F y = error χ F Y y ∧
    error χ F Y y = cutA χ (y/Y) * lead F y + cutB χ (y/Y) * low F y := by
  have hYp : 0 < Y := by linarith
  have hχ : ContDiff ℝ 2 χ := hc.1.of_le (by norm_num)
  have hχ' : ContDiff ℝ 2 (fun x => χ (x/Y)) := hχ.comp (contDiff_id.div_const Y)
  have hζ : Original27.Twice (fun x => χ (x/Y)) :=
    fun x _ => ⟨hχ'.differentiable (by norm_num) x,hχ'.differentiable_deriv_two x⟩
  have hF : Original27.Twice F := fun r hr => ⟨hf.d r hr,hf.dd r hr⟩
  constructor
  · rw [(Original27.local_product γ q hζ hF).2 y hy, add_sub_cancel_left]
    rfl
  obtain ⟨h1,h2⟩ := Item35.scaled_jets χ Y hχ y
  have h0 := Complex.ofReal_ne_zero.mpr hYp.ne'
  have h3 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [error,Original27.comm,h1,h2,cutA,cutB,lead,low]
  push_cast
  field_simp
  ring

theorem two_terms {χ F P Q : ℝ → ℂ} {Y y : ℝ} (hc : Cutoff χ) (hf : Regular F)
    (he : ∀ y : ℝ, 1/2 ≤ y → P y = lead F y ∧ Q y = low F y)
    (hY : 1/2 ≤ Y) (hy : 0 < y) :
    error χ F Y y = cutA χ (y/Y) * P y + cutB χ (y/Y) * Q y := by
  rw [(exact_cutoff hc hf hY hy 0 0).2]
  by_cases hh : 1/2 ≤ y
  · rw [(he y hh).1,(he y hh).2]
  have hu : y/Y < 1 := (div_lt_iff₀ (by linarith : 0 < Y)).2 (by linarith)
  obtain ⟨ha,hb⟩ := cut_A_B hc
  simp [ha.2.1 _ hu,hb.2.1 _ hu]

/-- Equality on positive radii suffices. For time derivatives at s=1
we use the extra margin provided by the extensions down to y=1/2. -/
theorem controlled_transfer {F G : ℝ → ℝ → ℂ} {d : ℝ}
    (hg : controlled G d)
    (he : ∀ s : ℝ, 1 ≤ s → ∀ r : ℝ, 0 < r →
      (fun t => F t r) =ᶠ[𝓝 s] (fun t => G t r)) :
    controlled F d := by
  obtain ⟨h,C,hC,hh⟩ := hg
  refine ⟨fun s hs r hr => (h s hs r hr).congr_of_eventuallyEq (he s hs r hr),C,hC,?_⟩
  intro s hs j hj
  obtain ⟨⟨hr,hi⟩,hx⟩ := hh s hs j hj
  have eq : EqOn (timeJet F j s) (timeJet G j s) (Ioi 0) := by
    intro r hr
    unfold timeJet
    split
    · exact (he s hs r hr).eq_of_nhds
    · rw [(he s hs r hr).deriv_eq]
  obtain ⟨ha,hb,hc⟩ := Item36.transfer eq ⟨fun r h => (hr r h).1,fun r h => (hr r h).2⟩ hi
  exact ⟨⟨fun r h => ⟨ha.d r h,ha.dd r h⟩,hb⟩,hc.trans_le hx⟩


def frameError (z : Frame) (χ F : ℝ → ℂ) (θ s : ℝ) :=
  dilate (error χ F (s^θ)) (z.a s) (z.b s)

theorem frame_control (z : Frame) {χ F : ℝ → ℂ} {N θ : ℝ}
    (ht : 0 ≤ θ) (hN : 0 ≤ N) (hc : Cutoff χ) (hf : Tail F N) :
    controlled (frameError z χ F θ) (z.rate-θ*N) := by
  obtain ⟨hr,P,Q,hP,hQ,he⟩ := hf
  obtain ⟨ha,hb⟩ := cut_A_B hc
  refine controlled_transfer (controlled_add (block_control z ha hP hN ht)
    (block_control z hb hQ hN ht)) ?_
  intro s hs r h
  have hsp : 0 < s := by linarith
  have hy : (1:ℝ)/2 < s^θ := lt_of_lt_of_le (by norm_num) (Real.one_le_rpow hs ht)
  have hz := (z.db s hs).continuousAt.eventually (Ioi_mem_nhds (z.pos s hs))
  have ht' := ((hasDerivAt_id' s).rpow_const (p := θ) (.inl hsp.ne')).continuousAt.eventually
    (Ioi_mem_nhds hy)
  filter_upwards [hz,ht'] with t hb ht
  simp only [frameError,dilate,Pi.add_apply,block,Item35.piece]
  rw [two_terms hc hr he (le_of_lt (show 1/2 < t^θ from ht))
    (mul_pos (show 0 < z.b t from hb) h),mul_add]

def moving (χ F : ℝ → ℂ) (q ν θ s : ℝ) :=
  profile (Original27.comm (fun y => χ (y / s ^ θ)) F) q ν s

theorem original33_corrected {χ F : ℝ → ℂ} {q ν N θ : ℝ}
    (hν : 1 < ν) (hq : 0 < q) (ht : 0 ≤ θ) (hN : 0 ≤ N)
    (hc : Cutoff χ) (hf : Tail F N) :
    controlled (moving χ F q ν θ) (-(q/(2*ν))-θ*N) :=
  frame_control (bubble ν q hν hq) ht hN hc hf

theorem fixed_radius {χ F : ℝ → ℂ} {N θ : ℝ}
    (ht : 0 ≤ θ) (hN : 0 ≤ N) (hc : Cutoff χ) (hf : Tail F N) :
    controlled (fun s : ℝ => error χ F (s^θ)) (-(θ*N)) := by
  have h := frame_control frozen ht hN hc hf
  have he : frameError frozen χ F θ = fun s : ℝ => error χ F (s^θ) := by
    funext s r
    simp [frameError,frozen,dilate]
  rw [he] at h
  simpa only [frozen,zero_sub] using h

theorem scale_derivative {χ F : ℝ → ℂ} {N : ℝ}
    (hN : 0 ≤ N) (hc : Cutoff χ) (hf : Tail F N) :
    controlled (error χ F) (-N) := by
  simpa using fixed_radius (θ := 1) zero_le_one hN hc hf

theorem enough_depth {χ F : ℝ → ℂ} {q ν N θ A : ℝ}
    (hν : 1 < ν) (hq : 0 < q) (ht : 0 ≤ θ) (hN : 0 ≤ N)
    (hc : Cutoff χ) (hf : Tail F N) (ha : A ≤ q/(2*ν)+θ*N) :
    controlled (moving χ F q ν θ) (-A) := by
  obtain ⟨hu,C,hC,he⟩ := original33_corrected hν hq ht hN hc hf
  refine ⟨hu,C,hC,?_⟩
  intro s hs j hj
  exact ⟨(he s hs j hj).1, (he s hs j hj).2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs (by linarith)) hC.le)⟩

#print axioms exact_cutoff
#print axioms frame_control
#print axioms original33_corrected
#print axioms fixed_radius
#print axioms scale_derivative
#print axioms enough_depth

end HBL.V7.Item33
