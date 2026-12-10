module
public import HBL.V7.Original49Diagonal

/-! Projection, diagonal transport and reconstruction. The norms of the
coordinates enter quadratically. No orthogonality is assumed. -/
@[expose] public section
noncomputable section
open Real
namespace HBL.V7.Item48

variable {S m μ L D e s t : ℝ}
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Block (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (S L : ℝ) where
  project : ℝ → E →L[ℝ] X
  flow : ℝ → ℝ → X →L[ℝ] X
  inject : ℝ → X →L[ℝ] E
  proj_bound : ∀ u ≥ S, ‖project u‖ ≤ L
  inj_bound : ∀ u ≥ S, ‖inject u‖ ≤ L

def Block.transfer (b : Block E X S L) (s t : ℝ) : E →L[ℝ] E :=
  (b.inject s).comp ((b.flow s t).comp (b.project t))

theorem Block.estimate (b : Block E X S L) {d : ℝ} (hL : 0 ≤ L)
    (hs : S ≤ s) (ht : S ≤ t) (hd : 0 ≤ d)
    (h : ∀ x, ‖b.flow s t x‖ ≤ d*‖x‖) (x : E) :
    ‖b.transfer s t x‖ ≤ L^2*d*‖x‖ := by
  have h₁ := (b.project t).le_of_opNorm_le_of_le (b.proj_bound t ht) (le_refl ‖x‖)
  have h₂ := (b.inject s).le_of_opNorm_le_of_le (b.inj_bound s hs) (le_refl ‖b.flow s t (b.project t x)‖)
  have h₃ := (h (b.project t x)).trans (mul_le_mul_of_nonneg_left h₁ hd)
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₃ hL).trans ?_)
  exact le_of_eq (by ring)

def splitCost (D L : ℝ) : ℝ := (2*D+1)*L^2

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem combine_blocks (b : Block E X S L) (z : Block E Z S L)
    (p n : Block E ℝ S L) (hL : 0 ≤ L) (hD : 0 < D)
    (hS : 0 < S) (hμ : 0 ≤ μ) (he : 0 < e)
    (h : ∀ s ≥ S, ∀ t ≥ s, (∀ x, ‖b.flow s t x‖ ≤ D*(t/s)^μ*‖x‖) ∧
      (∀ x, ‖z.flow s t x‖ ≤ D*(t/s)^μ*‖x‖) ∧
      (∀ x, ‖p.flow s t x‖ ≤ exp (-e*(t-s))*‖x‖) ∧
      (∀ x, ‖n.flow t s x‖ ≤ exp (-e*(t-s))*‖x‖))
    (hs : S ≤ s) (ht : s ≤ t) (x : E) :
    ‖(b.transfer s t + z.transfer s t + p.transfer s t) x‖ ≤ splitCost D L*(t/s)^μ*‖x‖ ∧
    ‖n.transfer t s x‖ ≤ splitCost D L*exp (-e*(t-s))*‖x‖ := by
  obtain ⟨hb,hz,hp,hn⟩ := h s hs t ht
  have ht' := hs.trans ht
  have hw := Real.one_le_rpow ((one_le_div (hS.trans_le hs)).mpr ht) hμ
  have hw' := zero_le_one.trans hw
  have hq : exp (-e*(t-s)) ≤ (t/s)^μ :=
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le)
      (sub_nonneg.mpr ht))).trans hw
  have hpos := mul_nonneg hD.le hw'
  have hc := b.estimate hL hs ht' hpos hb x
  have h0 := z.estimate hL hs ht' hpos hz x
  have hu := p.estimate hL hs ht' hw'
    (fun y => (hp y).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg y))) x
  constructor
  · rw [add_apply,add_apply]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hc h0)) hu).trans ?_)
    unfold splitCost
    exact le_of_eq (by ring)
  · have hcost : L^2 ≤ splitCost D L := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    exact (n.estimate hL ht' hs (exp_pos _).le hn x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost
        (exp_pos _).le) (norm_nonneg _))

#print axioms Block.estimate
#print axioms combine_blocks
end HBL.V7.Item48
