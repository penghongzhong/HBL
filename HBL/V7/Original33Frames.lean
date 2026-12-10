module
public import HBL.V7.Original33Annulus
import all HBL.V7.Original36Kummer
import all HBL.V7.Original35Corrected

/-!
The same annular product is treated at fixed self-similar radius
and after pulling it back to the bubble radius. In the latter frame
the derivative of the argument contributes -1/2 in addition to -θ.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item33
open Item36 Item40
open Item35 (piece hNorm xNorm)

structure Frame where
  a : ℝ → ℝ
  b : ℝ → ℝ
  A : ℝ
  B : ℝ
  rate : ℝ
  pos : ∀ s : ℝ, 1 ≤ s → 0 < b s
  da : ∀ s : ℝ, 1 ≤ s → HasDerivAt a (A*a s/s) s
  db : ∀ s : ℝ, 1 ≤ s → HasDerivAt b (B*b s/s) s
  bd : ∀ (P : ℝ → ℂ) (s : ℝ), 1 ≤ s → Regular P → radial P →
    Regular (dilate P (a s) (b s)) ∧ radial (dilate P (a s) (b s)) ∧
    xNorm (dilate P (a s) (b s)) ≤ (hNorm P 1 + hNorm P 2) * s ^ rate

def frozen : Frame where
  a := fun _ => 1
  b := fun _ => 1
  A := 0
  B := 0
  rate := 0
  pos := fun _ _ => one_pos
  da := fun s _ => by simpa using hasDerivAt_const s (1:ℝ)
  db := fun s _ => by simpa using hasDerivAt_const s (1:ℝ)
  bd := by
    intro P s _ hp hi
    have he : dilate P 1 1 = P := by funext y; simp [dilate]
    rw [he,Real.rpow_zero,mul_one]
    exact ⟨hp,hi,Item35.xNorm_add P⟩

theorem frame_power {ν s : ℝ} (p : ℝ) (hν : 1 < ν) (hs : 1 ≤ s) :
    HasDerivAt (fun t => (tau ν t)^p) ((-p/(2*ν)) * (tau ν s)^p / s) s :=
  Item36.power_deriv p hν (by linarith)

def bubble (ν q : ℝ) (hν : 1 < ν) (hq : 0 < q) : Frame where
  a := fun s => tau ν s ^ (q+ν/2)
  b := fun s => tau ν s ^ ν
  A := -(q+ν/2)/(2*ν)
  B := -ν/(2*ν)
  rate := -(q/(2*ν))
  pos := by
    intro s hs
    have hn : 0 < ν := by linarith
    have ht : 0 < s := by linarith
    unfold tau
    positivity
  da := fun _ hs => frame_power _ hν hs
  db := fun _ hs => frame_power _ hν hs
  bd := fun _ _ hs hp hi => profile_bound hp hi hν hq hs

def block (z : Frame) (a P : ℝ → ℂ) (θ s : ℝ) :=
  dilate (piece a P (s^θ)) (z.a s) (z.b s)

def phaseRow (z : Frame) (P : ℝ → ℂ) := mix z.A z.B P (euler P)
def cutRow (z : Frame) (a : ℝ → ℂ) (θ x : ℝ) :=
  ((z.B-θ:ℝ):ℂ) * euler a x

theorem block_bound (z : Frame) {a P : ℝ → ℂ} {p C N θ : ℝ}
    (ha : SupportedCut a) (hf : Symbol P (p+N) C)
    (hp : 1/2 < p) (hC : 0 ≤ C) (hN : 0 ≤ N) (ht : 0 ≤ θ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, 1 ≤ s →
      valid (block z a P θ s) ∧
      xNorm (block z a P θ s) ≤ M * s ^ (z.rate - θ*N) := by
  obtain ⟨M,hM,hf'⟩ := annulus_energy ha hf hp hC hN
  refine ⟨M,hM,?_⟩
  intro s hs
  have hsp : 0 < s := by linarith
  obtain ⟨hr,hi,he⟩ := hf' (s^θ) (Real.one_le_rpow hs ht)
  obtain ⟨hr',hi',hb⟩ := z.bd _ s hs hr hi
  refine ⟨⟨fun r h => ⟨hr'.d r h,hr'.dd r h⟩,hi'⟩,hb.trans ?_⟩
  apply (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hsp.le z.rate)).trans
  rw [mul_assoc, ← Real.rpow_mul hsp.le, ← Real.rpow_add hsp]
  exact le_of_eq (by congr 2; ring)

theorem block_deriv (z : Frame) {a P : ℝ → ℂ} {s r : ℝ} (θ : ℝ)
    (ha : SupportedCut a) (hf : Regular P) (hs : 1 ≤ s) (hr : 0 < r) :
    DifferentiableAt ℝ (fun t => block z a P θ t r) s ∧
    (s:ℂ) * deriv (fun t => block z a P θ t r) s =
      block z a (phaseRow z P) θ s r + block z (cutRow z a θ) P θ s r := by
  have hsp : 0 < s := by linarith
  have hθ := Real.rpow_pos_of_pos hsp θ
  have hb := (z.db s hs).mul_const r
  have hc := hb.fun_div ((hasDerivAt_id' s).rpow_const (p := θ) (.inl hsp.ne')) hθ.ne'
  have hd := (ha.1.differentiable (by norm_num) _).hasDerivAt.scomp s hc
  have hP := (hf.d _ (mul_pos (z.pos s hs) hr)).hasDerivAt.scomp s hb
  have H := (z.da s hs).ofReal_comp.fun_mul (hd.fun_mul hP)
  refine ⟨H.differentiableAt, ?_⟩
  have ht : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsp.ne'
  have hk : ((s ^ θ : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  change (s:ℂ)*deriv (fun t => (z.a t:ℂ) *
    ((a ∘ (fun u => z.b u * r / u^θ)) t * (P ∘ (fun u => z.b u*r)) t)) s = _
  rw [H.deriv]
  simp only [Function.comp_apply,Complex.real_smul,Real.rpow_sub_one hsp.ne',
    block,dilate,piece,phaseRow,cutRow,mix,euler]
  push_cast
  field_simp
  ring

def Annular (a : ℝ → ℂ) : Prop :=
  ContDiff ℝ 3 a ∧ (∀ x : ℝ, x < 1 → a x = 0) ∧ (∀ x : ℝ, 2 < x → a x = 0)

theorem Annular.basic {a : ℝ → ℂ} (ha : Annular a) : SupportedCut a :=
  ⟨ha.1.of_le (by norm_num),ha.2⟩

theorem Annular.eulerRow {a : ℝ → ℂ} (ha : Annular a) (z : Frame) (θ : ℝ) :
    SupportedCut (cutRow z a θ) := by
  obtain ⟨h1,h2⟩ := Item35.eulerCut_regular a ha.1 ha.2.2
  refine ⟨contDiff_const.mul h1,?_,?_⟩
  · intro x hx
    have he : a =ᶠ[𝓝 x] (fun _ => 0) :=
      eventually_of_mem (Iio_mem_nhds hx) fun _ hy => ha.2.1 _ hy
    rw [cutRow,euler,he.deriv_eq]
    simp
  · intro x hx
    rw [cutRow,show euler a x = 0 from h2 x hx,mul_zero]

def Strong (P : ℝ → ℂ) (N : ℝ) : Prop :=
  ∃ p C : ℝ, 1/2 < p ∧ 0 < C ∧ Symbol P (p+N) C ∧ Symbol (euler P) (p+N) C

theorem block_control (z : Frame) {a P : ℝ → ℂ} {N θ : ℝ}
    (ha : Annular a) (hf : Strong P N) (hN : 0 ≤ N) (ht : 0 ≤ θ) :
    controlled (block z a P θ) (z.rate - θ*N) := by
  obtain ⟨p,C,hp,hC,hP,hD⟩ := hf
  have hm : Symbol (phaseRow z P) (p+N) ((‖(z.A:ℂ)‖+‖(z.B:ℂ)‖)*C) :=
    mix_symbol hP hD _ _
  obtain ⟨X,hX,hx⟩ := block_bound z ha.basic hP hp hC.le hN ht
  obtain ⟨Y,hY,hy⟩ := block_bound z ha.basic hm hp (by positivity) hN ht
  obtain ⟨Z,hZ,hz⟩ := block_bound z (ha.eulerRow z θ) hP hp hC.le hN ht
  have hd := @block_deriv z a P
  refine ⟨fun s hs r hr => (hd θ ha.basic hP.toRegular hs hr).1,X+2*(Y+Z),by positivity,?_⟩
  intro s hs j _
  have hsp : 0 < s := by linarith
  have hsn := Real.rpow_pos_of_pos hsp (z.rate-θ*N)
  by_cases hj : j = 0
  · have he : timeJet (block z a P θ) j s = block z a P θ s := by
      funext r; simp [timeJet,hj]
    rw [he]
    exact ⟨(hx s hs).1,(hx s hs).2.trans (mul_le_mul_of_nonneg_right (by linarith) hsn.le)⟩
  · have he (r : ℝ) (hr : 0 < r) :
        timeJet (block z a P θ) j s r =
        block z a (phaseRow z P) θ s r + block z (cutRow z a θ) P θ s r := by
      rw [timeJet, ite_eq_right hj]
      exact (block_deriv z θ ha.basic hP.toRegular hs hr).2
    obtain ⟨hv,hb⟩ := valid_add (hy s hs).1 (hz s hs).1 he
    refine ⟨hv,hb.trans ?_⟩
    linarith [(hy s hs).2,(hz s hs).2,mul_pos hX hsn]

#print axioms block_bound
#print axioms block_deriv
#print axioms block_control

end HBL.V7.Item33
