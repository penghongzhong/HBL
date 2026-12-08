import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! The fourth-power source of the actual physical Hartree potential.
Both its value and its Euler derivative obey the two-scale majorant, from
first-order bounds on the field itself. The exterior uses the real/imaginary
splitting and the exact quartic difference; no absolute-value Lipschitz
estimate across the leading real and imaginary terms is used. -/
noncomputable section
open Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity

def bubbleWeight (l r : ℝ) : ℝ := l^2 / (l^2+r^2)^2

def bubble (l r : ℝ) : ℝ := Real.sqrt l / Real.sqrt (l^2+r^2)

def radiationWeight (r : ℝ) : ℝ := r/(1+r^2)

def firstOrder (f : ℝ → ℝ) (r : ℝ) : ℝ := |f r| + |r * deriv f r|

private structure Jet where
  value : ℝ
  slope : ℝ

private def jet (f : ℝ → ℝ) (r : ℝ) : Jet := ⟨f r, r * deriv f r⟩
private def size (a : Jet) := |a.value| + |a.slope|
private def add (a b : Jet) : Jet := ⟨a.value + b.value, a.slope + b.slope⟩
private def sub (a b : Jet) : Jet := ⟨a.value - b.value, a.slope - b.slope⟩
private def mul (a b : Jet) : Jet := ⟨a.value*b.value,a.slope*b.value+a.value*b.slope⟩
private def sq (a : Jet) := mul a a
private def fourth (a : Jet) := sq (sq a)
private def diff (a b h : Jet) := sub (sq (add (sq a) (sq b))) (fourth h)

private theorem posSize (a : Jet) : 0 ≤ size a := add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem size_add (a b : Jet) : size (add a b) ≤ size a + size b := by
  dsimp [size,add]
  linarith [abs_add_le a.value b.value,abs_add_le a.slope b.slope]

private theorem size_sub (a b : Jet) : size (sub a b) ≤ size a + size b := by
  dsimp [size,sub]
  linarith [abs_sub a.value b.value,abs_sub a.slope b.slope]

private theorem size_mul (a b : Jet) : size (mul a b) ≤ size a * size b := by
  dsimp [size,mul]
  rw [abs_mul]
  have h := abs_add_le (a.slope*b.value) (a.value*b.slope)
  rw [abs_mul,abs_mul] at h
  nlinarith [mul_nonneg (abs_nonneg a.slope) (abs_nonneg b.slope)]

private theorem size_sq (a : Jet) : size (sq a) ≤ size a ^ 2 := by
  simpa only [sq,pow_two] using size_mul a a

private theorem size_fourth (a : Jet) : size (fourth a) ≤ size a ^ 4 := by
  calc
    _ ≤ size (sq a)^2 := size_sq _
    _ ≤ (size a ^ 2)^2 := pow_le_pow_left₀ (posSize _) (size_sq a) 2
    _ = _ := by ring

private theorem inner_est (a b h : Jet) {K : ℝ}
    (ha : size a ≤ K) (hb : size b ≤ K) (hh : size h ≤ K) :
    size (diff a b h) ≤ 5*K^4 := by
  have hsum : size (add (sq a) (sq b)) ≤ K^2+K^2 := (size_add _ _).trans
    (add_le_add ((size_sq a).trans (pow_le_pow_left₀ (posSize _) ha _))
                ((size_sq b).trans (pow_le_pow_left₀ (posSize _) hb _)))
  calc
    _ ≤ size (sq (add (sq a) (sq b))) + size (fourth h) := size_sub _ _
    _ ≤ (K^2+K^2)^2 + K^4 := add_le_add
      ((size_sq _).trans (pow_le_pow_left₀ (posSize _) hsum _))
      ((size_fourth h).trans (pow_le_pow_left₀ (posSize _) hh _))
    _ = _ := by ring

private theorem split_quartic (a b h : Jet) :
    diff a b h = add (add (fourth a) (add (mul (sq a) (sq b)) (mul (sq a) (sq b))))
        (mul (mul (sub b h) (add b h)) (add (sq b) (sq h))) := by
  cases a; cases b; cases h
  unfold diff fourth sq add sub mul
  congr 1 <;> dsimp <;> ring

private theorem outer_est (a b h : Jet) {A B E : ℝ} (hA : size a ≤ A)
    (hB : size b ≤ B) (hH : size h ≤ B) (hE : size (sub b h) ≤ E) :
    size (diff a b h) ≤ A^4 + 2*A^2*B^2 + 4*E*B^3 := by
  have ha := (size_sq a).trans (pow_le_pow_left₀ (posSize _) hA 2)
  have hb := (size_sq b).trans (pow_le_pow_left₀ (posSize _) hB 2)
  have hh := (size_sq h).trans (pow_le_pow_left₀ (posSize _) hH 2)
  have he := (posSize _).trans hE
  have hBn := (posSize _).trans hB
  have hAB := (size_mul (sq a) (sq b)).trans (mul_le_mul ha hb (posSize _) (sq_nonneg _))
  have hleft := (size_add (fourth a) _).trans (add_le_add
    ((size_fourth a).trans (pow_le_pow_left₀ (posSize _) hA 4))
    ((size_add _ _).trans (add_le_add hAB hAB)))
  have hsum := (size_add b h).trans (add_le_add hB hH)
  have hprod := (size_mul (sub b h) _).trans (mul_le_mul hE hsum (posSize _) he)
  have hright := (size_mul _ (add (sq b) (sq h))).trans (mul_le_mul hprod
    ((size_add _ _).trans (add_le_add hb hh)) (posSize _) (mul_nonneg he (add_nonneg hBn hBn)))
  rw [split_quartic]
  exact ((size_add _ _).trans (add_le_add hleft hright)).trans_eq (by ring)

private theorem jet_sq {f : ℝ → ℝ} {r : ℝ} (hf : DifferentiableAt ℝ f r) :
    jet (fun x => (f x)^2) r = sq (jet f r) := by
  dsimp [jet,sq,mul]
  rw [deriv_fun_pow hf]
  congr 1 <;> ring

private theorem jet_add {f g : ℝ → ℝ} {r : ℝ} (hf : DifferentiableAt ℝ f r)
    (hg : DifferentiableAt ℝ g r) :
    jet (fun x => f x + g x) r = add (jet f r) (jet g r) := by
  dsimp [jet,add]
  rw [deriv_fun_add hf hg,mul_add]

private theorem jet_sub {f g : ℝ → ℝ} {r : ℝ} (hf : DifferentiableAt ℝ f r)
    (hg : DifferentiableAt ℝ g r) :
    jet (fun x => f x - g x) r = sub (jet f r) (jet g r) := by
  dsimp [jet,sub]
  rw [deriv_fun_sub hf hg,mul_sub]

def densityDifference (v : ℝ → ℂ) (h : ℝ → ℝ) (r : ℝ) := ‖v r‖^4 - h r^4

private theorem density_jet (v : ℝ → ℂ) (h : ℝ → ℝ) {r : ℝ}
    (ha : DifferentiableAt ℝ (fun x => (v x).re) r)
    (hb : DifferentiableAt ℝ (fun x => (v x).im) r) (hh : DifferentiableAt ℝ h r) :
    jet (densityDifference v h) r =
      diff (jet (fun x => (v x).re) r) (jet (fun x => (v x).im) r) (jet h r) := by
  have hfun : densityDifference v h = (fun x => (((v x).re^2+(v x).im^2)^2) - (h x^2)^2) := by
    funext x
    dsimp only [densityDifference]
    rw [show ‖v x‖^4 = (‖v x‖^2)^2 by ring, Complex.sq_norm]
    simp only [Complex.normSq_apply]
    ring
  have h1 : DifferentiableAt ℝ (fun x => ((v x).re^2+(v x).im^2)^2) r := ((ha.pow 2).add (hb.pow 2)).pow 2
  have h2 : DifferentiableAt ℝ (fun x => (h x^2)^2) r := (hh.pow 2).pow 2
  have h3 : DifferentiableAt ℝ (fun x => (v x).re^2+(v x).im^2) r := (ha.pow 2).add (hb.pow 2)
  have h4 : DifferentiableAt ℝ (fun x => (h x)^2) r := hh.pow 2
  have h5 : DifferentiableAt ℝ (fun x => (v x).re^2) r := ha.pow 2
  have h6 : DifferentiableAt ℝ (fun x => (v x).im^2) r := hb.pow 2
  rw [hfun,jet_sub h1 h2,
    jet_sq h3,jet_add h5 h6,jet_sq ha,jet_sq hb,
    jet_sq h4,jet_sq hh]
  rfl

private theorem bubble_sq {l : ℝ} (hl : 0 ≤ l) (r : ℝ) :
    bubble l r ^ 2 = l / (l^2+r^2) := by
  rw [bubble,div_pow, Real.sq_sqrt hl,Real.sq_sqrt (by positivity)]

private theorem bubble_fourth {l : ℝ} (hl : 0 ≤ l) (r : ℝ) :
    bubble l r ^ 4 = bubbleWeight l r := by
  rw [show 4=2*2 by decide, pow_mul,bubble_sq hl,div_pow,bubbleWeight]

private theorem cross_bound {l r : ℝ} (hl : 0 < l) :
    bubble l r ^ 2 * radiationWeight r ^ 2 ≤ l * bubbleWeight 1 r := by
  rw [bubble_sq hl.le, radiationWeight, div_pow, bubbleWeight]
  have hp : 0 < l^2+r^2 := by positivity
  have hs : 0 < 1+r^2 := by positivity
  norm_num only [one_pow]
  field_simp [hp.ne',hs.ne']
  nlinarith [mul_nonneg hl.le (sq_nonneg l)]

private theorem radiation_fourth (r : ℝ) : radiationWeight r ^ 4 ≤ bubbleWeight 1 r := by
  dsimp [radiationWeight,bubbleWeight]
  have hs : 0 < 1+r^2 := by positivity
  norm_num only [one_pow]
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [sq_nonneg r, sq_nonneg (r^2), pow_nonneg (sq_nonneg r) 3]

/-- Starting from component bounds on the real physical field and imaginary radiation,
the weighted fourth-power density difference is bounded everywhere by the sum
of the fourth power of the concentrating bubble and an order-l coefficient at
physical scale one. The cutoff radius is arbitrary. -/
theorem density_first_order_bound (v : ℝ → ℂ) (h : ℝ → ℝ) {l r R C : ℝ}
    (hl : 0 < l) (hC : 0 ≤ C)
    (ha : DifferentiableAt ℝ (fun x => (v x).re) r)
    (hb : DifferentiableAt ℝ (fun x => (v x).im) r) (hh : DifferentiableAt ℝ h r)
    (hreal : firstOrder (fun x => (v x).re) r ≤ C*bubble l r)
    (hcore : r ≤ R → firstOrder (fun x => (v x).im) r ≤ C*bubble l r ∧
       firstOrder h r ≤ C*bubble l r)
    (hout : R < r → firstOrder (fun x => (v x).im) r ≤ C*radiationWeight r ∧
       firstOrder h r ≤ C*radiationWeight r ∧
       firstOrder (fun x => (v x).im - h x) r ≤ C*l*radiationWeight r) :
    firstOrder (densityDifference v h) r ≤ 6*C^4*(bubbleWeight l r + l*bubbleWeight 1 r) := by
  change size (jet (densityDifference v h) r) ≤ _
  rw [density_jet v h ha hb hh]
  have hlB : 0 ≤ bubbleWeight l r := by unfold bubbleWeight; positivity
  have h1B : 0 ≤ l*bubbleWeight 1 r := by unfold bubbleWeight; positivity
  by_cases hc : r ≤ R
  · obtain ⟨hu,hh0⟩ := hcore hc
    have hs := inner_est (jet (fun x => (v x).re) r) (jet (fun x => (v x).im) r) (jet h r) (K := C*bubble l r) hreal hu hh0
    rw [mul_pow,bubble_fourth hl.le] at hs
    nlinarith [mul_nonneg (pow_nonneg hC 4) hlB,mul_nonneg (pow_nonneg hC 4) h1B]
  · obtain ⟨hu,hh0,he⟩ := hout (lt_of_not_ge hc)
    change size (jet (fun x => (v x).im - h x) r) ≤ _ at he
    rw [jet_sub hb hh] at he
    have hs := outer_est (jet (fun x => (v x).re) r) (jet (fun x => (v x).im) r) (jet h r) hreal hu hh0 he
    calc
      _ ≤ _ := hs
      _ = C^4*(bubble l r^4+2*(bubble l r^2*radiationWeight r^2)+4*l*radiationWeight r^4) := by ring
      _ ≤ C^4*(bubbleWeight l r + 2*(l*bubbleWeight 1 r) + 4*l*bubbleWeight 1 r) := by
        rw [bubble_fourth hl.le]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cross_bound hl) (by norm_num)))
          (mul_le_mul_of_nonneg_left (radiation_fourth r) (by positivity))) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg hC 4) hlB]

private theorem firstOrder_local {f g : ℝ → ℝ} {r : ℝ} (hf : f =ᶠ[𝓝 r] g) :
    firstOrder f r = firstOrder g r := by rw [firstOrder,firstOrder,hf.eq_of_nhds,hf.deriv_eq]

private theorem firstOrder_mul_const (l : ℝ) (hl : 0 ≤ l) (k : ℝ → ℝ) (r : ℝ) :
    firstOrder (fun x => l * k x) r = l * firstOrder k r := by
  unfold firstOrder
  rw [deriv_const_mul_field,show r*(l*deriv k r)=l*(r*deriv k r) by ring]
  simp only [abs_mul,abs_of_nonneg hl,mul_add]

private theorem radWeight_le {r : ℝ} (hr : 0 ≤ r) : radiationWeight r ≤ r := by
  apply (div_le_iff₀ (by positivity : 0 < 1+r^2)).2
  nlinarith [mul_nonneg hr (sq_nonneg r)]

/-- The raw compactly supported profile bounds of Appendix A imply the global
radiation weight with an explicit constant depending only on the support radius. -/
theorem compact_radiation_weight (h : ℝ → ℝ) {C D r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hprofile : r ≤ D → firstOrder h r ≤ C*r)
    (hzero : D < r → h =ᶠ[𝓝 r] fun _ => (0:ℝ)) :
    firstOrder h r ≤ C*(1+D^2)*radiationWeight r := by
  have hp : 0 < 1+r^2 := by positivity
  by_cases hd : r ≤ D
  · calc
      firstOrder h r ≤ C*r := hprofile hd
      _ ≤ _ := by
        unfold radiationWeight
        rw [← mul_div_assoc,le_div_iff₀ hp]
        nlinarith [mul_nonneg (mul_nonneg hC hr) (sub_nonneg.mpr (pow_le_pow_left₀ hr hd 2))]
  · rw [firstOrder_local (hzero (lt_of_not_ge hd))]
    simp only [firstOrder,deriv_const,mul_zero,abs_zero,add_zero]
    exact mul_nonneg (by positivity) (div_nonneg hr hp.le)

private theorem outer_bubble_compare {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    Real.sqrt l / r ≤ 2*bubble l r := by
  have hr := hl.trans_le hlr
  have hp : 0 < l^2+r^2 := by positivity
  have hx : Real.sqrt (l^2+r^2) ≤ 2*r := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity,by nlinarith [pow_le_pow_left₀ hl.le hlr 2,sq_nonneg r]⟩
  rw [bubble,← mul_div_assoc,div_le_div_iff₀ hr (Real.sqrt_pos.mpr hp)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg l) (sub_nonneg.mpr hx)]

private theorem inner_bubble_compare {l r R A : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hr : 0 < r)
    (hrR : r ≤ R) (hR : R^2 ≤ A*Real.sqrt l) :
    r ≤ (1+A)*bubble l r := by
  have hp : 0 < l^2+r^2 := by positivity
  have hsq := Real.sq_sqrt hp.le
  have hr0 : r ≤ Real.sqrt (l^2+r^2) :=
    (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg l]))
  have hls : l ≤ Real.sqrt l := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hl1)])
  rw [bubble,← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr hp)]
  have h1 := mul_le_mul_of_nonneg_right hr0 (Real.sqrt_nonneg (l^2+r^2))
  have h2 := pow_le_pow_left₀ hr.le hrR 2
  nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hl1)]

/-- Appendical outer candidate b = h + l K, with real component bounded by
sqrt(l)/r outside the matching radius, and both components bounded by the
ground state inside. All displayed field bounds include the Euler derivative. -/
theorem matched_density_first_order_bound (v : ℝ → ℂ) (h K : ℝ → ℝ) {l r R A C : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hlR : l ≤ R) (hR : R^2 ≤ A*Real.sqrt l)
    (ha : DifferentiableAt ℝ (fun x => (v x).re) r)
    (hb : DifferentiableAt ℝ (fun x => (v x).im) r)
    (hh : DifferentiableAt ℝ h r) (hK : DifferentiableAt ℝ K r)
    (hprof : firstOrder h r ≤ C*radiationWeight r)
    (hkprof : firstOrder K r ≤ C*radiationWeight r)
    (hinner : r ≤ R → firstOrder (fun x => (v x).re) r ≤ C*bubble l r ∧
      firstOrder (fun x => (v x).im) r ≤ C*bubble l r)
    (houter : R < r → firstOrder (fun x => (v x).re) r ≤ C*(Real.sqrt l/r) ∧
      (fun x => (v x).im) =ᶠ[𝓝 r] fun x => h x + l*K x) :
    firstOrder (densityDifference v h) r ≤
      6*((3+A)*C)^4*(bubbleWeight l r+l*bubbleWeight 1 r) := by
  have hB : 0 ≤ bubble l r := by unfold bubble; positivity
  have hw : 0 ≤ radiationWeight r := div_nonneg hr.le (by positivity)
  have hCm : C ≤ (3+A)*C := by nlinarith [mul_nonneg hA hC]
  have h2Cm : C+C ≤ (3+A)*C := by nlinarith [mul_nonneg hA hC]
  apply density_first_order_bound v h (R:=R) hl (by positivity) ha hb hh
  · by_cases hc : r ≤ R
    · exact (hinner hc).1.trans (mul_le_mul_of_nonneg_right hCm hB)
    · have hd := (houter (lt_of_not_ge hc)).1
      have hscale := outer_bubble_compare hl (hlR.trans (le_of_not_ge hc))
      exact hd.trans ((mul_le_mul_of_nonneg_left hscale hC).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr h2Cm) hB]))
  · intro hIn
    refine ⟨(hinner hIn).2.trans (mul_le_mul_of_nonneg_right hCm hB),?_⟩
    calc
      firstOrder h r ≤ C * radiationWeight r := hprof
      _ ≤ C*((1+A)*bubble l r) := mul_le_mul_of_nonneg_left
        ((radWeight_le hr.le).trans (inner_bubble_compare hl hl1 hr hIn hR)) hC
      _ ≤ _ := by nlinarith [mul_nonneg hC hB]
  · intro hOut
    have heq := (houter hOut).2
    have heqerr : (fun x => (v x).im - h x) =ᶠ[𝓝 r] fun x => l*K x := by
      filter_upwards [heq] with x hx
      change (v x).im = h x + l*K x at hx
      rw [hx,add_sub_cancel_left]
    have herr : firstOrder (fun x => (v x).im - h x) r ≤ l*(C*radiationWeight r) := by
      rw [firstOrder_local heqerr,firstOrder_mul_const l hl.le]
      exact mul_le_mul_of_nonneg_left hkprof hl.le
    refine ⟨?_,hprof.trans (mul_le_mul_of_nonneg_right hCm hw),?_⟩
    · rw [firstOrder_local heq]
      change size (jet (fun x => h x + l*K x) r) ≤ _
      rw [jet_add hh (hK.const_mul l)]
      have hBound := size_add (jet h r) (jet (fun x => l*K x) r)
      apply hBound.trans
      change firstOrder h r + firstOrder (fun x => l*K x) r ≤ _
      rw [firstOrder_mul_const l hl.le]
      calc
        _ ≤ C*radiationWeight r + l*(C*radiationWeight r) :=
          add_le_add hprof (mul_le_mul_of_nonneg_left hkprof hl.le)
        _ ≤ (C+C)*radiationWeight r := by nlinarith [mul_nonneg (sub_nonneg.mpr hl1) (mul_nonneg hC hw)]
        _ ≤ _ := mul_le_mul_of_nonneg_right h2Cm hw
    · exact herr.trans (by nlinarith [mul_nonneg (mul_nonneg hl.le hw) (sub_nonneg.mpr hCm)])

#print axioms density_first_order_bound
#print axioms compact_radiation_weight
#print axioms matched_density_first_order_bound
end HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity
