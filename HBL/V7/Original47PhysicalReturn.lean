module
public import HBL.V7.Original40Rows
public import HBL.V7.Original36Endpoint
public import HBL.V7.Original38Decay
import all HBL.V7.Original35Corrected

/-! Physical return for individual inner and transient self-similar terms.
No assertion that these terms realize the matched Hartree solution. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.PhysicalReturn
open Item35 Original38

def lam (ν s : ℝ) := (2*ν*s) ^ Original38.exponent ν

def back (ν s : ℝ) (f : ℝ → ℂ) :=
  Item36.dilate f (Real.sqrt (lam ν s)) (lam ν s)

theorem scaling {ν s : ℝ} (hν : 1 < ν) (hs : 1 ≤ s) {f : ℝ → ℂ}
    (hf : Item40.valid f) :
    lam ν s = (lengthScale ν s)⁻¹ ∧ Item36.radial (back ν s f) ∧
    hNorm (back ν s f) 1 = hNorm f 1 ∧
    hNorm (back ν s f) 2 = lam ν s * hNorm f 2 := by
  have hv : 0 < ν := by linarith
  have hp : 0 < s := by linarith
  have hl : 0 < lam ν s := by unfold lam; positivity
  have hr : Item36.Regular f := ⟨fun r h => (hf.1 r h).1,fun r h => (hf.1 r h).2⟩
  have h := Item36.dilation_energy hr hf.2 (Real.sqrt_pos.mpr hl) hl
  refine ⟨?_,fun m hm => (h m hm).1,?_,?_⟩
  · unfold lam lengthScale
    rw [Real.rpow_neg (by positivity),inv_inv]
  · unfold hNorm back
    rw [(h 1 (.inl rfl)).2,ite_eq_left rfl,Real.sq_sqrt hl.le,div_self hl.ne',one_mul]
  · unfold hNorm back
    rw [(h 2 (.inr rfl)).2,ite_eq_right (by decide : (2:ℕ) ≠ 1),Real.sq_sqrt hl.le,
      ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le]

theorem transient {ν q s : ℝ} (hν : 1 < ν) (hq : ν/2 ≤ q) (hs : 1 ≤ s)
    {f : ℝ → ℂ} (hf : Item36.Endpoint f) :
    let u := back ν s (Item36.profile f q ν s)
    Item36.radial u ∧
    hNorm u 1 = Item36.tau ν s ^ q * hNorm f 1 ∧
    hNorm u 2 = Item36.tau ν s ^ (q-1/2) * hNorm f 2 := by
  have hv : 0 < ν := by linarith
  have hp : 0 < s := by linarith
  obtain ⟨_,_,h⟩ := Item36.for_filtration hν (show 0 < q by linarith) hf
  obtain ⟨hr,hi,_⟩ := h s hs 0 (by decide)
  have hvf : Item40.valid (Item36.profile f q ν s) := ⟨hr,hi⟩
  obtain ⟨hl,hu,h₁,h₂⟩ := scaling hν hs hvf
  obtain ⟨_,_,he,_⟩ := Item36.original36_corrected hν (show 0 < q by linarith) hf
  refine ⟨hu,h₁.trans ?_,h₂.trans ?_⟩
  · simpa using (he s hs 1 (.inl rfl)).2
  · have hl' : lam ν s = Item36.tau ν s ^ (-(1:ℝ)/2-ν) := by
      rw [hl,← (physical_scale hν hp).2,inv_inv]
      unfold Item36.tau
      rw [neg_div]
    have ht : 0 < Item36.tau ν s := by unfold Item36.tau; positivity
    rw [hl',(he s hs 2 (.inr rfl)).2,← mul_assoc,← Real.rpow_add ht]
    congr 2
    push_cast
    ring

theorem transient_vanishes {ν q : ℝ} (hν : 1 < ν) (hq : ν/2 ≤ q)
    {f : ℝ → ℂ} (hf : Item36.Endpoint f) :
    Tendsto (fun s => xNorm (back ν s (Item36.profile f q ν s))) atTop (𝓝 0) := by
  have hv : 0 < ν := by linarith
  have ht : Tendsto (Item36.tau ν) atTop (𝓝 0) := by
    exact (tendsto_rpow_neg_atTop (show 0 < 1/(2*ν) by positivity)).comp
      (tendsto_id.atTop_mul_const' (by positivity : 0 < 2*ν) |>.congr fun s => mul_comm s _)
  have he (p C : ℝ) (hp : 0 < p) :
      Tendsto (fun s => Item36.tau ν s ^ p * C) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using (ht.rpow_const (p := p) (Or.inr hp.le)).mul_const C
  have h := (he q (hNorm f 1) (by linarith)).add (he (q-1/2) (hNorm f 2) (by linarith))
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => Real.sqrt_nonneg _
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  obtain ⟨_,h1,h2⟩ := transient hν hq hs hf
  exact (xNorm_add _).trans (add_le_add h1.le h2.le)

theorem inner_rates {ν ρ μ : ℝ} (hν : 1 < ν) (a L : ℕ) (χ P : ℝ → ℂ)
    (hχ : ContDiff ℝ 3 χ) (hz : ∀ x : ℝ, 2 < x → χ x = 0)
    (hp : ∃ C : ℝ, 0 < C ∧ SymbolBound P μ L C) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, 1 ≤ s →
      let u := back ν s (profile χ P ρ (1/4) a s)
      Item36.radial u ∧ hNorm u 1 ≤ M * rate s ρ (1/4) μ 1 a L ∧
        hNorm u 2 ≤ lam ν s * (M * rate s ρ (1/4) μ 2 a L) := by
  obtain ⟨⟨M,hM,h⟩,_⟩ := original35_corrected χ P ρ (1/4) μ a L
    (by norm_num) (by norm_num) hχ hz hp
  obtain ⟨_,_,_,hi⟩ := Item40.inner_control χ P ρ μ a L hχ hz hp le_rfl (show 0 < (1:ℝ) by norm_num)
  refine ⟨M,hM,fun s hs => ?_⟩
  have hvf : Item40.valid (profile χ P ρ (1/4) a s) := (hi s hs 0 (by decide)).1
  obtain ⟨_,hu,h1,h2⟩ := scaling hν hs hvf
  have hv : 0 < ν := by linarith
  have hs' : 0 < s := by linarith
  exact ⟨hu,h1.le.trans (h s hs 0 (by decide) 1 (.inl rfl)).2,
    h2.le.trans (mul_le_mul_of_nonneg_left (h s hs 0 (by decide) 2 (.inr rfl)).2
      (by unfold lam; positivity))⟩

#print axioms scaling
#print axioms transient
#print axioms transient_vanishes
#print axioms inner_rates

private theorem decay (p C : ℝ) (n : ℕ) (hp : p < 0) :
    Tendsto (fun s : ℝ => C * (s^p * (1+Real.log s)^n)) atTop (𝓝 0) := by
  have ht := tendsto_rpow_neg_atTop (show 0 < -(p/2) by linarith)
  rw [neg_neg] at ht
  obtain ⟨D,hD,hd⟩ := absorb_log n (-(p/2)) (by linarith)
  have hl : Tendsto (fun s : ℝ => s^p * (1+Real.log s)^n) atTop (𝓝 0) := by
    have hu := ht.const_mul D
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
      have : 0 < s := by linarith
      have := Real.log_nonneg hs
      positivity
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    have hs' : 0 < s := by linarith
    apply (mul_le_mul_of_nonneg_left (hd s hs) (Real.rpow_nonneg hs'.le p)).trans
    rw [mul_left_comm,← Real.rpow_add hs',show p + -(p/2) = p/2 by ring]
  simpa only [mul_zero] using hl.const_mul C

theorem inner_vanishes {ν ρ μ : ℝ} (hν : 1 < ν) (a L : ℕ) (χ P : ℝ → ℂ)
    (hχ : ContDiff ℝ 3 χ) (hz : ∀ x : ℝ, 2 < x → χ x = 0)
    (hp : ∃ C : ℝ, 0 < C ∧ SymbolBound P μ L C)
    (h₁ : 0 < ρ - (1/4) * growth μ 1)
    (h₂ : exponent ν < ρ - (1/4) * growth μ 2) :
    Tendsto (fun s => xNorm (back ν s (profile χ P ρ (1/4) a s))) atTop (𝓝 0) := by
  have hv : 0 < ν := by linarith
  obtain ⟨M,_,hr⟩ := inner_rates (ρ := ρ) hν a L χ P hχ hz hp
  have ha := decay (-ρ+1/4*growth μ 1) M (a+L+1) (by linarith)
  have hb := decay (exponent ν+(-ρ+1/4*growth μ 2)) ((2*ν)^(exponent ν)*M)
    (a+L+1) (by linarith)
  have h := ha.add hb
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => Real.sqrt_nonneg _
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  have hs' : 0 < s := by linarith
  obtain ⟨_,h1,h2⟩ := hr s hs
  apply (xNorm_add _).trans
  refine add_le_add h1 (h2.trans_eq ?_)
  unfold lam rate
  rw [Real.mul_rpow (by positivity) hs'.le, Real.rpow_add hs' (exponent ν)]
  ring

theorem first_inner_vanishes {ν : ℝ} (hν : 1 < ν) (a L : ℕ) (χ P : ℝ → ℂ)
    (hχ : ContDiff ℝ 3 χ) (hz : ∀ x : ℝ, 2 < x → χ x = 0)
    (hp : ∃ C : ℝ, 0 < C ∧ SymbolBound P 1 L C) :
    Tendsto (fun s => xNorm (back ν s (profile χ P 1 (1/4) a s))) atTop (𝓝 0) :=
  inner_vanishes hν a L χ P hχ hz hp (by norm_num [growth])
    (by norm_num [growth]; linarith [(exponent_range hν).2.2])

#print axioms inner_vanishes
#print axioms first_inner_vanishes
end HBL.V7.PhysicalReturn
