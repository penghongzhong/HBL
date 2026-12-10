import HBL.V7.Original50Splice

/-! Scalar L² specialization of Original50Mass, Original50Weak and
Original50Energy for Laplacians. These estimates concern actual L² classes. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item50.ScalarMass

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev E := ℂ
abbrev H := MeasureTheory.Lp E 2 (volume : Measure X)

theorem square (W : H) : (∫ x : X, ‖W x‖^2) = ‖W‖^2 := by
  rw [← real_inner_self_eq_norm_sq W, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem weighted {a : ℝ} (hp : 0 < a) {B W : H}
    (hd : ∀ᵐ x : X, ‖B x‖^2 = a⁻¹ ^3 * ‖W (a⁻¹ • x)‖^2) (φ : X → ℝ) :
    (∫ x : X, φ x * ‖B x‖^2) = ∫ y : X, φ (a • y) * ‖W y‖^2 := by
  let f := fun y : X => φ (a • y) * ‖W y‖^2
  calc
    _ = ∫ x : X, a⁻¹ ^3 * f (a⁻¹ • x) := by
      apply integral_congr_ae
      filter_upwards [hd] with x hx
      rw [hx, show f (a⁻¹ • x) = φ x * ‖W (a⁻¹ • x)‖^2 by
        unfold f; rw [smul_inv_smul₀ hp.ne']]
      ring
    _ = ∫ y : X, f y := by
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hp.le,
        show Module.finrank ℝ X = 3 by simp [X], smul_eq_mul, ← mul_assoc, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), one_mul]

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {B : ι → H} {W : H}

theorem fixed (hp : ∀ᶠ t in l, 0 < a t)
    (hd : ∀ᶠ t in l, ∀ᵐ x : X, ‖B t x‖^2 = (a t)⁻¹ ^3 * ‖W ((a t)⁻¹ • x)‖^2) :
    ∀ᶠ t in l, ‖B t‖ = ‖W‖ := by
  filter_upwards [hp,hd] with t ht h
  have hh := weighted ht h (fun _ => 1)
  simp only [one_mul,square] at hh
  nlinarith [norm_nonneg (B t),norm_nonneg W]

theorem mass [l.IsCountablyGenerated] (ha : Tendsto a l (𝓝 0))
    (hp : ∀ᶠ t in l, 0 < a t)
    (hd : ∀ᶠ t in l, ∀ᵐ x : X, ‖B t x‖^2 = (a t)⁻¹ ^3 * ‖W ((a t)⁻¹ • x)‖^2)
    (φ : X → ℝ) (hc : Continuous φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    Tendsto (fun t => ∫ x : X, φ x * ‖B t x‖^2) l (𝓝 (φ 0 * ‖W‖^2)) := by
  have hi : Integrable (fun y : X => ‖W y‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp W).aestronglyMeasurable).mp (Lp.memLp W)
  have hm (t : ι) : AEStronglyMeasurable (fun y : X => φ (a t • y) * ‖W y‖^2) volume :=
    (show Continuous (fun y : X => φ (a t • y)) by fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  have hb (t : ι) (y : X) : ‖φ (a t • y) * ‖W y‖^2‖ ≤ C * ‖W y‖^2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖W y‖)]
    exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)
  have hl (y : X) : Tendsto (fun t => φ (a t • y) * ‖W y‖^2) l (𝓝 (φ 0 * ‖W y‖^2)) := by
    have hy : Tendsto (fun t => a t • y) l (𝓝 (0:X)) := by
      simpa only [zero_smul] using ha.smul (tendsto_const_nhds (x := y))
    exact (hc.continuousAt.tendsto.comp hy).mul_const _
  have hv := tendsto_integral_filter_of_dominated_convergence
    (F := fun t y => φ (a t • y) * ‖W y‖^2) (f := fun y => φ 0 * ‖W y‖^2)
    (fun y => C * ‖W y‖^2) (Eventually.of_forall hm)
    (Eventually.of_forall fun t => Eventually.of_forall (hb t)) (hi.const_mul C)
    (Eventually.of_forall hl)
  rw [integral_const_mul,square] at hv
  refine hv.congr' ?_
  filter_upwards [hp,hd] with t ht h
  exact (weighted ht h φ).symm

#print axioms square
#print axioms weighted
#print axioms fixed
#print axioms mass
end HBL.V7.Item50.ScalarMass
end

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item50.ScalarWeak
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev E := ℂ
abbrev H := MeasureTheory.Lp E 2 (volume : Measure X)

def mask (n : ℕ) (x : X) := min 1 ((n:ℝ)*‖x‖)

theorem mask_range (n : ℕ) (x : X) : 0 ≤ mask n x ∧ mask n x ≤ 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem mask_cont (n : ℕ) : Continuous (mask n) :=
  continuous_const.min (continuous_const.mul continuous_norm)

theorem integrable_sq (g : H) : Integrable (fun x => ‖g x‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜:=ℝ) g g

theorem mass (g : H) : (∫ x : X, ‖g x‖^2) = ‖g‖^2 := by
  have h := real_inner_self_eq_norm_sq g
  rw [L2.inner_def] at h
  simpa only [real_inner_self_eq_norm_sq] using h

theorem tested (g : H) {φ : X → ℝ} (hc : Continuous φ)
    (hp : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) : Integrable (fun x => φ x * ‖g x‖^2) := by
  refine (integrable_sq g).mono'
    (hc.aestronglyMeasurable.mul (integrable_sq g).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (hp x).1 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (hp x).2

theorem vanish (g : H) :
    Tendsto (fun n : ℕ => ∫ x : X, (1-mask n x)*‖g x‖^2) atTop (𝓝 0) := by
  have ha : ∀ n : ℕ, Integrable (fun x => (1-mask n x)*‖g x‖^2) := fun n =>
    tested g (continuous_const.sub (mask_cont n)) (fun x => by
      obtain ⟨h1,h2⟩ := mask_range n x
      exact ⟨sub_nonneg.mpr h2, sub_le_self _ h1⟩)
  have h0 : (∫ _ : X, (0:ℝ)) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (ha n).aestronglyMeasurable)
    (integrable_sq g) ?_ ?_
  · intro n
    filter_upwards with x
    obtain ⟨h1,h2⟩ := mask_range n x
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ h1)
  · filter_upwards [Measure.ae_ne (volume : Measure X) 0] with x hx
    apply tendsto_const_nhds.congr'
    have hp := norm_pos_iff.mpr hx
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1/‖x‖))] with n hn
    simp [mask,min_eq_left ((div_le_iff₀ hp).mp hn)]

theorem young (a b δ p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    2*δ*(a*b) ≤ δ^2*(a^2 + b^2) + ((1-p)*a^2 + p*b^2) := by
  have hleft := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (a-δ*b))
  have hright := mul_nonneg h0 (sq_nonneg (b-δ*a))
  have h₁ := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (δ*a))
  have h₂ := mul_nonneg h0 (sq_nonneg (δ*b))
  linarith only [hleft,hright,h₁,h₂]

theorem estimate (g u : H) {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    2*δ*|inner ℝ g u| ≤ δ^2*(‖g‖^2 + ‖u‖^2) +
      ((∫ x : X, (1-mask n x)*‖g x‖^2) + (∫ x : X, mask n x*‖u x‖^2)) := by
  have h₀ : Integrable (fun x => (1-mask n x)*‖g x‖^2) := tested g (continuous_const.sub (mask_cont n)) (fun x =>
    ⟨sub_nonneg.mpr (mask_range n x).2, sub_le_self _ (mask_range n x).1⟩)
  have h₁ := tested u (mask_cont n) (mask_range n)
  have hi := L2.integrable_inner (𝕜:=ℝ) g u
  have hg := integrable_sq g
  have hu := integrable_sq u
  rw [← mass g, ← mass u, L2.inner_def, ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity :
    0 ≤ 2*δ)).trans ?_
  have hsum : Integrable (fun x => δ^2*(‖g x‖^2 + ‖u x‖^2)) :=
    (hg.add hu).const_mul (δ^2)
  have hrest : Integrable (fun x => (1-mask n x)*‖g x‖^2 + mask n x*‖u x‖^2) :=
    h₀.add h₁
  rw [← integral_const_mul, ← integral_add hg hu, ← integral_const_mul,
    ← integral_add h₀ h₁, ← integral_add hsum hrest]
  have hde : Integrable (fun x => 2*δ*‖inner ℝ (g x) (u x)‖) := hi.norm.const_mul (2*δ)
  refine integral_mono hde (show Integrable (fun x => δ^2*(‖g x‖^2 + ‖u x‖^2) +
    ((1-mask n x)*‖g x‖^2 + mask n x*‖u x‖^2)) from hsum.add hrest) ?_
  intro x
  exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) (g x) (u x))
    (by positivity : 0 ≤ 2*δ)).trans
      (young _ _ _ _ (mask_range n x).1 (mask_range n x).2)

theorem weak {ι : Type*} {l : Filter ι} {B : ι → H} {M : ℝ}
    (hb : ∀ᶠ t in l, ‖B t‖ ≤ M)
    (h : ∀ φ : X → ℝ, Continuous φ → (∀ x, |φ x| ≤ 1) → φ 0 = 0 →
      Tendsto (fun t => ∫ x : X, φ x * ‖B t x‖^2) l (𝓝 0)) :
    ∀ g : H, Tendsto (fun t => inner ℝ g (B t)) l (𝓝 0) := by
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε / (‖g‖^2 + M^2 + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hq : δ * (‖g‖^2 + M^2 + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨n,hn⟩ := ((vanish g).eventually (gt_mem_nhds
    (show (0:ℝ) < δ^2 by positivity))).exists
  have hu := h (mask n) (mask_cont n) (fun x => by
    rw [abs_of_nonneg (mask_range n x).1]
    exact (mask_range n x).2) (by simp [mask])
  filter_upwards [hb,hu.eventually (gt_mem_nhds
    (show (0:ℝ) < δ^2 by positivity))] with t ht hbt
  rw [Real.dist_eq,sub_zero]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*δ)
  refine lt_of_le_of_lt (estimate g (B t) hd n) ?_
  have hn' : (∫ x : X, (1-mask n x)*‖g x‖^2) < δ^2 := hn
  have hb' : (∫ x : X, mask n x*‖B t x‖^2) < δ^2 := hbt
  have hm := pow_le_pow_left₀ (norm_nonneg _) ht 2
  calc
    _ < δ^2*(‖g‖^2 + M^2) + (δ^2 + δ^2) := add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) (sq_nonneg _)) (add_lt_add hn' hb')
    _ ≤ 2*δ*ε := by
      rw [← hq]
      nlinarith only [mul_nonneg (sq_nonneg δ) (add_nonneg (sq_nonneg ‖g‖) (sq_nonneg M))]

#print axioms mask_range
#print axioms mask_cont
#print axioms integrable_sq
#print axioms mass
#print axioms tested
#print axioms vanish
#print axioms young
#print axioms estimate
#print axioms weak
end HBL.V7.Item50.ScalarWeak
end

noncomputable section
open Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50.ScalarEnergy
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev E := ℂ
abbrev H := Lp E 2 (volume : Measure X)

variable {ι : Type*} {l : Filter ι} {B R : ι → H} {W g : H}

theorem pairing {M : ℝ} (hb : ∀ᶠ t in l, ‖B t‖ ≤ M)
    (hw : ∀ z : H, Tendsto (fun t => ⟪z,B t⟫) l (𝓝 0))
    (hr : Tendsto R l (𝓝 g)) :
    Tendsto (fun t => ⟪R t,B t⟫) l (𝓝 0) := by
  have he : Tendsto (fun t => ⟪R t-g,B t⟫) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu : Tendsto (fun t => ‖R t-g‖ * M) l (𝓝 0) := by
      simpa using (hr.sub_const g).norm.mul_const M
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
    filter_upwards [hb] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  simpa only [inner_sub_left,sub_add_cancel,zero_add] using he.add (hw g)

theorem no_limit [l.NeBot] (hW : W ≠ 0)
    (hb : ∀ᶠ t in l, ‖B t‖ = ‖W‖)
    (hw : ∀ z : H, Tendsto (fun t => ⟪z,B t⟫) l (𝓝 0))
    (hr : Tendsto R l (𝓝 g)) :
    ∀ v : H, ¬ Tendsto (fun t => B t + R t) l (𝓝 v) := by
  intro v hv
  have hu : Tendsto B l (𝓝 (v-g)) := by simpa using hv.sub hr
  have ht : Tendsto (fun t => ⟪v-g,B t⟫) l (𝓝 ⟪v-g,v-g⟫) :=
    tendsto_const_nhds.inner hu
  have h := inner_self_eq_zero.mp (tendsto_nhds_unique ht (hw _))
  have hn : Tendsto (fun t => ‖B t‖) l (𝓝 ‖W‖) := tendsto_const_nhds.congr' (hb.mono fun _ h => h.symm)
  exact hW (norm_eq_zero.mp ((tendsto_nhds_unique hn hu.norm).trans (by rw [h,norm_zero])))

variable {φ : X → ℝ} {C : ℝ}

theorem weight (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C) (z : H) :
    MemLp (fun x => φ x • z x) 2 (volume : Measure X) := by
  apply (Lp.memLp z).of_le_mul (c := C)
    (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z))
  filter_upwards with x
  change ‖φ x • z x‖ ≤ C * ‖z x‖
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def mult (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C) (z : H) : H :=
  (weight hc hC z).toLp _

theorem mult_cont (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C)
    (hr : Tendsto R l (𝓝 g)) : Tendsto (fun t => mult hc hC (R t)) l (𝓝 (mult hc hC g)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu : Tendsto (fun t => C * ‖R t-g‖) l (𝓝 0) := by
    simpa using (hr.sub_const g).norm.const_mul C
  apply squeeze_zero (fun _ => norm_nonneg _) _ hu
  intro t
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (mult hc hC (R t)) (mult hc hC g),
    (weight hc hC (R t)).coeFn_toLp,(weight hc hC g).coeFn_toLp,Lp.coeFn_sub (R t) g]
    with x h u v d
  rw [h,Pi.sub_apply,d,Pi.sub_apply]
  unfold mult
  rw [u,v,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem integral_eq (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C) (z y : H) :
    ⟪mult hc hC z,y⟫ = ∫ x, φ x * ⟪z x,y x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(weight hc hC z).coeFn_toLp] with x hx
  unfold mult
  rw [hx,real_inner_smul_left]

theorem diag (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C) (z : H) :
    ⟪mult hc hC z,z⟫ = ∫ x, φ x * ‖z x‖^2 := by
  simp_rw [integral_eq hc hC,real_inner_self_eq_norm_sq]

theorem expand (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C) (y z : H) :
    (∫ x, φ x * ‖(y+z : H) x‖^2) =
    (∫ x, φ x * ‖y x‖^2) + 2 * ⟪mult hc hC z,y⟫ + ⟪mult hc hC z,z⟫ := by
  have hm : mult hc hC (y+z) = mult hc hC y + mult hc hC z := by
    apply Lp.ext
    filter_upwards [(weight hc hC (y+z)).coeFn_toLp,(weight hc hC y).coeFn_toLp,
      (weight hc hC z).coeFn_toLp,Lp.coeFn_add (mult hc hC y) (mult hc hC z),
      Lp.coeFn_add y z] with x h u v d e
    rw [d,Pi.add_apply]
    unfold mult
    rw [h,u,v,e,Pi.add_apply,smul_add]
  have hs : ⟪mult hc hC y,z⟫ = ⟪mult hc hC z,y⟫ := by
    rw [integral_eq,integral_eq]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg (φ x * ·) (real_inner_comm _ _))
  rw [← diag hc hC,← diag hc hC,hm,inner_add_left,inner_add_right,inner_add_right,hs]
  ring

theorem measure_limit (hb : ∀ᶠ t in l, ‖B t‖ = ‖W‖)
    (hw : ∀ z : H, Tendsto (fun t => ⟪z,B t⟫) l (𝓝 0))
    (hr : Tendsto R l (𝓝 g)) (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C)
    (hm : Tendsto (fun t => ∫ x, φ x * ‖B t x‖^2) l (𝓝 (φ 0 * ‖W‖^2))) :
    Tendsto (fun t => ∫ x, φ x * ‖(B t+R t : H) x‖^2) l
      (𝓝 (φ 0 * ‖W‖^2 + ∫ x, φ x * ‖g x‖^2)) := by
  have h := mult_cont hc hC hr
  have hq : Tendsto (fun t => ⟪mult hc hC (R t),R t⟫) l (𝓝 ⟪mult hc hC g,g⟫) :=
    h.inner hr
  have hp := pairing (hb.mono fun _ h => h.le) hw h
  simp_rw [expand hc hC]
  simpa only [mul_zero,add_zero,diag hc hC] using (hm.add (hp.const_mul 2)).add hq

#print axioms pairing
#print axioms no_limit
#print axioms weight
#print axioms mult_cont
#print axioms integral_eq
#print axioms diag
#print axioms expand
#print axioms measure_limit
end HBL.V7.Item50.ScalarEnergy
end

/-! A common scaling and phase for the bubble and the persistent
Laplacian defect. They preserve the real scalar product. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace HBL.V7.Item50.Moving
open Item50Terminal Item14

def Dilates (a θ : ℝ) (f b : H2) : Prop :=
  ∀ᵐ x : X, b x = phase θ * (Real.sqrt a⁻¹ : ℂ) * (a⁻¹ : ℝ) * f (a⁻¹ • x)

variable {a θ : ℝ} {f g b c : H2}

theorem exists_dilate (ha : 0 < a) (θ : ℝ) (f : H2) :
    ∃ b, Dilates a θ f b := by
  let k := a⁻¹
  have hk : 0 < k := inv_pos.mpr ha
  have hm : StronglyMeasurable (fun y : X => f (k • y)) :=
    (Lp.stronglyMeasurable f).comp_measurable
      (show Measurable (fun y : X => k • y) by fun_prop)
  have he : MemLp (fun y : X => f (k • y)) 2 (volume : Measure X) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    exact (ScalarWeak.integrable_sq f).comp_smul hk.ne'
  let z := phase θ * (Real.sqrt k : ℂ) * (k : ℂ)
  exact ⟨(he.const_mul z).toLp _,(he.const_mul z).coeFn_toLp⟩

theorem Dilates.density (hd : Dilates a θ f b) (ha : 0 < a) :
    ∀ᵐ x : X, ‖b x‖^2 = a⁻¹ ^3 * ‖f (a⁻¹ • x)‖^2 := by
  filter_upwards [hd] with x hx
  rw [hx]
  simp only [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (inv_pos.mpr ha),mul_pow,
    Real.sq_sqrt (inv_pos.mpr ha).le]
  ring

theorem Dilates.norm_eq (hd : Dilates a θ f b) (ha : 0 < a) : ‖b‖ = ‖f‖ := by
  have h := ScalarMass.weighted ha (hd.density ha) (fun _ => 1)
  simp only [one_mul,ScalarMass.square] at h
  exact (sq_eq_sq₀ (norm_nonneg b) (norm_nonneg f)).mp h

theorem Dilates.sum (h1 : Dilates a θ f b) (h2 : Dilates a θ g c) (ha : 0 < a) :
    Dilates a θ (f+g) (b+c) := by
  have hs : ∀ᵐ x : X, (f+g : H2) (a⁻¹ • x) = f (a⁻¹ • x) + g (a⁻¹ • x) := by
    apply ae_of_ae_map (f := fun x : X => a⁻¹ • x)
      (p := fun y => (f+g : H2) y = f y + g y) (by fun_prop)
    rw [Measure.map_addHaar_smul volume (inv_ne_zero ha.ne')]
    exact Measure.ae_smul_measure (Lp.coeFn_add f g) _
  filter_upwards [h1,h2,hs,Lp.coeFn_add b c] with x h₁ h₂ he hz
  rw [hz,Pi.add_apply,h₁,h₂,he,mul_add]

theorem Dilates.pair (h1 : Dilates a θ f b) (h2 : Dilates a θ g c) (ha : 0 < a) :
    ⟪b,c⟫ = ⟪f,g⟫ := by
  have hn := congrArg (fun x : ℝ => x^2) ((h1.sum h2 ha).norm_eq ha)
  simp only [norm_add_sq_real,h1.norm_eq ha,h2.norm_eq ha] at hn
  linarith

def groundL : H2 := ground_lap_mem.toLp _

theorem core_scaled {T t ν γ : ℝ} (hν : 1 < ν) (ht : t < T)
    (hc : Lap (Core T ν γ t) c) :
    Dilates (lengthScale T ν t) (γ*Real.log (T-t)) groundL
      (lengthScale T ν t • c) := by
  let k := freq T ν t
  obtain ⟨ha,he⟩ := scale_formula hν ht
  have hk : 0 < k := by dsimp only [k]; rw [he]; exact inv_pos.mpr ha
  have hs : ∀ᵐ y : X, groundL (k • y) =
      Laplacian.laplacian Item50Bubble.ground (k • y) := by
    apply ae_of_ae_map (f := fun x : X => k • x)
      (p := fun y => groundL y = Laplacian.laplacian Item50Bubble.ground y) (by fun_prop)
    rw [Measure.map_addHaar_smul volume hk.ne']
    exact Measure.ae_smul_measure ground_lap_mem.coeFn_toLp _
  unfold Dilates
  rw [← he]
  filter_upwards [hc,hs,Lp.coeFn_smul (lengthScale T ν t) c] with x h1 h2 h3
  rw [h3,Pi.smul_apply,Complex.real_smul,h1]
  unfold Core
  rw [wave_lap_scale Item50Bubble.ground Item14.ground_smooth]
  dsimp only [k] at h2
  rw [h2,he]
  push_cast
  have hne : (lengthScale T ν t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp

#print axioms exists_dilate
#print axioms Dilates.density
#print axioms Dilates.norm_eq
#print axioms Dilates.sum
#print axioms Dilates.pair
#print axioms core_scaled
end HBL.V7.Item50.Moving
end

/-! Limits for a moving defect and a fixed terminal field. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50.Moving
open Item50Energy (X)
open Item50Terminal

variable {T ν γ : ℝ} {A h : H2} {D R C Z : ℝ → H2}

def Packet (T ν γ : ℝ) (A : H2) (D : ℝ → H2) : Prop :=
  ∀ᶠ t in 𝓝[<] T, Dilates (lengthScale T ν t) (γ*Real.log (T-t)) A (D t)

theorem length_zero (T : ℝ) (hν : 1 < ν) :
    Tendsto (lengthScale T ν) (𝓝[<] T) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hi
  exact hl.rpow_const_nhds_zero (by linarith : 0 < 1/2+ν)

theorem positive (T : ℝ) (hν : 1 < ν) : ∀ᶠ t in 𝓝[<] T, 0 < lengthScale T ν t := by
  filter_upwards [self_mem_nhdsWithin] with t ht using (scale_formula hν ht).1

theorem has_packet (T : ℝ) (hν : 1 < ν) (γ : ℝ) (A : H2) :
    ∃ D, Packet T ν γ A D := by
  have h : ∀ t : ℝ, ∃ b : H2, t < T →
      Dilates (lengthScale T ν t) (γ*Real.log (T-t)) A b := by
    intro t
    by_cases ht : t < T
    · obtain ⟨b,hb⟩ := exists_dilate (scale_formula hν ht).1 (γ*Real.log (T-t)) A
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun he => (ht he).elim⟩
  choose D hD using h
  refine ⟨D,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht using hD t ht

theorem Packet.norm (hd : Packet T ν γ A D) (hν : 1 < ν) :
    ∀ᶠ t in 𝓝[<] T, ‖D t‖ = ‖A‖ := by
  filter_upwards [hd,positive T hν] with t h he using h.norm_eq he

theorem Packet.mass (hd : Packet T ν γ A D) (hν : 1 < ν)
    (φ : X → ℝ) (hc : Continuous φ) (K : ℝ) (hb : ∀ x, |φ x| ≤ K) :
    Tendsto (fun t => ∫ x, φ x * ‖D t x‖^2) (𝓝[<] T) (𝓝 (φ 0 * ‖A‖^2)) := by
  refine ScalarMass.mass (length_zero T hν) (positive T hν) ?_ φ hc K hb
  filter_upwards [hd,positive T hν] with t h he using h.density he

theorem Packet.weak (hd : Packet T ν γ A D) (hν : 1 < ν) :
    ∀ g : H2, Tendsto (fun t => ⟪g,D t⟫) (𝓝[<] T) (𝓝 0) := by
  apply ScalarWeak.weak ((hd.norm hν).mono fun _ h => h.le)
  intro φ hc hC h0
  simpa only [h0,zero_mul] using hd.mass hν φ hc 1 hC

theorem Packet.residue (hd : Packet T ν γ A D) (hν : 1 < ν)
    (hr : Tendsto (fun t => R t - D t) (𝓝[<] T) (𝓝 h)) :
    (∀ φ : X → ℝ, Continuous φ → ∀ K : ℝ, (∀ x, |φ x| ≤ K) →
      Tendsto (fun t => ∫ x, φ x * ‖R t x‖^2) (𝓝[<] T)
        (𝓝 (φ 0 * ‖A‖^2 + ∫ x, φ x * ‖h x‖^2))) ∧
    (A ≠ 0 → ∀ z : H2, ¬ Tendsto R (𝓝[<] T) (𝓝 z)) := by
  constructor
  · intro φ hc K hb
    simpa only [add_sub_cancel] using ScalarEnergy.measure_limit
      (hd.norm hν) (hd.weak hν) hr hc hb (hd.mass hν φ hc K hb)
  intro hn
  simpa only [add_sub_cancel] using ScalarEnergy.no_limit hn (hd.norm hν) (hd.weak hν) hr

theorem Packet.squares (hd : Packet T ν γ A D) (hν : 1 < ν)
    (hr : Tendsto (fun t => R t - D t) (𝓝[<] T) (𝓝 h)) :
    Tendsto (fun t => ‖R t‖^2) (𝓝[<] T) (𝓝 (‖A‖^2 + ‖h‖^2)) := by
  have hi := (hd.residue hν hr).1 (fun _ => 1) continuous_const 1 (fun _ => by norm_num)
  simpa only [one_mul,ScalarMass.square] using hi

theorem Packet.inner_limit (hd : Packet T ν γ A D) (hν : 1 < ν)
    (hr : Tendsto (fun t => R t - D t) (𝓝[<] T) (𝓝 h))
    (hc : Packet T ν γ groundL C) :
    Tendsto (fun t => ⟪R t,C t⟫) (𝓝[<] T) (𝓝 ⟪A,groundL⟫) := by
  have hx := ScalarEnergy.pairing ((hc.norm hν).mono fun _ h => h.le) (hc.weak hν) hr
  have hw := hx.add_const ⟪A,groundL⟫
  rw [zero_add] at hw
  refine hw.congr' ?_
  filter_upwards [hd,hc,positive T hν] with t h1 h2 ht
  rw [← h1.pair h2 ht,inner_sub_left,sub_add_cancel]

#print axioms length_zero
#print axioms positive
#print axioms has_packet
#print axioms Packet.norm
#print axioms Packet.mass
#print axioms Packet.weak
#print axioms Packet.residue
#print axioms Packet.squares
#print axioms Packet.inner_limit
end HBL.V7.Item50.Moving
end

/-! A scalar observable requiring only a scaled error. Strong convergence
of the unscaled Laplacian is absent, even in the absolute error formula. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50.Moving
open Item50Terminal
variable {T ν γ : ℝ} {A h : H2} {D Z C : ℝ → H2}

def CoreLap (T ν γ : ℝ) (C : ℝ → H2) :=
  ∀ᶠ t in 𝓝[<] T, Lap (Core T ν γ t) (C t)

theorem CoreLap.moving (hc : CoreLap T ν γ C) (hν : 1 < ν) :
    Packet T ν γ groundL (fun t => lengthScale T ν t • C t) := by
  filter_upwards [hc,self_mem_nhdsWithin] with t h ht using core_scaled hν ht h

theorem CoreLap.exact_scale (hc : CoreLap T ν γ C) (hν : 1 < ν) :
    ∀ᶠ t in 𝓝[<] T, lengthScale T ν t * ‖C t‖ = lapConstant := by
  filter_upwards [(hc.moving hν).norm hν,positive T hν] with t h ht
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  exact h

theorem scale_limit (hc : CoreLap T ν γ C) (hν : 1 < ν)
    (hs : Tendsto (fun t => lengthScale T ν t * ‖Z t-C t‖) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t => lengthScale T ν t * ‖Z t‖) (𝓝[<] T) (𝓝 lapConstant) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
  filter_upwards [hc.exact_scale hν,positive T hν] with t he hp
  rw [← he,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hp.le

theorem sharp_rate (hc : CoreLap T ν γ C) (hν : 1 < ν)
    (hs : Tendsto (fun t => lengthScale T ν t * ‖Z t-C t‖) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t => (T-t)^(1/2+ν)*‖Z t‖) (𝓝[<] T) (𝓝 (3*Real.sqrt 5*Real.pi/8)) ∧
    Tendsto (fun t => ‖Z t‖) (𝓝[<] T) atTop := by
  have hx := scale_limit hc hν hs
  refine ⟨?_,?_⟩
  · rw [← lapConstant_exact]
    exact hx
  have hp : Tendsto (lengthScale T ν) (𝓝[<] T) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨length_zero T hν,positive T hν⟩
  have inv := tendsto_inv_nhdsGT_zero.comp hp
  refine tendsto_atTop.2 fun b => ?_
  have he := half_lt_self lapConstant_pos
  filter_upwards [positive T hν,hx.eventually (lt_mem_nhds he),
    (inv.atTop_mul_const (half_pos lapConstant_pos)).eventually (eventually_ge_atTop b)]
    with t ht h1 h2
  change lapConstant/2 < lengthScale T ν t * ‖Z t‖ at h1
  change b ≤ (lengthScale T ν t)⁻¹ * (lapConstant/2) at h2
  exact h2.trans ((inv_mul_le_iff₀ ht).mpr h1.le)

theorem Packet.scaled_small (hd : Packet T ν γ A D) (hν : 1 < ν)
    (hr : Tendsto (fun t => Z t - C t - D t) (𝓝[<] T) (𝓝 h)) :
    Tendsto (fun t => lengthScale T ν t * ‖Z t-C t‖) (𝓝[<] T) (𝓝 0) := by
  have hs := (hd.squares (R := fun t => Z t-C t) hν hr).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  simpa only [zero_mul] using (length_zero T hν).mul hs

theorem polarization (r : ℝ) (z c : H2) (hb : r*‖c‖ = lapConstant) :
    (‖z‖-‖c‖)*(r*‖z‖+lapConstant) =
      2*⟪z-c,r • c⟫ + r*‖z-c‖^2 := by
  rw [← hb,real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq,
    norm_sub_sq_real]
  ring

theorem Packet.absolute (hd : Packet T ν γ A D) (hν : 1 < ν)
    (hr : Tendsto (fun t => Z t-C t-D t) (𝓝[<] T) (𝓝 h))
    (hc : CoreLap T ν γ C) :
    Tendsto (fun t => ‖Z t‖-freq T ν t * lapConstant) (𝓝[<] T)
      (𝓝 (⟪A,groundL⟫/lapConstant)) := by
  have hi := hd.inner_limit (R := fun t => Z t-C t) hν hr (hc.moving hν)
  have hs := (length_zero T hν).mul (hd.squares (R := fun t => Z t-C t) hν hr)
  have hn := (hi.const_mul 2).add hs
  have hq := (scale_limit hc hν (hd.scaled_small hν hr)).add_const lapConstant
  have hl := hn.div hq (ne_of_gt (add_pos lapConstant_pos lapConstant_pos))
  rw [zero_mul,add_zero,← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hl
  refine hl.congr' ?_
  filter_upwards [hc,hc.exact_scale hν,positive T hν,self_mem_nhdsWithin] with t h1 he hp ht
  change (2*⟪Z t-C t,lengthScale T ν t • C t⟫+lengthScale T ν t*‖Z t-C t‖^2) /
    (lengthScale T ν t * ‖Z t‖ + lapConstant) = _
  rw [← core_lap_exact hν ht h1,← polarization _ _ _ he]
  exact mul_div_cancel_right₀ _ (ne_of_gt
    (add_pos_of_nonneg_of_pos (mul_nonneg hp.le (norm_nonneg _)) lapConstant_pos))

#print axioms CoreLap.moving
#print axioms CoreLap.exact_scale
#print axioms scale_limit
#print axioms sharp_rate
#print axioms Packet.scaled_small
#print axioms polarization
#print axioms Packet.absolute
end HBL.V7.Item50.Moving
end

/-! Two different limiting measures on the same path. The field may
be an approximation. No premise of the old Along type is used. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50.Moving
open Item50Energy (X H)
open Item50Terminal AtOrigin

structure Trace (T ν γ : ℝ) (u : Item14.Flow) (g : H) (h A : H2)
    (U B : ℝ → H) (Z C D : ℝ → H2) : Prop where
  actual : ∀ t ∈ Ico 0 T, Pair (u t) (U t) (Z t)
  core : ∀ t ∈ Ico 0 T, Pair (Core T ν γ t) (B t) (C t)
  mass : Packet T ν γ A D
  gradient : Tendsto (fun t => U t - B t) (𝓝[<] T) (𝓝 g)
  corrected : Tendsto (fun t => Z t - C t - D t) (𝓝[<] T) (𝓝 h)

variable {T ν γ : ℝ} {u : Item14.Flow} {g : H} {h A : H2}
  {U B : ℝ → H} {Z C D : ℝ → H2}

theorem Trace.observables (hT : 0 < T) (hν : 1 < ν)
    (tr : Trace T ν γ u g h A U B Z C D) :
    (∀ t ∈ Ico 0 T, Pair (u t - Core T ν γ t) (U t-B t) (Z t-C t)) ∧
    Tendsto (fun t => (T-t)^(1/2+ν)*‖Z t‖) (𝓝[<] T) (𝓝 (3*Real.sqrt 5*Real.pi/8)) ∧
    Tendsto (fun t => ‖Z t‖) (𝓝[<] T) atTop ∧
    Tendsto (fun t => ‖Z t‖ - freq T ν t * lapConstant) (𝓝[<] T)
      (𝓝 (⟪A,groundL⟫ / lapConstant)) ∧
    (A ≠ 0 → ∀ z : H2, ¬ Tendsto (fun t => Z t-C t) (𝓝[<] T) (𝓝 z)) ∧
    (∀ v : H, ¬ Tendsto U (𝓝[<] T) (𝓝 v)) ∧
    ∃ W : H, W ≠ 0 ∧ Gradient Item50Bubble.ground W ∧
      ∀ φ : X → ℝ, Continuous φ → ∀ K : ℝ, (∀ y, |φ y| ≤ K) →
        Tendsto (fun t => ∫ y, φ y * ‖U t y‖^2) (𝓝[<] T)
          (𝓝 (φ 0 * ‖W‖^2 + ∫ y, φ y * ‖g y‖^2)) ∧
        Tendsto (fun t => ∫ y, φ y * ‖(Z t-C t : H2) y‖^2) (𝓝[<] T)
          (𝓝 (φ 0 * ‖A‖^2 + ∫ y, φ y * ‖h y‖^2)) := by
  have c : CoreLap T ν γ C := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using
      (tr.core t ⟨ht.1.le,ht.2⟩).snd
  obtain ⟨r₁,r₂⟩ := sharp_rate c hν (tr.mass.scaled_small hν tr.corrected)
  obtain ⟨μ₂,n₂⟩ := tr.mass.residue (R := fun t => Z t-C t) hν tr.corrected
  obtain ⟨W,hwn,hwg⟩ := Item50Bubble.profile.2
  have hterm := terminal (γ := γ) hT hν _ Item50Bubble.profile.1 W hwn hwg B
    (fun t => U t-B t) g (fun t ht => (tr.core t ht).fst) tr.gradient
  simp only [add_sub_cancel] at hterm
  exact ⟨fun t ht => (tr.actual t ht).sub (tr.core t ht),r₁,r₂,
    tr.mass.absolute hν tr.corrected c,n₂,hterm.2.1,W,hwn,hwg,
    fun φ hc K hk => ⟨hterm.2.2 φ hc K hk,μ₂ φ hc K hk⟩⟩

theorem Trace.orthogonal (hT : 0 < T) (hν : 1 < ν)
    (tr : Trace T ν γ u g h A U B Z C D) (ho : ⟪A,groundL⟫ = 0) :
    Tendsto (fun t => ‖Z t‖-freq T ν t*(3*Real.sqrt 5*Real.pi/8)) (𝓝[<] T) (𝓝 0) := by
  have h0 := (tr.observables hT hν).2.2.2.1
  simpa only [ho,zero_div,lapConstant_exact] using h0

/-- Every fixed nonzero profile gives a genuine nonconvergent scalar
L² family. This construction makes no assertion about solving the PDE. -/
theorem moving_example (hν : 1 < ν) (T γ : ℝ) (h A : H2) (ha : A ≠ 0) :
    ∃ D : ℝ → H2, Packet T ν γ A D ∧
      Tendsto (fun t => ‖D t + h‖^2) (𝓝[<] T) (𝓝 (‖A‖^2 + ‖h‖^2)) ∧
      ∀ z, ¬ Tendsto (fun t => D t+h) (𝓝[<] T) (𝓝 z) := by
  obtain ⟨D,hd⟩ := has_packet T hν γ A
  have hr : Tendsto (fun t => D t+h-D t) (𝓝[<] T) (𝓝 h) := by
    simp only [add_sub_cancel_left]
    exact tendsto_const_nhds
  exact ⟨D,hd,hd.squares (R := fun t => D t+h) hν hr,
    (hd.residue (R := fun t => D t+h) hν hr).2 ha⟩

#print axioms Trace.observables
#print axioms Trace.orthogonal
#print axioms moving_example
end HBL.V7.Item50.Moving
end

/-! The zero-trace alternative. The assumptions below are the local
mass and flux estimates, before the choice of testing radius. We work
on integrable tails so the real integral represents an actual tail. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.TailTest
variable {F : ℝ → ℝ}

def scaledTail (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * ∫ σ in Ioi s, F σ

/-- M is the cut-off L² norm, G bounds the gradient on the exterior
annulus until terminal time, d bounds the error in the core lower bound.
The same constants work at every radius. -/
def MassFlux (F : ℝ → ℝ) : Prop :=
  (∀ᶠ s in atTop, IntegrableOn F (Ioi s)) ∧
  ∃ (L τ d : ℝ → ℝ) (M G : ℝ → ℝ → ℝ) (ν c C : ℝ),
    0 < c ∧ 0 < C ∧ Tendsto d atTop (𝓝 0) ∧
    (∀ A : ℝ, 0 < A → Tendsto (fun s => G s (A*s*L s)) atTop (𝓝 0)) ∧
    ∀ᶠ s in atTop, 0 < L s ∧ τ s = 2*ν*s*(L s)^2 ∧
      ∀ r ≥ L s, L s * (c - d s) ≤ M s r ∧
        M s r ≤ C * τ s / r * G s r + C * r * ∫ σ in Ioi s, F σ

theorem MassFlux.radius (h : MassFlux F) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A : ℝ, 0 < A →
      ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ᶠ s in atTop, c ≤ err s + C * A * scaledTail F s := by
  obtain ⟨L,τ,d,M,G,ν,c,C,hc,hC,hd,hG,hm⟩ := h.2
  refine ⟨c,C,hc,hC,?_⟩
  intro A hA
  let k := C * (2*ν) / A
  refine ⟨fun s => k * G s (A*s*L s) + d s,?_,?_⟩
  · simpa only [mul_zero, zero_add] using (((hG A hA).const_mul k).add hd)
  filter_upwards [hm, eventually_ge_atTop (1/A), eventually_gt_atTop (0:ℝ)]
    with s hs ha hs'
  obtain ⟨hL,ht,hr⟩ := hs
  have hR : L s ≤ A*s*L s :=
    le_mul_of_one_le_left hL.le ((div_le_iff₀' hA).mp ha)
  obtain ⟨lo,hi⟩ := hr (A*s*L s) hR
  have hb : L s * (c - d s) ≤
      L s * (k * G s (A*s*L s) + C*A*scaledTail F s) := by
    apply (lo.trans hi).trans_eq
    rw [ht]
    unfold k scaledTail
    field_simp
  linarith only [le_of_mul_le_mul_left hb hL]

/-- For each target B, choose the radius coefficient first, then
let s grow. This also rules out bounded subsequences of scaled tails. -/
theorem MassFlux.diverges (h : MassFlux F) : Tendsto (scaledTail F) atTop atTop := by
  obtain ⟨c,C,hc,hC,hr⟩ := h.radius
  refine tendsto_atTop.2 fun b => ?_
  let D := max b 1
  have hD : 0 < D := one_pos.trans_le (le_max_right b 1)
  let A := c / (2*C*D)
  have hA : 0 < A := by unfold A; positivity
  have he : C*A*D = c/2 := by
    unfold A
    field_simp
  obtain ⟨err,hl,hm⟩ := hr A hA
  filter_upwards [hm,hl.eventually (gt_mem_nhds (half_pos hc))] with s h1 h2
  have hs : C*A*D ≤ C*A*scaledTail F s := by linarith only [he,h1,h2]
  exact (le_max_left b 1).trans (le_of_mul_le_mul_left hs (mul_pos hC hA))

theorem weighted_le {s m D : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hi : IntegrableOn F (Ioi s)) (hf : Item49.Bound s m F D) :
    scaledTail F s ≤ (1/m)*(s^(1-m)*D) := by
  have hp : ∀ t > s, ‖F t‖ ≤ 1*D/s^(0:ℝ)*t^((0:ℝ)-m-1) := by
    intro t ht
    exact Item49.kernel_row hs (hs.trans ht) one_pos.le (F t) (F t)
      (by simp) (hf t ht.le)
  have h := (Item49.future (C := 1) (B := D) hs hm F hi.aestronglyMeasurable hp).2
  rw [sub_zero] at h
  calc
    scaledTail F s ≤ s * ‖∫ t in Ioi s, F t‖ :=
      mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact le_abs_self _) hs.le
    _ = s^(1-m) * (s^m * ‖∫ t in Ioi s, F t‖) := by
      rw [← mul_assoc,← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
    _ ≤ s^(1-m) * (1/m*D) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hs _).le
    _ = _ := by ring

theorem excludes_weight (h : MassFlux F) {m : ℝ} {D : ℝ → ℝ} (hm : 1 ≤ m)
    (hTail : Tendsto (fun s => s^(1-m) * D s) atTop (𝓝 0))
    (hBound : ∀ᶠ s in atTop, 0 ≤ D s ∧ Item49.Bound s m F (D s)) : False := by
  have small := hTail.const_mul (1/m)
  rw [mul_zero] at small
  obtain ⟨s,hs,hi,hb,h1,h2⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.1.and (hBound.and ((h.diverges.eventually (eventually_ge_atTop 1)).and
      (small.eventually (gt_mem_nhds one_pos)))))).exists
  exact h2.not_ge (h1.trans (weighted_le hs (one_pos.trans_le hm) hi hb.2))

/-- At the exponent two even a constant nonzero bound is excluded.
This endpoint does not follow by imposing smallness of that bound. -/
theorem excludes_order_two (h : MassFlux F) {D : ℝ}
    (hBound : ∀ᶠ s in atTop, s^2 * ‖F s‖ ≤ D) : False := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp hBound
  obtain ⟨s,hs,hi,hs',hgt⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.1.and ((eventually_ge_atTop S).and
      (h.diverges.eventually (eventually_gt_atTop D))))).exists
  have hF : Item49.Bound s 1 F D := by
    intro t ht
    rw [show (1:ℝ)+1 = 2 by norm_num,Real.rpow_two]
    exact hS t (hs'.trans ht)
  have hb := weighted_le hs one_pos hi hF
  simp only [sub_self, Real.rpow_zero, div_one, one_mul] at hb
  exact hgt.not_ge hb

theorem excludes_exact (h : MassFlux F) (hz : ∀ᶠ s in atTop, F s = 0) : False := by
  apply excludes_order_two h (D := 0)
  filter_upwards [hz] with s hs
  simp only [hs,norm_zero,mul_zero,le_refl]

theorem excludes_power (h : MassFlux F) {N D : ℝ} (hN : 2 ≤ N)
    (hp : ∀ᶠ s in atTop, ‖F s‖ ≤ D * s^(-N)) : False := by
  apply excludes_order_two h (D := D)
  filter_upwards [eventually_ge_atTop (1:ℝ),hp] with s hs hF
  have hpos := one_pos.trans_le hs
  calc
    s^2 * ‖F s‖ ≤ s^N * ‖F s‖ := by
      rw [← Real.rpow_two]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs hN) (norm_nonneg _)
    _ ≤ s^N * (D*s^(-N)) := mul_le_mul_of_nonneg_left hF (Real.rpow_pos_of_pos hpos N).le
    _ = D := by
      rw [mul_left_comm,← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero,mul_one]

#print axioms MassFlux.radius
#print axioms MassFlux.diverges
#print axioms weighted_le
#print axioms excludes_weight
#print axioms excludes_order_two
#print axioms excludes_exact
#print axioms excludes_power
end HBL.V7.Item50.TailTest
end

/-! From a differential inequality for the square of the local mass
norm to the integrated bound, without dividing by a vanishing mass. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.TailTest
variable {s ν : ℝ} {F : ℝ → ℝ}

theorem square_flux {M g : ℝ → ℝ} (hm : Tendsto M atTop (𝓝 0))
    (hi : IntegrableOn g (Ioi s))
    (hd : ∀ t ≥ s, 0 ≤ g t ∧ DifferentiableAt ℝ (fun x => M x ^ 2) t ∧
      |deriv (fun x => M x ^ 2) t| ≤ 2 * M t * g t) :
    M s ≤ ∫ t in Ioi s, g t := by
  have aux (δ : ℝ) (hδ : 0 < δ) : M s - δ ≤ ∫ t in Ioi s, g t := by
    let E : ℝ → ℝ := fun t => M t ^ 2
    let H : ℝ → ℝ := fun t => Real.sqrt (E t + δ^2)
    have hM (t : ℝ) : M t ≤ H t := by
      calc
        _ ≤ |M t| := le_abs_self _
        _ = Real.sqrt (E t) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    have hD (t : ℝ) (ht : s ≤ t) :
        HasDerivAt H (deriv E t / (2 * H t)) t := by
      have hdE : DifferentiableAt ℝ E t := (hd t ht).2.1
      exact (hdE.hasDerivAt.add_const (δ^2)).sqrt
        (show E t + δ^2 ≠ 0 by unfold E; positivity)
    have hDer : ∀ t ∈ Ici s, HasDerivAt H (deriv H t) t :=
      fun t ht => (hD t ht).differentiableAt.hasDerivAt
    have hbound : ∀ᵐ t ∂volume.restrict (Ioi s), ‖deriv H t‖ ≤ g t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : s ≤ t := (show s < t from ht).le
      have hp : 0 < H t := by unfold H E; positivity
      rw [(hD t ht').deriv,Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos two_pos hp)]
      apply (div_le_iff₀ (mul_pos two_pos hp)).mpr
      rw [mul_comm (g t)]
      exact (hd t ht').2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM t) two_pos.le) (hd t ht').1)
    have hint : IntegrableOn (deriv H) (Ioi s) :=
      hi.mono' (stronglyMeasurable_deriv H).aestronglyMeasurable hbound
    have htop : Tendsto H atTop (𝓝 δ) := by
      have hl := ((hm.pow 2).add_const (δ^2)).sqrt
      rw [show (0:ℝ)^2 = 0 by norm_num,zero_add,Real.sqrt_sq hδ.le] at hl
      exact hl
    have hb := norm_integral_le_of_norm_le hi hbound
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hDer hint htop,Real.norm_eq_abs] at hb
    linarith only [(abs_le.mp hb).1,hM s]
  by_contra! h
  have hδ := aux ((M s - ∫ t in Ioi s, g t)/2) (half_pos (sub_pos.mpr h))
  linarith only [h,hδ]

def width (ν s : ℝ) : ℝ := (2*ν*s)^(-Item14.beta ν)

theorem width_sq (hν : 1 < ν) (hs : 0 < s) :
    width ν s ^ 2 = Item36.tau ν s / (2*ν*s) := by
  have hn : 0 < ν := by linarith
  have hp : 0 < 2*ν*s := by positivity
  unfold width Item36.tau Item14.beta
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_sub_one hp.ne']
  congr 1
  push_cast
  field_simp
  ring

theorem instant_deriv (hν : 1 < ν) (hs : 0 < s) :
    HasDerivAt (Patch.instant ν) (width ν s ^ 2) s := by
  have hn : 0 < ν := by linarith
  have hp : 0 < 2*ν*s := by positivity
  have h := (((hasDerivAt_id' s).const_mul (2*ν)).rpow_const
    (p := -(1/(2*ν))) (Or.inl hp.ne')).neg
  rw [width_sq hν hs]
  unfold Patch.instant Item36.tau
  convert h using 1
  rw [Real.rpow_sub_one hp.ne']
  field_simp

theorem width_tail (hν : 1 < ν) (hs : 0 < s) :
    IntegrableOn (fun t => width ν t ^ 2) (Ioi s) ∧
    (∫ t in Ioi s, width ν t ^ 2) = Item36.tau ν s := by
  have hd : ∀ t ∈ Ici s, HasDerivAt (Patch.instant ν) (width ν t ^ 2) t :=
    fun t ht => instant_deriv hν (hs.trans_le ht)
  have hp : ∀ t ∈ Ioi s, 0 ≤ width ν t ^ 2 := fun _ _ => sq_nonneg _
  have hl : Tendsto (Patch.instant ν) atTop (𝓝 0) :=
    (Patch.instant_limit hν).mono_right nhdsWithin_le_nhds
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl,Patch.instant,zero_sub,neg_neg]

/-- In normalized time, the gradient term in the flux inequality
picks up the Jacobian, while the L⁶ forcing term has no weight. -/
def DifferentialFlux (F : ℝ → ℝ) : Prop :=
  (∀ᶠ s in atTop, IntegrableOn F (Ioi s) ∧ ∀ t ≥ s, 0 ≤ F t) ∧
  ∃ (ν c C : ℝ) (d : ℝ → ℝ) (M G : ℝ → ℝ → ℝ),
    1 < ν ∧ 0 < c ∧ 0 < C ∧ Tendsto d atTop (𝓝 0) ∧
    (∀ A : ℝ, 0 < A → Tendsto (fun s => G s (A*s*width ν s)) atTop (𝓝 0)) ∧
    ∀ᶠ s in atTop, ∀ r ≥ width ν s,
      width ν s * (c-d s) ≤ M s r ∧ 0 ≤ G s r ∧
      Tendsto (fun t => M t r) atTop (𝓝 0) ∧
      ∀ t ≥ s, DifferentiableAt ℝ (fun x => M x r ^ 2) t ∧
        |deriv (fun x => M x r ^ 2) t| ≤ 2 * M t r *
          (C/r * G s r * width ν t ^ 2 + C*r * F t)

theorem DifferentialFlux.integrate (h : DifferentialFlux F) : MassFlux F := by
  obtain ⟨ν,c,C,d,M,G,hν,hc,hC,hd,hG,hM⟩ := h.2
  refine ⟨h.1.mono (fun _ hx => hx.1),width ν,Item36.tau ν,d,M,G,ν,c,C,hc,hC,hd,hG,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),h.1,hM] with s hs hF hf
  have hn : 0 < ν := by linarith
  have hL : 0 < width ν s := by unfold width; positivity
  refine ⟨hL,?_,?_⟩
  · rw [width_sq hν hs,mul_div_cancel₀ _ (by positivity : 2*ν*s ≠ 0)]
  intro r hr
  obtain ⟨lo,hg,ht,he⟩ := hf r hr
  refine ⟨lo,?_⟩
  have hr' : 0 < r := hL.trans_le hr
  obtain ⟨hi,hj⟩ := width_tail hν hs
  have hl := hi.const_mul (C/r * G s r)
  have hu := hF.1.const_mul (C*r)
  have hsum : IntegrableOn (fun t => C/r * G s r * width ν t ^ 2 + C*r * F t)
      (Ioi s) := hl.add hu
  have hnonneg (t : ℝ) (ht' : s ≤ t) :
      0 ≤ C/r * G s r * width ν t ^ 2 + C*r * F t := by
    have hpos := hF.2 t ht'
    positivity
  apply (square_flux ht hsum (fun t ht' => ⟨hnonneg t ht',he t ht'⟩)).trans_eq
  rw [integral_add hl hu,integral_const_mul,integral_const_mul,hj]
  ring

theorem DifferentialFlux.diverges (h : DifferentialFlux F) :
    Tendsto (scaledTail F) atTop atTop := h.integrate.diverges

#print axioms square_flux
#print axioms width_sq
#print axioms instant_deriv
#print axioms width_tail
#print axioms DifferentialFlux.integrate
#print axioms DifferentialFlux.diverges
end HBL.V7.Item50.TailTest
end

/-! An exterior bound uniform over all subsequent times. The gradient
bubble is represented by its exact rescaled L² density. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.TailTest
open Item50Mass (X H)
variable {ν a : ℝ} {W B : H}

def outside (W : H) (r : ℝ) : ℝ :=
  ∫ x : X, if r ≤ ‖x‖ then ‖W x‖^2 else 0

theorem outside_int (W : H) (r : ℝ) :
    Integrable (fun x : X => if r ≤ ‖x‖ then ‖W x‖^2 else 0) := by
  have h : MeasurableSet {x : X | r ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  refine ((Item50Weak.integrable_sq W).indicator h).congr (Eventually.of_forall ?_)
  intro x
  change _ = (if r ≤ ‖x‖ then ‖W x‖^2 else 0)
  by_cases hx : r ≤ ‖x‖
  · simp only [Set.indicator_of_mem (show x ∈ {y : X | r ≤ ‖y‖} from hx),ite_eq_left hx]
  · simp only [Set.indicator_of_notMem (show x ∉ {y : X | r ≤ ‖y‖} from hx),ite_eq_right hx]

theorem outside_anti (W : H) : Antitone (outside W) := by
  intro r t h
  apply integral_mono (outside_int W t) (outside_int W r)
  intro x
  by_cases ht : t ≤ ‖x‖
  · simp only [ite_eq_left ht,ite_eq_left (h.trans ht),le_refl]
  · by_cases hr : r ≤ ‖x‖
    · simpa only [ite_eq_right ht,ite_eq_left hr] using sq_nonneg ‖W x‖
    · simp only [ite_eq_right ht,ite_eq_right hr,le_refl]

theorem outside_scale (ha : 0 < a)
    (hd : ∀ᵐ x : X, ‖B x‖^2 = a⁻¹ ^3 * ‖W (a⁻¹ • x)‖^2) (r : ℝ) :
    outside B r = outside W (r/a) := by
  have h := Item50Mass.weighted ha hd (fun x => if r ≤ ‖x‖ then 1 else 0)
  simpa only [outside, ite_mul, one_mul, zero_mul, norm_smul, Real.norm_of_nonneg ha.le,
    div_le_iff₀' ha] using h

theorem outside_zero (W : H) : Tendsto (outside W) atTop (𝓝 0) := by
  have h : (∫ _ : X, (0:ℝ)) = 0 := integral_zero _ _
  rw [← h]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun r : ℝ => fun x : X => if r ≤ ‖x‖ then ‖W x‖^2 else 0)
    (fun x => ‖W x‖^2) (Eventually.of_forall fun r => (outside_int W r).aestronglyMeasurable)
    ?_ (Item50Weak.integrable_sq W) ?_
  · refine Eventually.of_forall fun r => Eventually.of_forall fun x => ?_
    by_cases hx : r ≤ ‖x‖
    · rw [ite_eq_left hx,Real.norm_of_nonneg (sq_nonneg _)]
    · rw [ite_eq_right hx,norm_zero]
      exact sq_nonneg _
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖x‖] with r hr using (ite_eq_right hr.not_ge).symm

def errCap (e : ℝ → ℝ) (s : ℝ) : ℝ := sSup (e '' Ici s)

theorem errCap_zero {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hp : ∀ x, 0 ≤ e x) :
    Tendsto (errCap e) atTop (𝓝 0) ∧
      ∀ᶠ s in atTop, 0 ≤ errCap e s ∧ ∀ t ≥ s, e t ≤ errCap e s := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds one_pos))
  have hb : ∀ᶠ s in atTop, 0 ≤ errCap e s ∧ ∀ t ≥ s, e t ≤ errCap e s := by
    filter_upwards [eventually_ge_atTop r] with s hs
    have hu : BddAbove (e '' Ici s) := by
      refine ⟨1,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact (hr t (hs.trans ht)).le
    have hx : ∀ t ≥ s, e t ≤ errCap e s := fun t ht => le_csSup hu ⟨t,ht,rfl⟩
    exact ⟨(hp s).trans (hx s le_rfl),hx⟩
  refine ⟨tendsto_order.2 ⟨fun _ ha => hb.mono fun _ h => ha.trans_le h.1,?_⟩,hb⟩
  intro b hb'
  obtain ⟨a,ha⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds (half_pos hb')))
  filter_upwards [eventually_ge_atTop a] with s hs
  apply lt_of_le_of_lt _ (half_lt_self hb')
  apply csSup_le ((nonempty_Ici (a := s)).image e)
  rintro _ ⟨t,ht,rfl⟩
  exact (ha t (hs.trans ht)).le

theorem exterior_control {U : ℝ → H} {e : ℝ → ℝ} (hν : 1 < ν)
    (hd : ∀ᶠ t in atTop, ∀ᵐ x : X, ‖U t x‖^2 =
      (width ν t)⁻¹ ^3 * ‖W ((width ν t)⁻¹ • x)‖^2)
    (he : Tendsto e atTop (𝓝 0)) (hp : ∀ x, 0 ≤ e x) :
    ∃ G : ℝ → ℝ → ℝ,
      (∀ A : ℝ, 0 < A → Tendsto (fun s => G s (A*s*width ν s)) atTop (𝓝 0)) ∧
      ∀ᶠ s in atTop, ∀ r ≥ width ν s, 0 ≤ G s r ∧
        ∀ t ≥ s, Real.sqrt (outside (U t) r) + e t ≤ G s r := by
  obtain ⟨hc,hu⟩ := errCap_zero he hp
  have hn : 0 < ν := by linarith
  have hw (t : ℝ) (ht : 0 < t) : 0 < width ν t := by unfold width; positivity
  refine ⟨fun s r => Real.sqrt (outside W (r/width ν s)) + errCap e s,?_,?_⟩
  · intro A hA
    have hl : Tendsto (fun s : ℝ => A*s) atTop atTop :=
      tendsto_id.const_mul_atTop hA
    have hx := ((outside_zero W).comp hl).sqrt.add hc
    rw [Real.sqrt_zero,zero_add] at hx
    refine hx.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [mul_div_cancel_right₀ _ (hw s hs).ne']
    rfl
  obtain ⟨a,ha⟩ := eventually_atTop.mp hd
  filter_upwards [hu,eventually_gt_atTop (0:ℝ),eventually_ge_atTop a] with s hs h0 hs'
  intro r hr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) hs.1,?_⟩
  intro t ht
  rw [outside_scale (hw t (h0.trans_le ht)) (ha t (hs'.trans ht))]
  apply add_le_add _ (hs.2 t ht)
  apply Real.sqrt_le_sqrt
  apply outside_anti
  apply div_le_div_of_nonneg_left ((hw s h0).le.trans hr) (hw t (h0.trans_le ht))
  have hbeta : 0 ≤ Item14.beta ν := by unfold Item14.beta; positivity
  exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 2*ν*s)
    (mul_le_mul_of_nonneg_left ht (by positivity)) (neg_nonpos.mpr hbeta)


theorem core_density {γ T t : ℝ} (hν : 1 < ν) (ht : 0 < t)
    (hw : Gradient Item50Bubble.ground W)
    (hb : Gradient (Core T ν γ (T + Patch.instant ν t)) B) :
    ∀ᵐ x : X, ‖B x‖^2 = (width ν t)⁻¹ ^3 * ‖W ((width ν t)⁻¹ • x)‖^2 := by
  have hn : 0 < ν := by linarith
  have hpos : 0 < 2*ν*t := by positivity
  have htime : Item47.clock T ν (T + Patch.instant ν t) = t := by
    unfold Item47.clock
    rw [show T - (T + Patch.instant ν t) = 0 - Patch.instant ν t by ring]
    exact (Patch.at_instant hν ht).2
  have hf : Item50Terminal.freq T ν (T + Patch.instant ν t) = (width ν t)⁻¹ := by
    unfold Item50Terminal.freq width
    rw [htime,Real.rpow_neg hpos.le,inv_inv]
    rfl
  have hk : 0 < Item50Terminal.freq T ν (T + Patch.instant ν t) := by
    rw [hf]
    unfold width
    positivity
  rw [← hf]
  exact Item50Terminal.density Item50Bubble.ground Item50Bubble.profile.1 _
    (γ*Real.log (T-(T+Patch.instant ν t))) hk W B hw hb

theorem gradient_flux {T γ c C : ℝ} {F d : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    {U B : ℝ → H}
    (hν : 1 < ν) (hc : 0 < c) (hC : 0 < C)
    (hF : ∀ᶠ s in atTop, IntegrableOn F (Ioi s) ∧ ∀ t ≥ s, 0 ≤ F t)
    (hd : Tendsto d atTop (𝓝 0))
    (hb : ∀ᶠ t in atTop, Gradient (Core T ν γ (T + Patch.instant ν t)) (B t))
    (he : Tendsto (fun t => U t - B t) atTop (𝓝 0))
    (hM : ∀ᶠ s in atTop, ∀ r ≥ width ν s,
      width ν s * (c-d s) ≤ M s r ∧ Tendsto (fun t => M t r) atTop (𝓝 0) ∧
      ∀ t ≥ s, 0 ≤ M t r ∧ DifferentiableAt ℝ (fun x => M x r ^ 2) t ∧
        |deriv (fun x => M x r ^ 2) t| ≤ 2 * M t r *
          (C/r * (Real.sqrt (outside (B t) r) + ‖U t - B t‖) * width ν t ^ 2 + C*r * F t)) :
    DifferentialFlux F := by
  obtain ⟨Z,_,hz⟩ := Item50Bubble.profile.2
  have hy : ∀ᶠ t in atTop, ∀ᵐ x : X, ‖B t x‖^2 =
      (width ν t)⁻¹ ^3 * ‖Z ((width ν t)⁻¹ • x)‖^2 := by
    filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with t ht ht'
    exact core_density hν ht' hz ht
  have hnorm : Tendsto (fun t => ‖U t - B t‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using he.norm
  obtain ⟨G,hg,hG⟩ := exterior_control hν hy hnorm (fun _ => norm_nonneg _)
  refine ⟨hF,ν,c,C,d,M,G,hν,hc,hC,hd,hg,?_⟩
  filter_upwards [hM,hG,eventually_gt_atTop (0:ℝ)] with s hm hgs hs
  intro r hr
  obtain ⟨hl,ht,hder⟩ := hm r hr
  obtain ⟨hn,hbound⟩ := hgs r hr
  refine ⟨hl,hn,ht,?_⟩
  intro t ht'
  have hν' : 0 < ν := by linarith
  have hr' : 0 < r := lt_of_lt_of_le (by unfold width; positivity) hr
  obtain ⟨h0,h1,h2⟩ := hder t ht'
  exact ⟨h1,h2.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound t ht')
      (div_nonneg hC.le hr'.le)) (sq_nonneg _)) le_rfl) (mul_nonneg two_pos.le h0))⟩

#print axioms core_density
#print axioms gradient_flux
#print axioms outside_int
#print axioms outside_anti
#print axioms outside_scale
#print axioms outside_zero
#print axioms errCap_zero
#print axioms exterior_control
end HBL.V7.Item50.TailTest
end

/-! Local mass tests directly on a physical ray. Polar constants are
absorbed into the local flux constant. The cutoff is squared. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.TailTest
open Item50Mass (X H)
variable {T ν γ s r x L d : ℝ}

def radRow (χ : ℝ → ℝ → ℝ) (u : ℝ → ℂ) (r x : ℝ) : ℝ := χ r x ^ 2 * (x^2 * ‖u x‖^2)

def radMass (χ : ℝ → ℝ → ℝ) (u : ℝ → ℂ) (r : ℝ) : ℝ :=
  Real.sqrt (∫ x in Ioc 0 (2*r), radRow χ u r x)

theorem core_modulus (hν : 1 < ν) (hs : 0 < s) (y : X) :
    (width ν s ^ 2 + ‖y‖^2) * ‖Core T ν γ (T + Patch.instant ν s) y‖^2 = width ν s := by
  have hn : 0 < ν := by linarith
  have hpos : 0 < 2*ν*s := by positivity
  have htime : Item47.clock T ν (T + Patch.instant ν s) = s := by
    unfold Item47.clock
    rw [show T - (T + Patch.instant ν s) = 0 - Patch.instant ν s by ring]
    exact (Patch.at_instant hν hs).2
  have hf : Item50Terminal.freq T ν (T + Patch.instant ν s) = (width ν s)⁻¹ := by
    unfold Item50Terminal.freq width
    rw [htime,Real.rpow_neg hpos.le,inv_inv]
    rfl
  have hw : 0 < width ν s := by unfold width; positivity
  rw [Core,Item50Terminal.wave,hf,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,
    norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (inv_pos.mpr hw).le,
    Item50Bubble.ground,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (by positivity),norm_smul,Real.norm_of_nonneg (inv_pos.mpr hw).le]
  field_simp

theorem norm_sq_split (u v : ℂ) : ‖u‖^2 ≤ 2*‖v‖^2 + 2*‖u-v‖^2 := by
  have h : ‖u‖ ≤ ‖v‖ + ‖u-v‖ := by linarith only [norm_sub_norm_le u v]
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h',sq_nonneg (‖v‖-‖u-v‖)]

theorem row_bounds {a : ℝ} {u v : ℂ}
    (hx : 0 < x) (xr : x ≤ 2*r) (ha : a^2 ≤ 1)
    (hv : (L^2+x^2)*‖v‖^2 = L) (hd : 0 ≤ d) (hsmall : d ≤ 1/20)
    (he : x^2 * ‖u-v‖^2 ≤ x*d) :
    a^2 * (x^2 * ‖u‖^2) ≤ 2*L + 4*r*d ∧
      (x ∈ Ioc (L/2) L → a = 1 → L/20 ≤ a^2 * (x^2 * ‖u‖^2)) := by
  constructor
  · apply (mul_le_of_le_one_left (by positivity : 0 ≤ x^2 * ‖u‖^2) ha).trans
    have h := mul_le_mul_of_nonneg_left (norm_sq_split u v) (sq_nonneg x)
    have h0 := mul_nonneg (sq_nonneg L) (sq_nonneg ‖v‖)
    have h1 := mul_le_mul_of_nonneg_right xr hd
    linarith only [h,h0,h1,hv,he]
  · intro hb h1
    rw [h1,one_pow,one_mul]
    have h2 : L^2 ≤ 4*x^2 := by
      linarith only [pow_le_pow_left₀ (hx.trans_le hb.2).le (show L ≤ 2*x by linarith only [hb.1]) 2]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v‖)
    have h4 := norm_sq_split v u
    rw [norm_sub_rev] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg x)
    have h6 := mul_le_mul_of_nonneg_right hb.2 hd
    have h7 := mul_le_mul_of_nonneg_left hsmall (hx.trans_le hb.2).le
    linarith only [h3,h5,h6,h7,hv,he]

theorem mass_bounds {χ : ℝ → ℝ → ℝ} {u v : ℝ → ℂ}
    (hL : 0 < L) (hr : 0 < r)
    (hi : IntegrableOn (radRow χ u r) (Ioc 0 (2*r)))
    (hc : ∀ x > 0, χ r x ^ 2 ≤ 1 ∧ (x ≤ r → χ r x = 1))
    (hv : ∀ x > 0, (L^2+x^2)*‖v x‖^2 = L)
    (hd : 0 ≤ d) (hsmall : d ≤ 1/20) (he : ∀ x > 0, x^2 * ‖u x-v x‖^2 ≤ x*d) :
    radMass χ u r ≤ Real.sqrt (2*r*(2*L+4*r*d)) ∧
    (L ≤ r → L*(1/8) ≤ radMass χ u r) := by
  have hl : (0:ℝ) ≤ 2*r := by positivity
  constructor
  · apply Real.sqrt_le_sqrt
    have hj : IntegrableOn (fun _ => 2*L+4*r*d) (Ioc 0 (2*r)) :=
      integrableOn_const measure_Ioc_lt_top.ne
    apply (setIntegral_mono_on hi hj measurableSet_Ioc (fun x hx =>
      (row_bounds hx.1 hx.2 (hc x hx.1).1 (hv x hx.1) hd hsmall (he x hx.1)).1)).trans_eq
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hl,sub_zero,smul_eq_mul]
  · intro hR
    have hsub : Ioc (L/2) L ⊆ Ioc 0 (2*r) := fun x hx =>
      ⟨(half_pos hL).trans hx.1,hx.2.trans (by linarith)⟩
    have hj : IntegrableOn (fun _ => L/20) (Ioc (L/2) L) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hlow : ∀ x ∈ Ioc (L/2) L, L/20 ≤ radRow χ u r x := by
      intro x hx
      obtain ⟨h1,h2⟩ := hsub hx
      exact (row_bounds h1 h2 (hc x h1).1 (hv x h1) hd hsmall (he x h1)).2 hx
        ((hc x h1).2 (hx.2.trans hR))
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ (setIntegral_mono_set hi
      (Eventually.of_forall fun x => show 0 ≤ radRow χ u r x by unfold radRow; positivity)
      (Eventually.of_forall fun _ hx => hsub hx))
    apply le_trans _ (setIntegral_mono_on hj (hi.mono_set hsub) measurableSet_Ioc hlow)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (half_le_self hL.le),smul_eq_mul]
    nlinarith [sq_nonneg L]

theorem radial_flux {C : ℝ} {F err : ℝ → ℝ} {χ : ℝ → ℝ → ℝ}
    {U B : ℝ → H} {u : ℝ → ℝ → ℂ} {ray : ℝ → X}
    (hν : 1 < ν) (hC : 0 < C)
    (hF : ∀ᶠ s in atTop, IntegrableOn F (Ioi s) ∧ ∀ t ≥ s, 0 ≤ F t)
    (hb : ∀ᶠ t in atTop, Gradient (Core T ν γ (T + Patch.instant ν t)) (B t))
    (he : Tendsto (fun t => U t - B t) atTop (𝓝 0))
    (hy : ∀ x > 0, ‖ray x‖ = x)
    (hc : ∀ r > 0, ∀ x > 0, χ r x ^ 2 ≤ 1 ∧ (x ≤ r → χ r x = 1))
    (hd : Tendsto err atTop (𝓝 0))
    (hu : ∀ᶠ t in atTop, 0 ≤ err t ∧
      (∀ r > 0, IntegrableOn (radRow χ (u t) r) (Ioc 0 (2*r))) ∧
      ∀ x > 0, x^2 * ‖u t x - Core T ν γ (T+Patch.instant ν t) (ray x)‖^2 ≤ x * err t)
    (hf : ∀ᶠ t in atTop, ∀ r > 0,
      DifferentiableAt ℝ (fun x => radMass χ (u x) r ^ 2) t ∧
      |deriv (fun x => radMass χ (u x) r ^ 2) t| ≤ 2 * radMass χ (u t) r *
        (C/r * (Real.sqrt (outside (B t) r) + ‖U t - B t‖) * width ν t ^ 2 + C*r * F t)) :
    DifferentialFlux F := by
  have hn : 0 < ν := by linarith
  have hw (t : ℝ) (ht : 0 < t) : 0 < width ν t := by unfold width; positivity
  have hw0 : Tendsto (width ν) atTop (𝓝 0) := by
    have hβ : 0 < Item14.beta ν := by unfold Item14.beta; positivity
    exact (tendsto_rpow_neg_atTop hβ).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2*ν))
  have hbound : ∀ᶠ t in atTop, ∀ r > 0,
      radMass χ (u t) r ≤ Real.sqrt (2*r*(2*width ν t+4*r*err t)) ∧
      (width ν t ≤ r → width ν t*(1/8) ≤ radMass χ (u t) r) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),hu,
      hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/20))] with t ht h1 h2
    intro r hr
    refine mass_bounds (v := fun x => Core T ν γ (T+Patch.instant ν t) (ray x))
      (hw t ht) hr (h1.2.1 r hr) (hc r hr) ?_ h1.1 h2.le h1.2.2
    intro x hx
    have hz := core_modulus (T := T) (γ := γ) hν ht (ray x)
    rw [hy x hx] at hz
    exact hz
  obtain ⟨a,ha⟩ := eventually_atTop.mp hf
  refine gradient_flux (M := fun t r => radMass χ (u t) r) (d := fun _ => 0)
    (c := 1/8) hν (by norm_num) hC hF tendsto_const_nhds hb he ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop a,hbound] with s hs hs' h
  intro r hr
  have hr' := (hw s hs).trans_le hr
  refine ⟨?_,?_,fun t ht => ⟨Real.sqrt_nonneg _,ha t (hs'.trans ht) r hr'⟩⟩
  · rw [sub_zero]
    exact (h r hr').2 hr
  have ht := (((hw0.const_mul 2).add (hd.const_mul (4*r))).const_mul (2*r)).sqrt
  simp only [mul_zero,zero_add,Real.sqrt_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (hbound.mono fun _ h' => (h' r hr').1) ht

#print axioms core_modulus
#print axioms norm_sq_split
#print axioms row_bounds
#print axioms mass_bounds
#print axioms radial_flux
end HBL.V7.Item50.TailTest
end

/-! The two real projections of the Hartree obstruction. The analytic
estimates are separated from the exact elimination of the constant
mode. A test may approximate evaluation minus a very distant average. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.TailTest

def Controlled (F f : ℝ → ℝ) : Prop :=
  ∃ e b : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
    ∀ᶠ s in atTop, 0 ≤ b s ∧ |f s| ≤ e s + b s * scaledTail F s

variable {F f : ℝ → ℝ} {σ : ℕ → ℝ} {B : ℝ}

theorem Controlled.vanish (h : Controlled F f)
    (hσ : Tendsto σ atTop atTop) (hb : ∀ n, scaledTail F (σ n) < B) :
    Tendsto (fun n => f (σ n)) atTop (𝓝 0) := by
  obtain ⟨e,b,he,hb',h⟩ := h
  have h0 := (he.comp hσ).add ((hb'.comp hσ).mul_const B)
  rw [zero_mul,zero_add] at h0
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [hσ.eventually h] with n hn
  rw [Real.norm_eq_abs]
  exact hn.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb n).le hn.1))

theorem scalar_vanish {c : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun n => c * f (σ n)) atTop (𝓝 0)) :
    Tendsto (fun n => f (σ n)) atTop (𝓝 0) := by
  simpa only [inv_mul_cancel_left₀ hc,mul_zero] using h.const_mul c⁻¹

structure Samples (ι : Type*) where
  p : ι → ℝ
  q : ι → ℝ
  g : ι → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  G : ℝ → ℝ
  p₀ : 0 < P 0
  q₀ : 0 < Q 0
  gpos : ∀ x, 0 < G x
  separate : Tendsto (fun x => P x / G x) atTop (𝓝 0)
  recover : ∀ x, ∃ i : ℕ → ι,
    Tendsto (fun n => p (i n)) atTop (𝓝 (P x)) ∧
    Tendsto (fun n => q (i n)) atTop (𝓝 (Q x)) ∧
    Tendsto (fun n => g (i n)) atTop (𝓝 (G x))

variable {ι : Type*}

theorem Samples.nonzero (t : Samples ι) :
    ∃ i, t.p i ≠ 0 ∧ t.q i ≠ 0 := by
  obtain ⟨i,hp,hq,_⟩ := t.recover 0
  obtain ⟨n,h1,h2⟩ := ((hp.eventually (lt_mem_nhds t.p₀)).and
    (hq.eventually (lt_mem_nhds t.q₀))).exists
  exact ⟨i n,ne_of_gt h1,ne_of_gt h2⟩

theorem Samples.independent (t : Samples ι) :
    ∃ i j, t.p i * t.g j - t.p j * t.g i ≠ 0 := by
  obtain ⟨i,hi,_⟩ := t.nonzero
  by_contra! bad
  have he (x : ℝ) : t.p i * t.G x - t.P x * t.g i = 0 := by
    obtain ⟨j,hp,_,hg⟩ := t.recover x
    have h := (hg.const_mul (t.p i)).sub (hp.mul_const (t.g i))
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (bad i (j n)).symm))
  have h1 : Tendsto (fun _ : ℝ => t.p i) atTop (𝓝 0) := by
    have h0 := t.separate.mul_const (t.g i)
    rw [zero_mul] at h0
    refine h0.congr' (Eventually.of_forall fun x => ?_)
    rw [div_mul_eq_mul_div,div_eq_iff (t.gpos x).ne']
    exact (sub_eq_zero.mp (he x)).symm
  exact hi (tendsto_nhds_unique tendsto_const_nhds h1)

/-- The first test removes the centre value. The second test does
not require the unknown real constant a/L to converge or be bounded. -/
theorem Samples.eliminate (t : Samples ι) {x y a : ℝ → ℝ} {c m : ℝ}
    (hσ : Tendsto σ atTop atTop) (hb : ∀ n, scaledTail F (σ n) < B)
    (hc : Tendsto (fun s => (x s)^2 + (y s)^2) atTop (𝓝 c))
    (h1 : ∀ i, Controlled F (fun s => t.p i * x s) ∧
                      Controlled F (fun s => t.q i * y s))
    (h2 : c = 0 → ∀ i, Controlled F (fun s => t.p i * a s + t.g i * m)) :
    c = 0 ∧ m = 0 := by
  obtain ⟨k,hk,hq⟩ := t.nonzero
  have hx := scalar_vanish (f := x) (σ := σ) hk ((h1 k).1.vanish hσ hb)
  have hy := scalar_vanish (f := y) (σ := σ) hq ((h1 k).2.vanish hσ hb)
  have hzero := tendsto_nhds_unique (hc.comp hσ) ((hx.pow 2).add (hy.pow 2))
  norm_num at hzero
  refine ⟨hzero,?_⟩
  obtain ⟨i,j,hij⟩ := t.independent
  have h := (((h2 hzero j).vanish hσ hb).const_mul (t.p i)).sub
    (((h2 hzero i).vanish hσ hb).const_mul (t.p j))
  rw [mul_zero,mul_zero,sub_zero] at h
  have hs : Tendsto (fun _ : ℕ => (t.p i*t.g j-t.p j*t.g i)*m) atTop (𝓝 0) := by
    refine h.congr' (Eventually.of_forall fun n => ?_)
    ring
  exact (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hs)).resolve_left hij

theorem Samples.obstruction (t : Samples ι) {x y a : ℝ → ℝ} {c m : ℝ}
    (hc : Tendsto (fun s => (x s)^2 + (y s)^2) atTop (𝓝 c))
    (h1 : ∀ i, Controlled F (fun s => t.p i * x s) ∧
                      Controlled F (fun s => t.q i * y s))
    (h2 : c = 0 → ∀ i, Controlled F (fun s => t.p i * a s + t.g i * m))
    (h3 : m = 0 → DifferentialFlux F) :
    Tendsto (scaledTail F) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  by_contra hn
  have hfreq : ∃ᶠ s in atTop, scaledTail F s < B := by
    simpa only [not_le] using (not_eventually.mp hn)
  obtain ⟨σ,hσ,hb⟩ := frequently_iff_seq_forall.mp hfreq
  have hm := (t.eliminate hσ hb hc h1 h2).2
  exact hn ((h3 hm).diverges.eventually (eventually_ge_atTop B))

#print axioms Controlled.vanish
#print axioms scalar_vanish
#print axioms Samples.nonzero
#print axioms Samples.independent
#print axioms Samples.eliminate
#print axioms Samples.obstruction
end HBL.V7.Item50.TailTest
end

/-! Passing from two-sided bounds on the fifth-profile residual to its
weighted time tail. Pointwise spatial estimates are inputs. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.TailTest

theorem power_integral {p s : ℝ} (hp : 1 < p) (hs : 0 < s) (a : ℝ) :
    scaledTail (fun t => a * t^(-p)) s = a/(p-1) * s^(2-p) := by
  have he : -p < -1 := neg_lt_neg hp
  unfold scaledTail
  rw [integral_const_mul, integral_Ioi_rpow_of_lt he hs,
      show -p+1 = -(p-1) by ring, neg_div_neg_eq,
      show 2-p = 1 + -(p-1) by ring, Real.rpow_add hs, Real.rpow_one]
  ring

theorem residual_tail {F : ℝ → ℝ} {a b p : ℝ} (hp : 1 < p)
    (hm : AEStronglyMeasurable F volume)
    (ha : 0 < a) (hb : ∀ᶠ t in atTop, a * t^(-p) ≤ F t ∧ F t ≤ b * t^(-p)) :
    ∀ᶠ s in atTop, IntegrableOn F (Ioi s) ∧
      a/(p-1) * s^(2-p) ≤ scaledTail F s ∧
      scaledTail F s ≤ b/(p-1) * s^(2-p) := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop S] with s hs hs'
  have hi := integrableOn_Ioi_rpow_of_lt (neg_lt_neg hp) hs
  have hl : ∀ᵐ t ∂volume.restrict (Ioi s), a*t^(-p) ≤ F t ∧ F t ≤ b*t^(-p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hS t (hs'.trans (le_of_lt ht))
  have hf : IntegrableOn F (Ioi s) := by
    apply (hi.const_mul b).mono' hm.restrict
    filter_upwards [hl,ae_restrict_mem measurableSet_Ioi] with t h ht
    have hn := (mul_pos ha (Real.rpow_pos_of_pos (hs.trans ht) (-p))).le.trans h.1
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact h.2
  rw [← power_integral hp hs a,← power_integral hp hs b]
  exact ⟨hf,mul_le_mul_of_nonneg_left
    (integral_mono_ae (hi.const_mul a) hf (hl.mono fun _ h => h.1)) hs.le,
    mul_le_mul_of_nonneg_left (integral_mono_ae hf (hi.const_mul b) (hl.mono fun _ h => h.2)) hs.le⟩

theorem fifth_tail {F : ℝ → ℝ} {a b : ℝ}
    (hm : AEStronglyMeasurable F volume) (ha : 0 < a)
    (hb : ∀ᶠ t in atTop, a * t^(-(23/12:ℝ)) ≤ F t ∧ F t ≤ b * t^(-(23/12:ℝ))) :
    (∀ᶠ s in atTop, IntegrableOn F (Ioi s) ∧
      a/(11/12) * s^(1/12:ℝ) ≤ scaledTail F s ∧
      scaledTail F s ≤ b/(11/12) * s^(1/12:ℝ)) ∧
    Tendsto (scaledTail F) atTop atTop := by
  have h := residual_tail (by norm_num : (1:ℝ) < 23/12) hm ha hb
  rw [show (23/12:ℝ)-1 = 11/12 by norm_num,show (2:ℝ)-23/12 = 1/12 by norm_num] at h
  refine ⟨h,?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).const_mul_atTop
    (by positivity : 0 < a/(11/12))
  exact tendsto_atTop_mono' _ (h.mono fun _ h' => h'.2.1) ht

#print axioms power_integral
#print axioms residual_tail
#print axioms fifth_tail
end HBL.V7.Item50.TailTest
end

/-! A correction vanishing in both physical derivative norms preserves
the terminal gradient, the regular part and the moving Laplacian packet. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.Moving
open Item50Energy (H)
open AtOrigin

theorem Trace.transfer {T ν γ : ℝ} {u v : Item14.Flow} {g : H} {h A : H2}
    {U B V : ℝ → H} {Z C D Y : ℝ → H2}
    (tr : Trace T ν γ u g h A U B Z C D)
    (hv : ∀ t ∈ Ico 0 T, Pair (v t) (V t) (Y t))
    (hg : Tendsto V (𝓝[<] T) (𝓝 0))
    (hl : Tendsto Y (𝓝[<] T) (𝓝 0)) :
    Trace T ν γ (u-v) g h A (U-V) B (Z-Y) C D := by
  refine ⟨fun t ht => (tr.actual t ht).sub (hv t ht),tr.core,tr.mass,?_,?_⟩
  · have ht := tr.gradient.sub hg
    rw [sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun t => ?_)
    exact sub_right_comm (U t) (B t) (V t)
  · have ht := tr.corrected.sub hl
    rw [sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun t => ?_)
    change Z t - C t - D t - Y t = Z t - Y t - C t - D t
    rw [sub_right_comm (Z t - C t) (D t) (Y t),sub_right_comm (Z t) (C t) (Y t)]

#print axioms Trace.transfer
end HBL.V7.Item50.Moving
end
