import HBL.V7.Original37Cost

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace HBL.V7.Item37
open Original34TerminalCutoff

def flat (β : ℝ) (g : ℝ → ℂ) : Prop :=
  Tendsto (fun t : ℝ => g t / (↑(t ^ β) : ℂ)) (𝓝[>] 0) (𝓝 0)

def rayTaylor (β : ℝ) (f : X → ℂ) (e : X) : Prop :=
  ∃ (I : Finset ℕ) (c : ℕ → ℂ), (∀ j ∈ I, (j : ℝ) < β) ∧
    flat β (fun t => f (t • e) - ∑ j ∈ I, c j * (t:ℂ)^j)

private theorem flat_sum {ι : Type*} {I : Finset ι} {g : ι → ℝ → ℂ} {β : ℝ}
    (h : ∀ i ∈ I, flat β (g i)) : flat β (fun t => ∑ i ∈ I, g i t) := by
  unfold flat at *
  simp only [Finset.sum_div]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum I h

private theorem flat.sub {g f : ℝ → ℂ} {β : ℝ} (hg : flat β g) (hf : flat β f) :
    flat β (fun t => g t - f t) := by
  unfold flat at *
  simpa only [sub_div,sub_zero] using hg.sub hf

private theorem flat.lower {β γ : ℝ} {g : ℝ → ℂ} (h : flat β g) (hc : γ < β) :
    flat γ g := by
  have ht : Tendsto (fun t : ℝ => (↑(t^(β-γ)):ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h' := (Real.continuousAt_rpow_const 0 (β-γ) (Or.inr (sub_pos.mpr hc).le)).tendsto
    simpa [Function.comp_def,Real.zero_rpow (sub_pos.mpr hc).ne'] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (h'.mono_left nhdsWithin_le_nhds))
  unfold flat at *
  have hp := h.mul ht
  rw [zero_mul] at hp
  apply hp.congr'
  filter_upwards [self_mem_nhdsWithin] with t h
  have ht' : 0 < t := h
  rw [Real.rpow_sub ht',Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht' β).ne']

theorem flat_atom {Θ : X → ℂ} (ht : Cutoff Θ) {δ : ℝ} (hd : 0 < δ)
    {e : X} (he : ‖e‖ = 1) {z : ℂ} {β : ℝ} (hz : β < z.re) (l : ℕ) (c : ℂ) :
    flat β (fun t => c * atom Θ z l δ (t • e)) := by
  unfold flat
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero l (show β-z.re < 0 by linarith)
    ).tendsto_div_nhds_zero.const_mul ‖c‖
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT hd] with t h
  have hp : 0 < t := h.1
  have hn : ‖t • e‖ = t := by rw [norm_smul,he,Real.norm_eq_abs,abs_of_pos hp,mul_one]
  have hc := ht.inside (δ⁻¹ • t • e) (by
    rw [norm_smul,hn,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_eq_div]
    exact (div_le_one hd).mpr h.2.le)
  rw [atom,hc,one_mul,hn,norm_div,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp,
    norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp β),Real.rpow_sub hp,Real.rpow_natCast]
  field_simp [(Real.rpow_pos_of_pos hp z.re).ne']

private theorem flat_power {i j : ℕ} (h : i < j) (c : ℂ) :
    flat i (fun t : ℝ => c * (t:ℂ)^j) := by
  unfold flat
  have ht : Tendsto (fun t : ℝ => c * (t:ℂ)^(j-i)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,zero_pow (Nat.sub_pos_of_lt h).ne'] using
      (((Complex.continuous_ofReal.continuousAt (x := 0)).pow (j-i)).const_mul c
        ).continuousWithinAt (s := Ioi 0)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [Real.rpow_natCast,Complex.ofReal_pow,pow_sub₀ _
    (Complex.ofReal_ne_zero.mpr (show 0<t from ht').ne') h.le,← mul_assoc,← div_eq_mul_inv]

theorem taylor_forces_flat {β : ℝ} (f : X → ℂ) (e : X)
    (h : rayTaylor β f e) (h0 : ∀ j : ℕ, (j:ℝ) < β → flat j (fun t => f (t • e))) :
    flat β (fun t => f (t • e)) := by
  classical
  obtain ⟨I,c,hI,hT⟩ := h
  have hc (j : ℕ) (hj : j ∈ I) : c j = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hp : flat j (fun t : ℝ => ∑ i ∈ I, c i * (t:ℂ)^i) := by
        simpa using (h0 j (hI j hj)).sub (hT.lower (hI j hj))
      have hq : flat j (fun t : ℝ => ∑ i ∈ I.erase j, c i * (t:ℂ)^i) := by
        apply flat_sum (g := fun (i : ℕ) (t : ℝ) => c i * (t:ℂ)^i)
        intro i hi
        obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
        rcases lt_or_gt_of_ne hne with hlt|hlt
        · simp [flat, ih i hlt hi']
        exact flat_power hlt _
      have hu : flat j (fun t : ℝ => c j * (t:ℂ)^j) := by
        convert hp.sub hq using 1
        funext t
        exact (eq_sub_iff_add_eq.mpr (Finset.add_sum_erase I (fun i => c i * (t:ℂ)^i) hj))
      unfold flat at hu
      have hv : Tendsto (fun _ : ℝ => c j) (𝓝[>] 0) (𝓝 0) := by
        apply hu.congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Real.rpow_natCast,Complex.ofReal_pow,
          mul_div_cancel_right₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (show 0<t from ht).ne'))]
      exact tendsto_nhds_unique tendsto_const_nhds hv
  have hh (t : ℝ) : (∑ i ∈ I, c i * (t:ℂ)^i) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hc i hi, zero_mul])
  simpa only [hh,sub_zero] using hT


theorem sharp_atom {Θ : X → ℂ} (ht : Cutoff Θ) {δ : ℝ} (hd : 0 < δ)
    {e : X} (he : ‖e‖ = 1) (z : ℂ) (l : ℕ) {c : ℂ} (hc : c ≠ 0) :
    ¬ flat z.re (fun t => c * atom Θ z l δ (t • e)) := by
  intro h
  unfold flat at h
  have hp := (tendsto_zero_iff_norm_tendsto_zero.mp h).eventually
    (gt_mem_nhds (norm_pos_iff.mpr hc))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0:ℝ) δ ∧ Real.log t ≤ -1 ∧
      ‖c * atom Θ z l δ (t • e) / (↑(t^z.re):ℂ)‖ < ‖c‖ := by
    filter_upwards [Ioo_mem_nhdsGT hd, Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_le_atBot (-1)), hp] with t h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨t,h1,h2,h3⟩ := hev.exists
  have ht' : 0 < t := h1.1
  have hn : ‖t • e‖ = t := by rw [norm_smul,he,Real.norm_eq_abs,abs_of_pos ht',mul_one]
  have hu := ht.inside (δ⁻¹ • t • e) (by
    rw [norm_smul,hn,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_eq_div]
    exact (div_le_one hd).mpr h1.2.le)
  rw [atom,hu,one_mul,hn,norm_div,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht',
    norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht' z.re),div_lt_iff₀ (Real.rpow_pos_of_pos ht' z.re)] at h3
  have hlog : 1 ≤ |Real.log t| := by linarith [neg_le_abs (Real.log t)]
  exact h3.not_ge (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
    (Real.rpow_pos_of_pos ht' z.re).le (one_le_pow₀ hlog)) (norm_nonneg _))

theorem endpoint {ι : Type*} (I : Finset ι) (Θ : X → ℂ) (ht : Cutoff Θ)
    (z : ι → ℂ) (l : ι → ℕ) (c : ι → ℂ) (i : ι) (hi : i ∈ I) (hc : c i ≠ 0)
    (hz : ∀ j ∈ I, j ≠ i → (z i).re < (z j).re)
    {δ : ℝ} (hd : 0 < δ) {e : X} (he : ‖e‖ = 1) :
    ¬ rayTaylor (z i).re (terminal I Θ z l c δ) e := by
  classical
  intro h
  have hf := taylor_forces_flat _ _ h (by
    intro m hm
    unfold terminal
    apply flat_sum (g := fun j t => c j * atom Θ (z j) (l j) δ (t • e))
    intro j hj
    apply flat_atom ht hd he _ (l j) (c j)
    by_cases he' : j = i
    · rwa [he']
    exact hm.trans (hz j hj he'))
  have hr : flat (z i).re (fun t => terminal (I.erase i) Θ z l c δ (t • e)) := by
    unfold terminal
    apply flat_sum (g := fun j t => c j * atom Θ (z j) (l j) δ (t • e))
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact flat_atom ht hd he (hz j hj hne) _ _
  apply sharp_atom ht hd he (z i) (l i) hc
  convert hf.sub hr using 1
  funext t
  exact eq_sub_iff_add_eq.mpr
    (Finset.add_sum_erase I (fun j => c j * atom Θ (z j) (l j) δ (t • e)) hi)

#print axioms sharp_atom
#print axioms endpoint

#print axioms flat_atom
#print axioms taylor_forces_flat
/-- Sufficient general properties of the relation f ∈ Hˢ with homogeneous norm ≤ b.
The last property uses uniform support and eventual pointwise equality off zero. -/
structure ScaleSpace (s : ℝ) where
  bound : (X → ℂ) → ℝ → Prop
  mono : ∀ {f : X → ℂ} {b d : ℝ}, bound f b → b ≤ d → bound f d
  zero : bound (fun _ => 0) 0
  add : ∀ {f g : X → ℂ} {b d : ℝ}, bound f b → bound g d →
    bound (fun x => f x + g x) (b+d)
  mul : ∀ {f : X → ℂ} {b : ℝ}, bound f b → ∀ c : ℂ, bound (fun x => c * f x) (‖c‖*b)
  smooth : ∀ g : X → ℂ, ContDiff ℝ ∞ g → (∀ x : X, 2 ≤ ‖x‖ → g x = 0) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 0 < a →
      bound (fun x => g (a⁻¹ • x)) (B * a^(3/2-s))
  closed : ∀ {f : X → ℂ} {b : ℝ} (g : ℕ → X → ℂ), (∀ n, bound (g n) b) →
    (∀ n x, 2 ≤ ‖x‖ → g n x = 0) →
    (∀ x, x ≠ 0 → ∀ᶠ n in atTop, g n x = f x) → bound f b

theorem ScaleSpace.sum {s : ℝ} (H : ScaleSpace s) {ι : Type*} (I : Finset ι)
    (g : ι → X → ℂ) (b : ι → ℝ) (h : ∀ i ∈ I, H.bound (g i) (b i)) :
    H.bound (fun x => ∑ i ∈ I, g i x) (∑ i ∈ I, b i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using H.zero
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact H.add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem monomial {ν s : ℝ} (hs : s < ν + 1) (H : ScaleSpace s)
    {Θ : X → ℂ} (ht : Cutoff Θ) (z : ℂ) (hz : ν - 1/2 ≤ z.re)
    (l L : ℕ) (hl : l ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      H.bound (atom Θ z l δ) (C * (δ^(ν+1-s)*logWeight δ^L)) := by
  choose B hb hb' using fun k : ℕ => H.smooth (shape Θ z k) (shape_smooth ht z k)
    (fun _ hx => shape_annulus ht z k (Or.inr hx))
  choose C hc hc' using fun k : ℕ => shell_cost hs z hz l k L hl
  let K := Finset.range (l+1)
  refine ⟨∑ k ∈ K, B k * C k, Finset.sum_nonneg (fun k _ => mul_nonneg (hb k) (hc k)), ?_⟩
  intro δ hd hd'
  have hp (n : ℕ) : 0 < scale δ n := by unfold scale; positivity
  have ha (n : ℕ) : scale δ n ≤ 1 := (mul_le_of_le_one_right hd.le
    (show (1/2:ℝ)^n ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))).trans hd'.le
  let g := fun n k x => unitCoef z l k (scale δ n) * shape Θ z k ((scale δ n)⁻¹ • x)
  apply H.closed (fun N x => ∑ n ∈ Finset.range N, ∑ k ∈ K, g n k x)
  · intro N
    refine H.mono (H.sum (Finset.range N) (fun n x => ∑ k ∈ K, g n k x)
      (fun n => ∑ k ∈ K, B k * cost z l k s δ n) ?_) ?_
    swap
    · rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.mul_sum,mul_assoc]
      have hpartial := (hc' k δ hd hd').1.sum_le_tsum (Finset.range N)
        (fun n _ => by unfold cost scale; positivity)
      exact mul_le_mul_of_nonneg_left (hpartial.trans (hc' k δ hd hd').2) (hb k)
    intro n _
    apply H.sum K (g n) (fun k => B k * cost z l k s δ n)
    intro k _
    apply H.mono (H.mul (hb' k _ (hp n)) (unitCoef z l k (scale δ n)))
    unfold cost
    exact le_of_eq (by ring)
  · intro N x hx
    apply Finset.sum_eq_zero
    intro n _
    apply Finset.sum_eq_zero
    intro k _
    have hlarge : 2 ≤ ‖(scale δ n)⁻¹ • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp n)),inv_mul_eq_div,
          le_div_iff₀ (hp n)]
      linarith [ha n]
    unfold g
    rw [shape_annulus ht z k (Or.inr hlarge),mul_zero]
  · intro x hx
    exact expand Θ ht z l hd hx

theorem terminal_bound {ν s : ℝ} (hs : s < ν + 1) (H : ScaleSpace s)
    {ι : Type*} (I : Finset ι) (Θ : X → ℂ) (ht : Cutoff Θ)
    (z : ι → ℂ) (hz : ∀ i ∈ I, ν - 1/2 ≤ (z i).re) (l : ι → ℕ) (c : ι → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      H.bound (terminal I Θ z l c δ) (C * (δ^(ν+1-s)*logWeight δ^(I.sup l))) := by
  classical
  choose! B hb hb' using fun i hi => monomial hs H ht (z i) (hz i hi)
    (l i) (I.sup l) (Finset.le_sup hi)
  refine ⟨∑ i ∈ I, ‖c i‖ * B i, Finset.sum_nonneg
    (fun i hi => mul_nonneg (norm_nonneg _) (hb i hi)),?_⟩
  intro δ hd hd'
  rw [Finset.sum_mul]
  apply H.sum I (fun i x => c i * atom Θ (z i) (l i) δ x)
    (fun i => ‖c i‖ * B i * (δ^(ν+1-s)*logWeight δ^(I.sup l)))
  intro i hi
  rw [mul_assoc]
  exact H.mul (hb' i hi δ hd hd') _

#print axioms ScaleSpace.sum
#print axioms monomial
#print axioms terminal_bound

/-- Actual conclusions of item 34, fractional transfer through a scaling
space, and sharp Taylor obstruction for an isolated leading profile. -/
theorem original37_corrected {ν s : ℝ} (hν : 1 < ν) (hs : s < ν + 1) (H : ScaleSpace s)
    {ι : Type*} (I : Finset ι) (Θ : X → ℂ) (ht : Cutoff Θ)
    (z : ι → ℂ) (hz : ∀ i ∈ I, ν - 1/2 ≤ (z i).re) (l : ι → ℕ) (c : ι → ℂ) :
    let f := terminal I Θ z l c
    (∀ δ : ℝ, 0 < δ → δ < 1 → SobolevTwo (f δ)) ∧
    Tendsto (fun δ : ℝ => homogeneousNorm 1 (f δ) + homogeneousNorm 2 (f δ))
      (𝓝[>] 0) (𝓝 0) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      H.bound (f δ) (C * (δ^(ν+1-s)*logWeight δ^(I.sup l)))) ∧
    ∀ i ∈ I, c i ≠ 0 → (z i).re = ν - 1/2 →
      (∀ j ∈ I, j ≠ i → (z i).re < (z j).re) →
      ∀ δ : ℝ, 0 < δ → ∀ e : X, ‖e‖ = 1 → ¬ rayTaylor (ν-1/2) (f δ) e := by
  intro f
  obtain ⟨hmem,_,hlim⟩ := original34_terminal_cutoff I Θ ht ν hν z hz l c
  refine ⟨hmem,hlim,terminal_bound hs H I Θ ht z hz l c,?_⟩
  intro i hi hc hi' hg δ hd e he
  rw [← hi']
  exact endpoint I Θ ht z l c i hi hc hg hd he

#print axioms original37_corrected

end HBL.V7.Item37
