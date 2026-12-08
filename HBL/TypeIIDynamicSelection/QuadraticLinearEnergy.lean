import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-! Finite frequency energy identity and removal of the frequency cutoff for
the one-dimensional linear Schrödinger equation with an integrable source. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace FourierTransform ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticLinearEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Countable-coordinate form of strong measurability in a separable Hilbert space. -/
theorem stronglyMeasurable_of_scalar_tests [SecondCountableTopology H] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {U : α → H}
    (weak : ∀ w : H, AEStronglyMeasurable (fun t => ⟪w,U t⟫_ℝ) μ) :
    AEStronglyMeasurable U μ := by
  classical
  obtain ⟨s,B,hB⟩ := exists_hilbertBasis ℝ H
  have : DiscreteTopology s := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    have eq : ({x} : Set s) = (fun y : s => ⟪B x,(y:H)⟫_ℝ) ⁻¹' Ioi 0 := by
      ext y
      change y = x ↔ 0 < ⟪B x,(y:H)⟫_ℝ
      rw [← show B y = (y:H) from congrFun hB y,
        orthonormal_iff_ite.mp B.orthonormal]
      by_cases h : x = y <;> simp [h,eq_comm]
    rw [eq]
    exact isOpen_Ioi.preimage (continuous_const.inner continuous_subtype_val)
  have : Countable s := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hms : ∀ i : s, AEStronglyMeasurable (fun t => B.repr (U t) i • B i) μ := by
    intro i
    simpa only [B.repr_apply_apply] using (weak (B i)).smul_const (B i)
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset s))
    (f:=fun S t => ∑ i ∈ S, B.repr (U t) i • B i)
  · intro S
    exact Finset.aestronglyMeasurable_fun_sum S (fun i _ => hms i)
  · exact Eventually.of_forall fun t => B.hasSum_repr (U t)

omit [CompleteSpace H] in
private theorem primitive_ac {B : ℝ → H} {a b : ℝ} (hi : IntervalIntegrable B volume a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, B t) a b := by
  let J := fun x => ∫ t in a..x, ‖B t‖
  have hJ : AbsolutelyContinuousOnInterval J a b :=
    hi.norm.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  rw [absolutelyContinuousOnInterval_iff] at hJ ⊢
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := hJ ε he
  refine ⟨δ,hδ,fun v hv hlt => lt_of_le_of_lt (Finset.sum_le_sum (fun i hi' => ?_)) (hh v hv hlt)⟩
  obtain ⟨hx,hy⟩ := hv.1 i hi'
  have hsub (x : ℝ) (h : x ∈ uIcc a b) : IntervalIntegrable B volume a x :=
    hi.mono_set (uIcc_subset_uIcc (left_mem_uIcc) h)
  rw [dist_eq_norm_sub,dist_eq_norm_sub,intervalIntegral.integral_interval_sub_left
    (hsub _ hx) (hsub _ hy)]
  dsimp only [J]
  rw [intervalIntegral.integral_interval_sub_left (hsub _ hx).norm (hsub _ hy).norm,Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- Only integrated identities against fixed tests are required. The
skew part may have a large norm; it drops out of this estimate exactly. -/
theorem bounded_band_energy {V B F : ℝ → H} {M a b : ℝ} (hab : a ≤ b)
    (hB : IntervalIntegrable B volume a b) (hF : IntervalIntegrable F volume a b)
    (hM : ∀ t ∈ Icc a b, ‖V t‖ ≤ M)
    (skew : ∀ t ∈ Icc a b, ⟪V t,B t⟫_ℝ = 0)
    (weak : ∀ t ∈ Icc a b, ∀ w : H,
      ⟪w,V t-V a⟫_ℝ = ∫ z in a..t, ⟪w,B z+F z⟫_ℝ) :
    |‖V b‖^2-‖V a‖^2| ≤ 2*M*∫ t in a..b, ‖F t‖ := by
  let G := fun t => B t+F t
  have hi : IntervalIntegrable G volume a b := hB.add hF
  let W := fun x => (∫ t in a..x, G t)+V a
  have agree (t : ℝ) (ht : t ∈ Icc a b) : W t = V t := by
    apply eq_of_sub_eq_zero
    have hv : V t-V a = ∫ z in a..t, G z := by
      apply ext_inner_left ℝ
      intro w
      have hpart := hi.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (Icc_subset_uIcc ht))
      exact (weak t ht w).trans ((innerSL ℝ w).intervalIntegral_comp_comm hpart)
    dsimp [W]
    rw [← hv]
    abel
  have hW : AbsolutelyContinuousOnInterval W a b :=
    (primitive_ac hi).fun_add contDiffOn_const.absolutelyContinuousOnInterval
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hW
  have hsq : AbsolutelyContinuousOnInterval (fun t => ‖W t‖^2) a b := by
    simpa only [Function.comp_apply,pow_two] using hn.fun_mul hn
  have hI := hsq.intervalIntegrable_deriv
  have he := hsq.integral_deriv_eq_sub
  rw [agree b ⟨hab,le_rfl⟩,agree a ⟨le_rfl,hab⟩] at he
  rw [← he,← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _ (hF.norm.const_mul _)
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht htab
  have hcc : t ∈ Icc a b := ⟨htab.1.le,htab.2⟩
  have hw : HasDerivAt W (G t) t := (ht (Icc_subset_uIcc hcc) a left_mem_uIcc).add_const (V a)
  rw [hw.norm_sq.deriv,agree t hcc,show G t = B t+F t by rfl,inner_add_right,skew t hcc,
    zero_add,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := (abs_real_inner_le_norm (V t) (F t)).trans
    (mul_le_mul_of_nonneg_right (hM t hcc) (norm_nonneg _))
  linarith

abbrev Line := Lp ℂ 2 (volume : Measure ℝ)
private def W (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
private def freq (x : ℝ) : ℂ := -(Complex.I*((2*Real.pi*x : ℝ):ℂ)^2)

private theorem mult_mem (p : ℝ → ℂ) (m : Measurable p) (C : ℝ)
    (bound : ∀ x, ‖p x‖ ≤ C) (f : Line) :
    MemLp (fun x => p x * f x) 2 (volume : Measure ℝ) := by
  apply (((Lp.memLp f).norm).const_mul C).mono' ((m.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
  filter_upwards with x
  simpa only [Pi.mul_apply,norm_mul] using mul_le_mul_of_nonneg_right (bound x) (norm_nonneg (f x))

private def mult (p : ℝ → ℂ) (m : Measurable p) (C : ℝ) (h : ∀ x, ‖p x‖ ≤ C) : Line →L[ℂ] Line := by
  let T := fun f : Line => (mult_mem p m C h f).toLp _
  have ev (f : Line) : ⇑(T f) =ᵐ[volume] (fun x => p x * f x) := (mult_mem p m C h f).coeFn_toLp
  let L : Line →ₗ[ℂ] Line :=
    { toFun := T
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [ev (f+g),Lp.coeFn_add f g, Lp.coeFn_add (T f) (T g),ev f,ev g] with x h1 h2 h3 h4 h5
        simp only [h1,h2,h3,Pi.add_apply,h4,h5,mul_add]
      map_smul' := by
        intro c f
        change T (c • f) = c • T f
        apply Lp.ext
        filter_upwards [ev (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (T f),ev f] with x h1 h2 h3 h4
        simp only [h1,h2,h3,Pi.smul_apply,h4,smul_eq_mul]
        ring }
  apply L.mkContinuous C
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ev f] with x hx
  change ‖T f x‖ ≤ _
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

private theorem mult_ae (p : ℝ → ℂ) (m : Measurable p) (C : ℝ) (h : ∀ x, ‖p x‖ ≤ C) (f : Line) :
    ⇑(mult p m C h f) =ᵐ[volume] (fun x => p x*f x) := (mult_mem p m C h f).coeFn_toLp

private theorem cutB (n : ℕ) (x : ℝ) : ‖(W n).indicator (fun _ => (1:ℂ)) x‖ ≤ 1 := by
  by_cases h : x ∈ W n <;> simp [Set.indicator,h]
private theorem lapB (n : ℕ) (x : ℝ) : ‖(W n).indicator freq x‖ ≤ (2*Real.pi*n)^2 := by
  by_cases h : x ∈ W n
  · rw [indicator_of_mem h,freq,norm_neg,norm_mul,Complex.norm_I,one_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (abs_le.mpr h) (by positivity)) 2
  · rw [indicator_of_notMem h,norm_zero]; positivity

def band (n : ℕ) : Line →L[ℂ] Line :=
  mult _ (measurable_const.indicator measurableSet_Icc) 1 (cutB n)
def schrodingerBand (n : ℕ) : Line →L[ℂ] Line :=
  mult _ (((by unfold freq; fun_prop) : Measurable freq).indicator measurableSet_Icc) _ (lapB n)

private theorem band_ae (n : ℕ) (f : Line) :
    ⇑(band n f) =ᵐ[volume] (W n).indicator (fun x => f x) := by
  filter_upwards [mult_ae _ _ _ (cutB n) f] with x hx
  change _ = _ at hx
  change (mult _ _ _ (cutB n) f) x = _
  by_cases h : x ∈ W n <;> simpa [Set.indicator,h] using hx

private theorem band_contraction (n : ℕ) (f : Line) : ‖band n f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [band_ae n f] with x hx
  rw [hx]
  by_cases h : x ∈ W n <;> simp [Set.indicator,h]

private theorem band_skew (n : ℕ) (f : Line) : ⟪band n f,schrodingerBand n f⟫_ℝ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [band_ae n f,mult_ae _ _ _ (lapB n) f] with x h1 h2
  change (schrodingerBand n f) x = _ at h2
  rw [h1,h2]
  by_cases h : x ∈ W n
  · simp only [indicator_of_mem h,real_inner_eq_re_inner ℂ,RCLike.inner_apply,freq]
    change ((-(Complex.I*((2*Real.pi*x:ℝ):ℂ)^2)*f x)*star (f x)).re = (0:ℝ)
    rw [← Complex.ofReal_pow]
    generalize (2*Real.pi*x)^2 = u
    simp [Complex.mul_re,Complex.mul_im]
    ring
  · simp [Set.indicator,h]

private theorem band_norm_sq (n : ℕ) (f : Line) : ‖band n f‖^2 = ∫ x in W n, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator (show MeasurableSet (W n) from measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards [band_ae n f] with x hx
  rw [hx]
  by_cases h : x ∈ W n
  · simp only [indicator_of_mem h,real_inner_self_eq_norm_sq]
  · simp [Set.indicator,h]

private theorem bands_exhaust (f : Line) :
    Tendsto (fun n : ℕ => ‖band n f‖^2) atTop (𝓝 (‖f‖^2)) := by
  have union : (⋃ n, W n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le⟩
  have monot : Monotone W := fun _ _ hn => Icc_subset_Icc (by exact neg_le_neg (Nat.cast_le.mpr hn)) (Nat.cast_le.mpr hn)
  have h := tendsto_setIntegral_of_monotone (μ:=volume) (f:=fun x : ℝ => ‖f x‖^2)
    (fun n : ℕ => (show MeasurableSet (W n) from measurableSet_Icc)) monot ((Lp.memLp f).integrable_norm_pow (by norm_num : (2:ℕ)≠0)).integrableOn
  have eq : (∫ x, ‖f x‖^2) = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq (x:=f),L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  simpa only [←band_norm_sq,union,setIntegral_univ,eq] using h


/-- The integrated, band-limited whole-line weak Schrödinger equation with
source. The Fourier transform is the unitary Plancherel transform on L². -/
def SpectralLaw (Q F : ℝ → Line) (a b : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : ℝ), x ∈ Icc a b → y ∈ Icc a b → x ≤ y → ∀ w : Line,
    ⟪w,band n (𝓕 (Q y)) - band n (𝓕 (Q x))⟫_ℝ =
      ∫ t in x..y, ⟪w,schrodingerBand n (𝓕 (Q t)) + band n (𝓕 (F t))⟫_ℝ

/-- Quantitative energy increment in the original, untruncated spatial L². -/
theorem full_line_energy_increment {Q F : ℝ → Line} {a b M x y : ℝ}
    (hQ : IntegrableOn Q (Icc a b)) (hF : IntegrableOn F (Icc a b))
    (bound : ∀ t ∈ Icc a b, ‖Q t‖ ≤ M) (eqn : SpectralLaw Q F a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    |‖Q y‖^2 - ‖Q x‖^2| ≤ 2*M*(∫ t in x..y, ‖F t‖) := by
  have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  let T := (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have qhat : IntegrableOn (fun t => 𝓕 (Q t)) (Icc x y) := T.integrable_comp (hQ.mono_set sub)
  have fhat : IntegrableOn (fun t => 𝓕 (F t)) (Icc x y) := T.integrable_comp (hF.mono_set sub)
  have lim := ((bands_exhaust (𝓕 (Q y))).sub (bands_exhaust (𝓕 (Q x)))).abs
  simp only [Lp.norm_fourier_eq] at lim
  apply le_of_tendsto lim (Eventually.of_forall (fun n => ?_))
  have hB := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr ((schrodingerBand n).integrable_comp qhat)
  have hG := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr ((band n).integrable_comp fhat)
  have hE := bounded_band_energy (V:=fun t => band n (𝓕 (Q t))) hxy hB hG
    (fun t ht => (band_contraction n _).trans ((Lp.norm_fourier_eq _).le.trans (bound t (sub ht))))
    (fun t _ => band_skew n _) (fun t ht => eqn n x t hx (sub ht) ht.1)
  apply hE.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) ((norm_nonneg _).trans (bound x hx)))
  apply intervalIntegral.integral_mono_on hxy hG.norm
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr (hF.mono_set sub)).norm
  intro t _
  exact (band_contraction n _).trans (Lp.norm_fourier_eq _).le

/-- Strong L² continuity, including at either end, for weakly continuous,
bounded-energy solutions of the whole-line frequency-tested equation. -/
theorem full_line_strong_continuity {Q F : ℝ → Line} {a b M : ℝ} (hab : a ≤ b)
    (hF : IntegrableOn F (Icc a b))
    (bound : ∀ t ∈ Icc a b, ‖Q t‖ ≤ M)
    (weak : ∀ w : Line, ContinuousOn (fun t => ⟪w,Q t⟫_ℝ) (Icc a b))
    (eqn : SpectralLaw Q F a b) : ContinuousOn Q (Icc a b) := by
  have hQ : IntegrableOn Q (Icc a b) := by
    have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    change Integrable Q (volume.restrict (Icc a b))
    have hconst : Integrable (fun _ : ℝ => M) (volume.restrict (Icc a b)) :=
      integrableOn_const (μ:=volume) (s:=Icc a b) (C:=M) (by simp)
    apply hconst.mono'
    · exact stronglyMeasurable_of_scalar_tests fun w => (weak w).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t ht using bound t ht
  let J := fun t => ∫ z in a..t, ‖F z‖
  have int := ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hF).norm
  have Jc : ContinuousOn J (Icc a b) := by
    simpa only [uIcc_of_le hab] using (int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have Jbound (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |‖Q y‖^2-‖Q x‖^2| ≤ (2*M)*|J y-J x| := by
    have part (z : ℝ) (hz : z ∈ Icc a b) := int.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hz))
    dsimp only [J]
    rw [intervalIntegral.integral_interval_sub_left (part y hy) (part x hx),
      abs_of_nonneg (intervalIntegral.integral_nonneg hxy (fun _ _ => norm_nonneg _))]
    exact full_line_energy_increment hQ hF bound eqn hx hy hxy
  intro x hx
  have hn : Tendsto (fun y => ‖Q y‖^2) (𝓝[Icc a b] x) (𝓝 (‖Q x‖^2)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change |‖Q y‖^2-‖Q x‖^2| ≤ (2*M)*|J y-J x|
      rcases le_total x y with h | h
      · exact Jbound x y hx hy h
      · rw [abs_sub_comm (J y),abs_sub_comm (‖Q y‖^2)]
        exact Jbound y x hy hx h
    · simpa using (tendsto_const_nhds (x:=2*M)).mul (((Jc x hx).tendsto.sub (tendsto_const_nhds (x:=J x))).abs)
  have hw := (weak (Q x) x hx).tendsto
  have hs : Tendsto (fun y => ‖Q y-Q x‖^2) (𝓝[Icc a b] x) (𝓝 0) := by
    have ht := (hn.sub ((tendsto_const_nhds (x:=(2:ℝ))).mul hw)).add (tendsto_const_nhds (x:=‖Q x‖^2))
    simp only [real_inner_self_eq_norm_sq,show ‖Q x‖^2-2*‖Q x‖^2+‖Q x‖^2 = 0 by ring] at ht
    simpa only [norm_sub_sq_real,real_inner_comm (Q x)] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hs)

#print axioms bounded_band_energy
#print axioms full_line_energy_increment
#print axioms full_line_strong_continuity
end HBL.TypeIIDynamicSelection.QuadraticLinearEnergy
