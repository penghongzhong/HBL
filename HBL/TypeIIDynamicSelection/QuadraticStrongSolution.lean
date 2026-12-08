import HBL.TypeIIDynamicSelection.QuadraticEvenRay
import HBL.TypeIIDynamicSelection.QuadraticNeumannLaw

noncomputable section
open Set Filter MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticStrongSolution
open HBL.TypeIIDynamicSelection.QuadraticLinearEnergy HBL.TypeIIDynamicSelection.QuadraticEvenRay
open HBL.TypeIIDynamicSelection.QuadraticFourierBridge HBL.TypeIIDynamicSelection.QuadraticCompactFourier
open HBL.TypeIIDynamicSelection.QuadraticCoordinateSource HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII

private abbrev D := SchwartzMap.derivCLM ℂ ℂ
private def fold (ψ : 𝓢(ℝ,ℂ)) (x : ℝ) := Complex.conjCLE (ψ x + ψ (-x))
private def row (L : ℂ →L[ℝ] ℝ) (ψ : 𝓢(ℝ,ℂ)) (x : ℝ) := L (fold ψ x)
private abbrev re := row Complex.reCLM
private abbrev im := row Complex.imCLM
private abbrev mom := HBL.TypeIIDynamicSelection.QuadraticNeumannLaw.moment

private theorem row_smooth (L : ℂ →L[ℝ] ℝ) (ψ : 𝓢(ℝ,ℂ)) : ContDiff ℝ ∞ (row L ψ) :=
  L.contDiff.comp (Complex.conjCLE.contDiff.comp ((ψ.smooth ⊤).add ((ψ.smooth ⊤).comp contDiff_id.neg)))

private theorem row_compact (L : ℂ →L[ℝ] ℝ) {ψ : 𝓢(ℝ,ℂ)} (hp : HasCompactSupport ψ) : HasCompactSupport (row L ψ) := by
  have href : HasCompactSupport (fun x : ℝ => ψ (-x)) := by
    simpa only [neg_one_smul] using (HasCompactSupport.comp_smul (G₀:=ℝ) (α:=ℝ) hp (c:=(-1:ℝ)) (by norm_num))
  exact ((hp.add href).comp_left (map_zero Complex.conjCLE)).comp_left (map_zero L)

private theorem minus_deriv (φ : 𝓢(ℝ,ℂ)) (x : ℝ) :
    HasDerivAt (fun r : ℝ => φ (-r)) (-D φ (-x)) x := by
  change HasDerivAt _ (-deriv (⇑φ) (-x)) _
  simpa only [Function.comp_def,neg_one_smul] using (φ.hasDerivAt (-x)).scomp x (hasDerivAt_id x).fun_neg

private theorem row_d1 (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(ℝ,ℂ)) :
    deriv (row L φ) = fun x => L (Complex.conjCLE (D φ x-D φ (-x))) := by
  funext x
  apply HasDerivAt.deriv
  have v := (φ.hasDerivAt x).add (minus_deriv φ x)
  exact L.hasFDerivAt.comp_hasDerivAt x (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x
    (by simpa only [D,SchwartzMap.derivCLM_apply,sub_eq_add_neg,Pi.add_def] using v))

private theorem row_neumann (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(ℝ,ℂ)) : deriv (row L φ) 0 = 0 := by
  rw [row_d1]; simp

private theorem row_d2 (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(ℝ,ℂ)) :
    deriv (deriv (row L φ)) = row L (D (D φ)) := by
  rw [row_d1]
  funext x
  apply HasDerivAt.deriv
  have v := ((D φ).hasDerivAt x).sub (minus_deriv (D φ) x)
  exact L.hasFDerivAt.comp_hasDerivAt x (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x
    (by simpa only [D,SchwartzMap.derivCLM_apply,sub_neg_eq_add,Pi.sub_def] using v))

private theorem row_mem (L : ℂ →L[ℝ] ℝ) {ψ : 𝓢(ℝ,ℂ)} (hp : HasCompactSupport ψ) :
    MemLp (fun x : ℝ => (row L ψ x : ℂ)) 2 volume :=
  ((Complex.continuous_ofReal.comp (row_smooth L ψ).continuous).memLp_of_hasCompactSupport
    ((row_compact L hp).comp_left (by simp)))

private theorem moment_integrand (L : ℂ →L[ℝ] ℝ) {ψ : 𝓢(ℝ,ℂ)} (hp : HasCompactSupport ψ) (q : Line) :
    IntegrableOn (fun x => q x * (row L ψ x:ℂ)) (Ioi (0:ℝ)) :=
  ((Lp.memLp q).integrable_mul (row_mem L hp)).integrableOn

private theorem moment_functional (L : ℂ →L[ℝ] ℝ) {ψ : 𝓢(ℝ,ℂ)} (hp : HasCompactSupport ψ) :
    ∃ w : Line, ∀ q : Line, mom q (row L ψ) = ⟪w,q⟫_ℂ :=
  HBL.TypeIIDynamicSelection.QuadraticNeumannLaw.moment_rep (row_smooth L ψ).continuous (row_compact L hp)

private theorem even_decompose (q : Line) (pos : ∀ᵐ x : ℝ, x ≤ 0 → q x = 0)
    {φ : 𝓢(ℝ,ℂ)} (hp : HasCompactSupport φ) :
    ⟪φ.toLp 2,even q⟫_ℂ = mom q (re φ) + Complex.I * mom q (im φ) := by
  rw [even_pair φ pos]
  simp only [mom,HBL.TypeIIDynamicSelection.QuadraticNeumannLaw.moment]
  rw [← integral_const_mul,← integral_add (moment_integrand _ hp q)
    ((moment_integrand _ hp q).const_mul _)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  have hr := Complex.re_add_im (fold φ r)
  change (star (φ r)+star (φ (-r)))*q r = q r * ((fold φ r).re:ℂ) + Complex.I*(q r*((fold φ r).im:ℂ))
  have hf : star (φ r)+star (φ (-r)) = fold φ r := (map_add Complex.conjCLE ..).symm
  rw [hf]
  calc
    _ = (((fold φ r).re:ℂ)+(fold φ r).im*Complex.I)*q r := congrArg (· * q r) hr.symm
    _ = _ := by ring

private theorem Dcompact {φ : 𝓢(ℝ,ℂ)} (hp : HasCompactSupport φ) : HasCompactSupport (D (D φ)) :=
  by
  have first : HasCompactSupport (D φ) := hp.mono' (subset_closure.trans (SchwartzMap.tsupport_derivCLM_subset ℂ φ))
  exact first.mono' (subset_closure.trans (SchwartzMap.tsupport_derivCLM_subset ℂ (D φ)))

private theorem adjoint_toLp (φ : 𝓢(ℝ,ℂ)) : (adjointGenerator φ).toLp 2 = (-Complex.I) • ((D (D φ)).toLp 2) := by
  apply Lp.ext
  filter_upwards [(adjointGenerator φ).coeFn_toLp 2 volume,(D (D φ)).coeFn_toLp 2 volume,
    Lp.coeFn_smul (-Complex.I) ((D (D φ)).toLp 2)] with x h1 h2 h3
  rw [h1,h3,Pi.smul_apply,h2]
  rfl

private theorem source_pos (q : Line) : ∀ᵐ x : ℝ, x ≤ 0 → source q x = 0 := by
  unfold source
  split
  next hm =>
    filter_upwards [hm.coeFn_toLp] with x hx hn
    rw [hx]
    exact indicator_of_notMem (s:=Ioi (0:ℝ)) (show x ∉ Ioi (0:ℝ) from not_lt_of_ge hn) _
  next =>
    filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure ℝ))] with x hx _ using hx

/-- Real Neumann moment increments imply the reflected full-line equation,
including the true Bochner source, for every complex compact spatial test. -/
private theorem compact_of_increments {Q : ℝ → Line} {a b : ℝ}
    (weak : ∀ w : Line, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Icc a b))
    (pos : ∀ t ∈ Icc a b, ∀ᵐ r : ℝ, r ≤ 0 → Q t r = 0)
    (force : IntegrableOn (fun t => source (Q t)) (Icc a b))
    (inc : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → ∀ η : ℝ → ℝ,
      ContDiff ℝ ∞ η → HasCompactSupport η → deriv η 0 = 0 →
        mom (Q y) η - mom (Q x) η = ∫ t in x..y, Complex.I*(mom (Q t) (deriv (deriv η)) + mom (source (Q t)) η)) :
    CompactLaw (fun t => even (Q t)) (fun t => physicalSource (Q t)) a b := by
  intro x y hx hy xy φ hp
  let V (L : ℂ →L[ℝ] ℝ) := fun t => mom (Q t) (row L φ)
  let G (L : ℂ →L[ℝ] ℝ) := fun t => Complex.I*(mom (Q t) (row L (D (D φ)))+mom (source (Q t)) (row L φ))
  have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have intG (L : ℂ →L[ℝ] ℝ) : IntervalIntegrable (G L) volume x y := by
    obtain ⟨w,hw⟩ := moment_functional L hp
    obtain ⟨v,hv⟩ := moment_functional L (Dcompact hp)
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le xy).mpr
    apply IntegrableOn.mono_set (s:=Icc x y) (t:=Icc a b) _ sub
    simp only [G,hw,hv]
    exact (((weak v).integrableOn_compact isCompact_Icc).add ((innerSL ℂ w).integrable_comp force)).const_mul _
  have ev (L : ℂ →L[ℝ] ℝ) : V L y-V L x = ∫ t in x..y,G L t := by
    simpa only [V,G,row_d2] using inc x y hx hy xy (row L φ) (row_smooth L φ) (row_compact L hp) (row_neumann L φ)
  rw [inner_sub_right,even_decompose _ (pos y hy) hp,even_decompose _ (pos x hx) hp]
  change (V Complex.reCLM y+Complex.I*V Complex.imCLM y) - (V Complex.reCLM x+Complex.I*V Complex.imCLM x) = _
  rw [show (V Complex.reCLM y+Complex.I*V Complex.imCLM y) - (V Complex.reCLM x+Complex.I*V Complex.imCLM x) =
    (V Complex.reCLM y-V Complex.reCLM x) + Complex.I*(V Complex.imCLM y-V Complex.imCLM x) by ring,
    ev,ev,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (intG _) ((intG _).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' := sub (uIcc_of_le xy ▸ ht)
  dsimp only
  rw [adjoint_toLp,inner_smul_left (𝕜:=ℂ),physicalSource,inner_smul_right (𝕜:=ℂ),even_decompose _ (pos t ht') (Dcompact hp),
    even_decompose _ (source_pos _) hp]
  simp only [G,map_neg,Complex.conj_I,neg_neg]
  ring

/-- Strong energy continuity on all compact subintervals follows from the
original radial Hartree tests and physical spacetime bounds. -/
theorem strong_on_compact {Q : ℝ → RayL2} {t₀ T M a b : ℝ} (hM : 0<M)
    (energy : ∀ t ∈ Ioo t₀ T, ‖Q t‖ ≤ M) (strich : localStrichartz Q t₀ T)
    (sol : satisfiesHartree Q t₀ T)
    (weak : ∀ w : RayL2, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Ioo t₀ T))
    (pos : ∀ t ∈ Ioo t₀ T, ∀ᵐ r : ℝ, r ≤ 0 → Q t r = 0)
    (ha : t₀<a) (hab : a<b) (hb : b<T) : ContinuousOn Q (Icc a b) := by
  have sub : Icc a b ⊆ Ioo t₀ T := fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have w := fun v => (weak v).mono sub
  have p := fun t ht => pos t (sub ht)
  apply ray_strong_of_compactLaw hM energy strich ha hab hb w p
  apply compact_of_increments w p (local_coordinate_source_integrable hM energy strich ha hab hb w)
  intro x y hx hy xy η hs hc hz
  exact HBL.TypeIIDynamicSelection.QuadraticNeumannLaw.neumann_increment hM energy strich sol weak
    (ha.trans_le hx.1) xy (hy.2.trans_lt hb) η hs hc hz

/-- A bounded, weakly continuous, positive-supported physical radial Hartree
trajectory with local Strichartz control is strongly continuous in energy. -/
theorem solution_continuousOn {Q : ℝ → RayL2} {t₀ T M : ℝ} (hM : 0<M)
    (energy : ∀ t ∈ Ioo t₀ T, ‖Q t‖ ≤ M) (strich : localStrichartz Q t₀ T)
    (sol : satisfiesHartree Q t₀ T)
    (weak : ∀ w : RayL2, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Ioo t₀ T))
    (pos : ∀ t ∈ Ioo t₀ T, ∀ᵐ r : ℝ, r ≤ 0 → Q t r = 0) : ContinuousOn Q (Ioo t₀ T) := by
  intro t ht
  obtain ⟨a,ha,hat⟩ := exists_between ht.1
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have h := strong_on_compact hM energy strich sol weak pos ha (hat.trans htb) hb t ⟨hat.le,htb.le⟩
  exact (h.continuousAt (Icc_mem_nhds hat htb)).continuousWithinAt

#print axioms strong_on_compact
#print axioms solution_continuousOn
end HBL.TypeIIDynamicSelection.QuadraticStrongSolution
