import HBL.TypeIIDynamicSelection.QuadraticLinearEnergy
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform SchwartzMap InnerProductSpace ENNReal ContDiff LineDeriv
namespace HBL.TypeIIDynamicSelection.QuadraticFourierBridge
open HBL.TypeIIDynamicSelection.QuadraticLinearEnergy

def adjointGenerator (φ : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  (-Complex.I) • (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ φ))

private def m (x : ℝ) : ℂ := -(Complex.I*((2*Real.pi*x:ℝ):ℂ)^2)

private theorem fourier_deriv_at (φ : 𝓢(ℝ,ℂ)) (x : ℝ) :
    (𝓕 (SchwartzMap.derivCLM ℂ ℂ φ)) x = Complex.I*(2*Real.pi*x:ℝ)*(𝓕 φ) x := by
  have eq : SchwartzMap.derivCLM ℂ ℂ φ = ∂_{(1:ℝ)} φ := by
    ext z
    simp only [SchwartzMap.derivCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,fderiv_apply_one_eq_deriv]
  rw [eq,SchwartzMap.fourier_lineDerivOp_eq]
  have h : (inner ℝ · (1:ℝ)).HasTemperateGrowth := ((innerSL ℝ).flip 1).hasTemperateGrowth
  rw [smul_apply,SchwartzMap.smulLeftCLM_apply_apply h]
  simp [Algebra.smul_def]
  ring

private theorem fourier_adj_at (φ : 𝓢(ℝ,ℂ)) (x : ℝ) :
    (𝓕 (adjointGenerator φ)) x = star (m x)*(𝓕 φ) x := by
  simp only [adjointGenerator,fourier_smul,smul_apply,smul_eq_mul,fourier_deriv_at,m]
  generalize (2*Real.pi*x:ℝ) = c
  simp only [star_neg,star_mul',star_pow,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
  ring_nf
  simp

private theorem differential_ae {G V : Line}
    (h : ∀ ψ : 𝓢(ℝ,ℂ), ⟪ψ.toLp 2,G⟫_ℂ = ⟪(adjointGenerator ψ).toLp 2,V⟫_ℂ) :
    ∀ᵐ x : ℝ, (𝓕 G) x = m x * (𝓕 V) x := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 G)).locallyIntegrable (by norm_num))
    (LocallyIntegrable.continuous_mul (by unfold m; fun_prop) ((Lp.memLp (𝓕 V)).locallyIntegrable (by norm_num)))
  intro g mg cg
  let φ : 𝓢(ℝ,ℂ) := (cg.comp_left (g:=((↑):ℝ→ℂ)) (by simp)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp mg)
  let ψ : 𝓢(ℝ,ℂ) := 𝓕⁻ φ
  have obs := (Lp.inner_fourier_eq (ψ.toLp 2) G).trans ((h ψ).trans (Lp.inner_fourier_eq ((adjointGenerator ψ).toLp 2) V).symm)
  simp only [SchwartzMap.toLp_fourier_eq,L2.inner_def] at obs
  have eq : 𝓕 ψ = φ := fourier_fourierInv_eq _
  rw [eq] at obs
  apply Eq.trans _ (obs.trans _)
  · apply integral_congr_ae
    filter_upwards [φ.coeFn_toLp 2 volume] with x hx
    rw [hx]
    change g x • _ = ⟪(g x:ℂ),_⟫_ℂ
    simp [RCLike.inner_apply,Algebra.smul_def,mul_comm]
  · apply integral_congr_ae
    filter_upwards [(𝓕 (adjointGenerator ψ)).coeFn_toLp 2 volume] with x hx
    rw [hx,fourier_adj_at,eq]
    change ⟪star (m x)*(g x:ℂ),_⟫_ℂ = g x • _
    simp [RCLike.inner_apply,Algebra.smul_def]
    ring

private theorem differential_band {G V : Line}
    (h : ∀ ψ : 𝓢(ℝ,ℂ), ⟪ψ.toLp 2,G⟫_ℂ = ⟪(adjointGenerator ψ).toLp 2,V⟫_ℂ)
    (n : ℕ) : band n (𝓕 G) = schrodingerBand n (𝓕 V) := by
  let W := Icc (-(n:ℝ)) (n:ℝ)
  have mem (p : ℝ → ℂ) (hp : Continuous p) (f : Line) :
      MemLp (fun x => W.indicator p x * f x) 2 volume := by
    obtain ⟨C,hC⟩ := (show IsCompact W from isCompact_Icc).exists_bound_of_continuousOn hp.continuousOn
    apply ((Lp.memLp f).norm.const_mul (max C 0)).mono'
      (((hp.measurable.indicator (show MeasurableSet W from measurableSet_Icc)).mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
    filter_upwards with x
    simp only [Pi.mul_apply,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
      exact (hC x hx).trans (le_max_left _ _)
    · simp [hx]
  have hB : ⇑(band n (𝓕 G)) =ᵐ[volume] (fun x => W.indicator (fun _ => (1:ℂ)) x * (𝓕 G) x) :=
    (mem (fun _ => 1) continuous_const (𝓕 G)).coeFn_toLp
  have hS : ⇑(schrodingerBand n (𝓕 V)) =ᵐ[volume] (fun x => W.indicator m x * (𝓕 V) x) :=
    (mem m (by unfold m; fun_prop) (𝓕 V)).coeFn_toLp
  apply Lp.ext
  filter_upwards [differential_ae h,hB,hS] with x hx hb hs
  rw [hb,hs,hx]
  by_cases h : x ∈ W <;> simp [Set.indicator,h]

/-- The weak Schrödinger equation on the whole physical line, integrated in
time and tested against ordinary complex Schwartz functions. -/
def SchwartzLaw (Q F : ℝ → Line) (a b : ℝ) : Prop :=
  ∀ (x y : ℝ), x ∈ Icc a b → y ∈ Icc a b → x ≤ y → ∀ ψ : 𝓢(ℝ,ℂ),
    ⟪ψ.toLp 2,Q y-Q x⟫_ℂ =
    ∫ t in x..y, ⟪(adjointGenerator ψ).toLp 2,Q t⟫_ℂ + ⟪ψ.toLp 2,F t⟫_ℂ

theorem spectralLaw_of_schwartzLaw {Q F : ℝ → Line} {a b : ℝ}
    (hQ : IntegrableOn Q (Icc a b)) (hF : IntegrableOn F (Icc a b))
    (law : SchwartzLaw Q F a b) : SpectralLaw Q F a b := by
  intro n x y hx hy xy w
  have s : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have QI := (intervalIntegrable_iff_integrableOn_Icc_of_le xy).mpr (hQ.mono_set s)
  have FI := (intervalIntegrable_iff_integrableOn_Icc_of_le xy).mpr (hF.mono_set s)
  have intC (U : ℝ → Line) (hU : IntegrableOn U (Icc x y) volume) (c : Line) :
      IntervalIntegrable (fun t => ⟪c,U t⟫_ℂ) volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le xy).mpr ((innerSL ℂ c).integrable_comp hU)
  have hh := differential_band (G:=Q y-Q x-∫ t in x..y, F t) (V:=∫ t in x..y, Q t)
    (fun ψ => by
      rw [inner_sub_right,law _ _ hx hy xy ψ,intervalIntegral.integral_add
        (intC _ (hQ.mono_set s) _) (intC _ (hF.mono_set s) _)]
      have iq := (innerSL ℂ ((adjointGenerator ψ).toLp 2)).intervalIntegral_comp_comm QI
      have iff := (innerSL ℂ (ψ.toLp 2)).intervalIntegral_comp_comm FI
      simp only [innerSL_apply_apply] at iq iff
      rw [iq,iff,add_sub_cancel_right]) n
  let T := (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  let A := (schrodingerBand n).comp T
  let B := (band n).comp T
  have hiA := (intervalIntegrable_iff_integrableOn_Icc_of_le xy).mpr (A.integrable_comp (hQ.mono_set s))
  have hiB := (intervalIntegrable_iff_integrableOn_Icc_of_le xy).mpr (B.integrable_comp (hF.mono_set s))
  change B (Q y-Q x-∫ t in x..y, F t) = A (∫ t in x..y, Q t) at hh
  change ⟪w,B (Q y)-B (Q x)⟫_ℝ = ∫ t in x..y, ⟪w,A (Q t)+B (F t)⟫_ℝ
  rw [map_sub,map_sub,sub_eq_iff_eq_add] at hh
  rw [hh,← A.intervalIntegral_comp_comm QI,← B.intervalIntegral_comp_comm FI,
    ← intervalIntegral.integral_add hiA hiB]
  exact ((innerSL ℝ w).intervalIntegral_comp_comm (hiA.add hiB)).symm

#print axioms spectralLaw_of_schwartzLaw
end HBL.TypeIIDynamicSelection.QuadraticFourierBridge
