import HBL.TypeIIDynamicSelection.QuadraticFourierBridge
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set Filter MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticCompactFourier
open HBL.TypeIIDynamicSelection.QuadraticLinearEnergy HBL.TypeIIDynamicSelection.QuadraticFourierBridge
private abbrev D := SchwartzMap.derivCLM ℂ ℂ
private def c (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private theorem cp (n : ℕ) : 0 < c n := by unfold c; positivity
private theorem cn (n : ℕ) : ‖(c n:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (cp n).le]
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])

private theorem compact_cut {u : 𝓢(ℝ,ℂ)} (hc : HasCompactSupport u) (n : ℕ) (φ : 𝓢(ℝ,ℂ)) :
    HasCompactSupport (fun x : ℝ => u (c n*x)*φ x) := by
  have ht : HasCompactSupport (fun x : ℝ => u (c n*x)) := HasCompactSupport.comp_smul (G₀:=ℝ) (α:=ℝ) hc (c:=c n) (cp n).ne'
  exact ht.mul_right

private def cut (u : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport u) (n : ℕ) (φ : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  (compact_cut hc n φ).toSchwartzMap
    ((u.smooth ⊤).comp (contDiff_const.mul contDiff_id) |>.mul (φ.smooth ⊤))

private theorem cut_d2 (u : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport u) (n : ℕ) (φ : 𝓢(ℝ,ℂ)) (x : ℝ) :
    D (D (cut u hc n φ)) x =
      (c n:ℂ)^2*D (D u) (c n*x)*φ x + 2*(c n:ℂ)*D u (c n*x)*D φ x + u (c n*x)*D (D φ) x := by
  have hd (f : 𝓢(ℝ,ℂ)) (y : ℝ) : HasDerivAt (fun z => f (c n*z)) ((c n:ℂ)*D f (c n*y)) y := by
    have h := (f.hasDerivAt (c n*y)).scomp y ((hasDerivAt_id y).const_mul (c n))
    simpa only [Function.comp_def,SchwartzMap.derivCLM_apply,one_mul,mul_one,Complex.real_smul] using h
  have h1 : ⇑(D (cut u hc n φ)) = fun z => ((c n:ℂ)*D u (c n*z))*φ z+u (c n*z)*D φ z := by
    funext z
    exact ((hd u z).mul (φ.hasDerivAt z)).deriv
  have h2 := ((((hd (D u) x).const_mul (c n:ℂ)).mul (φ.hasDerivAt x)).add
    ((hd u x).mul ((D φ).hasDerivAt x))).deriv
  rw [SchwartzMap.derivCLM_apply,h1]
  convert h2 using 1
  simp only [← SchwartzMap.derivCLM_apply (𝕜:=ℂ)]
  ring

private theorem pairing_limit (f : ℕ → 𝓢(ℝ,ℂ)) (g : 𝓢(ℝ,ℂ)) (z : Line)
    (H : ℝ → ℝ) (hH : MemLp H 2 volume) (bnd : ∀ n x, ‖f n x‖ ≤ H x)
    (limit : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ⟪(f n).toLp 2,z⟫_ℂ) atTop (𝓝 ⟪g.toLp 2,z⟫_ℂ) := by
  have id (v : 𝓢(ℝ,ℂ)) : ⟪v.toLp 2,z⟫_ℂ = ∫ x, ⟪v x,z x⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [v.coeFn_toLp 2 volume] with x hx using congrArg (fun e => ⟪e,z x⟫_ℂ) hx
  simp only [id]
  apply tendsto_integral_of_dominated_convergence (fun x => H x * ‖z x‖)
  · exact fun n => (f n).continuous.aestronglyMeasurable.inner (Lp.aestronglyMeasurable z)
  · exact hH.integrable_mul (Lp.memLp z).norm
  · exact fun n => Eventually.of_forall fun x => (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
      (mul_le_mul_of_nonneg_right (bnd n x) (norm_nonneg _))
  · exact Eventually.of_forall fun x => (limit x).inner tendsto_const_nhds

private def C (u : 𝓢(ℝ,ℂ)) : ℝ := (SchwartzMap.seminorm ℝ 0 0) u
private theorem bC (u : 𝓢(ℝ,ℂ)) (x : ℝ) : ‖u x‖ ≤ C u := u.norm_le_seminorm ℝ x

/-- Compact spatial tests determine the whole graph relation for the
Schrödinger generator on Schwartz functions. -/
theorem schwartz_graph_of_compact {G V : Line}
    (comp : ∀ ψ : 𝓢(ℝ,ℂ), HasCompactSupport ψ →
      ⟪ψ.toLp 2,G⟫_ℂ = ⟪(adjointGenerator ψ).toLp 2,V⟫_ℂ) :
    ∀ φ : 𝓢(ℝ,ℂ), ⟪φ.toLp 2,G⟫_ℂ = ⟪(adjointGenerator φ).toLp 2,V⟫_ℂ := by
  intro φ
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hmc : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  let u : 𝓢(ℝ,ℂ) := hmc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hc : HasCompactSupport u := hmc
  have u0 : u 0 = 1 := by change (b 0:ℂ) = 1; rw [b.one_of_mem_closedBall (by simp [b])]; simp
  have scale : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have limc : Tendsto (fun n => (c n:ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto _).comp scale
  have seq (f : 𝓢(ℝ,ℂ)) (x : ℝ) : Tendsto (fun n => f (c n*x)) atTop (𝓝 (f 0)) := by
    apply (f.continuous.tendsto 0).comp
    simpa using scale.mul_const x
  let P := fun n => cut u hc n φ
  have left := pairing_limit P φ G (fun x => C u*‖φ x‖) ((φ.memLp 2 volume).norm.const_mul _)
    (fun n x => by change ‖u (c n*x)*φ x‖ ≤ _; rw [norm_mul]; gcongr; exact bC u _) (fun x => by
       change Tendsto (fun n => u (c n*x)*φ x) atTop _
       simpa only [u0,one_mul] using (seq u x).mul_const (φ x))
  let H := fun x => C (D (D u))*‖φ x‖+2*C (D u)*‖D φ x‖+C u*‖D (D φ) x‖
  have Hmem : MemLp H 2 volume := (((φ.memLp 2 volume).norm.const_mul _).add
    (((D φ).memLp 2 volume).norm.const_mul _)).add (((D (D φ)).memLp 2 volume).norm.const_mul _)
  have right := pairing_limit (fun n => adjointGenerator (P n)) (adjointGenerator φ) V H Hmem (fun n x => by
    change ‖-Complex.I * D (D (cut u hc n φ)) x‖ ≤ _
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul,cut_d2]
    apply (norm_add_le ..).trans
    apply add_le_add (le_trans (norm_add_le ..) (add_le_add ?_ ?_)) ?_
    · simp only [norm_mul,norm_pow]
      have hc2 := pow_le_pow_left₀ (norm_nonneg _) (cn n) 2
      have le := mul_le_mul_of_nonneg_right hc2 (norm_nonneg (D (D u) (c n*x)))
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact le.trans (by simpa using bC (D (D u)) (c n*x))
    · simp only [norm_mul,Complex.norm_ofNat]
      have le := mul_le_mul_of_nonneg_right (cn n) (norm_nonneg (D u (c n*x)))
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith only [le,bC (D u) (c n*x)]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bC u _) (norm_nonneg _)) (fun x => by
    change Tendsto (fun n => -Complex.I * D (D (cut u hc n φ)) x) atTop (𝓝 (-Complex.I*D (D φ) x))
    simp_rw [cut_d2]
    apply Filter.Tendsto.const_mul
    have t1 := ((limc.pow 2).mul (seq (D (D u)) x)).mul_const (φ x)
    have t2 := (((tendsto_const_nhds (x:=(2:ℂ))).mul limc).mul (seq (D u) x)).mul_const (D φ x)
    simpa [u0] using (t1.add t2).add ((seq u x).mul_const (D (D φ) x)))
  exact tendsto_nhds_unique left (right.congr (fun n => (comp (P n) (compact_cut hc n φ)).symm))

/-- The integrated whole-line law, now with compactly supported spatial tests. -/
def CompactLaw (Q F : ℝ → Line) (a b : ℝ) : Prop :=
  ∀ (x y : ℝ), x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
    ∀ ψ : 𝓢(ℝ,ℂ), HasCompactSupport ψ → ⟪ψ.toLp 2,Q y-Q x⟫_ℂ =
      ∫ t in x..y, ⟪(adjointGenerator ψ).toLp 2,Q t⟫_ℂ + ⟪ψ.toLp 2,F t⟫_ℂ

theorem schwartzLaw_of_compactLaw {Q F : ℝ → Line} {a b : ℝ}
    (hQ : IntegrableOn Q (Icc a b)) (hF : IntegrableOn F (Icc a b))
    (comp : CompactLaw Q F a b) : SchwartzLaw Q F a b := by
  intro x y hx hy xy
  have s : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have combine (ψ : 𝓢(ℝ,ℂ)) :
      (∫ t in x..y, ⟪(adjointGenerator ψ).toLp 2,Q t⟫_ℂ + ⟪ψ.toLp 2,F t⟫_ℂ) =
      ⟪(adjointGenerator ψ).toLp 2,∫ t in x..y,Q t⟫_ℂ + ⟪ψ.toLp 2,∫ t in x..y,F t⟫_ℂ := by
    have intC (U : ℝ → Line) (hU : IntegrableOn U (Icc x y) volume) (c : Line) :
        IntervalIntegrable (fun t => ⟪c,U t⟫_ℂ) volume x y :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le xy).mpr ((innerSL ℂ c).integrable_comp hU)
    rw [intervalIntegral.integral_add (intC _ (hQ.mono_set s) _) (intC _ (hF.mono_set s) _)]
    exact congrArg₂ (· + ·)
      ((innerSL ℂ _).intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Icc_of_le xy).mpr (hQ.mono_set s)))
      ((innerSL ℂ _).intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Icc_of_le xy).mpr (hF.mono_set s)))
  have graph := schwartz_graph_of_compact (G:=Q y-Q x-∫ t in x..y,F t) (V:=∫t in x..y,Q t)
    (fun ψ hp => by rw [inner_sub_right,comp _ _ hx hy xy ψ hp,combine,add_sub_cancel_right])
  intro ψ
  have h := graph ψ
  rw [inner_sub_right,sub_eq_iff_eq_add] at h
  exact h.trans (combine ψ).symm

/-- Finite-energy weak solutions with integrable source are strongly
continuous as soon as the physical weak equation holds on compact tests. -/
theorem full_line_strong_of_compactLaw {Q F : ℝ → Line} {a b M : ℝ} (hab : a ≤ b)
    (hF : IntegrableOn F (Icc a b))
    (bound : ∀ t ∈ Icc a b, ‖Q t‖ ≤ M)
    (weak : ∀ w : Line, ContinuousOn (fun t => ⟪w,Q t⟫_ℝ) (Icc a b))
    (comp : CompactLaw Q F a b) : ContinuousOn Q (Icc a b) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hconst : Integrable (fun _ : ℝ => M) (volume.restrict (Icc a b)) :=
    integrableOn_const (μ:=volume) (s:=Icc a b) (C:=M) (by simp)
  have hQ : IntegrableOn Q (Icc a b) := by
    apply hconst.mono' (stronglyMeasurable_of_scalar_tests (fun w => (weak w).aestronglyMeasurable measurableSet_Icc))
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t ht using bound t ht
  exact full_line_strong_continuity hab hF bound weak
    (spectralLaw_of_schwartzLaw hQ hF (schwartzLaw_of_compactLaw hQ hF comp))

#print axioms full_line_strong_of_compactLaw
#print axioms schwartz_graph_of_compact
end HBL.TypeIIDynamicSelection.QuadraticCompactFourier
