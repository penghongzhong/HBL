import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import HBL.V7.PhaseCorrectionFar
import HBL.V7.Item14TimePullback
import HBL.V7.Original10PhysicalRoot
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import HBL.V7.Item19RadialReturn
import HBL.InnerReconstruction.ActualClassicalAffineSolution
import HBL.MonopoleRadialOrigin
import HBL.MonopoleMovingCutoffSpatial
import HBL.RadialHartreeBubbleBound
import HBL.AffineTailMinusZeroMode
import HBL.V7.Original50Criterion
import HBL.V7.R28SixModuleLedger
import HBL.V7.Original50Virial
import HBL.WeightedVolterraAMinus
import HBL.V7.MultipoleTwoRadius
import HBL.RegularRadiationKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Final environment only. Reuse the historical construction, exact PDE
return and Haar derivative transport. Replace the old two-strong-trace
conclusion by the prescribed relative second-derivative rate.
No global linear propagator, profile realization or exact solution is
asserted without its construction hypotheses. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace HBL.V7.Item50
open Item50PDE Item50Terminal
open Item50Energy (H)

theorem actual_ground_lap_norm (G : H2) (hG : Lap Item14.ground G) :
    ‖G‖ = R28.rateConstant := by
  have he : (∫ y : Item14.X, ‖G y‖^2) =
      ∫ y : Item14.X, ‖R28.bubbleLapProfile y‖^2 := by
    apply integral_congr_ae
    filter_upwards [hG] with y hy
    rw [hy, R28.bubbleLapProfile_sq]
    have h := eq_neg_of_add_eq_zero_left (Item14.ground_stationary_all y)
    rw [Item14.ground_hartree_all] at h
    rw [h, norm_neg, norm_mul, Complex.norm_ofNat, norm_pow, Item14.ground_norm,
      mul_pow, ← pow_mul, show (5:ℕ)*2 = 2*5 by decide, pow_mul,
      HBL.Modulation.Monopole.bubble_sq, inv_pow]
    ring
  rw [lap_square, R28.bubbleLapProfile_energy] at he
  exact (sq_eq_sq₀ (norm_nonneg G) R28.rateConstant_pos.le).mp he

/-- We keep the same physical PDE, radiality, bounded energy norm
and prescribed leading rate. Strong radiation traces and energy proximity
are no longer demanded. This is a classical-path endpoint predicate;
the mild Sobolev realization of the actual approximate orbit is separate. -/
def FixedRateResult (T : ℝ) : Prop :=
  ∃ (u : Item14.Flow) (U : ℝ → H) (Z : ℝ → H2),
    equation T u ∧
    (∀ t ∈ Ico 0 T, Radial (u t) ∧ Gradient (u t) (U t) ∧ Lap (u t) (Z t)) ∧
    (∃ K : ℝ, ∀ t ∈ Ico 0 T, ‖U t‖ ≤ K) ∧
    Tendsto (fun t => (T-t)^2 * ‖Z t‖) (𝓝[<] T) (𝓝 R28.rateConstant)

private theorem freq_fixed (T t : ℝ) (ht : t < T) :
    freq T (3/2) t = ((T-t)^2)⁻¹ := by
  rw [(scale_formula (by norm_num : 1 < (3/2:ℝ)) ht).2, lengthScale,
    show (1/2+3/2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]

section
variable {E D P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T S m Bnd : ℝ} {M : Item41.Spatial E D P}
    {A : Item41.Factors E D P P} {V R : ℝ → E}
    {L₀ : Paths E S → ℝ → E} {x : Paths E S}

private theorem correction_decay (hS : 1 ≤ S) (hm : 1 ≤ m)
    (W : E →L[ℝ] H2) (x : Paths E S) :
    Tendsto (fun s => W (Paths.ev S m s x)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hu := (tendsto_rpow_neg_atTop (show 0 < m by linarith)).const_mul (‖W‖*‖x‖)
  rw [mul_zero] at hu
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [eventually_ge_atTop S] with s hs
  have hp := one_pos.trans_le (hS.trans hs)
  have he : ‖Paths.ev S m s x‖ ≤ ‖x‖ * s^(-m) := by
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hp m),mul_comm]
    exact Paths.upper (one_pos.trans_le hS) s hs x
  calc
    _ ≤ ‖W‖ * ‖Paths.ev S m s x‖ := W.le_opNorm _
    _ ≤ ‖W‖ * (‖x‖*s^(-m)) := mul_le_mul_of_nonneg_left he (norm_nonneg W)
    _ = _ := by ring

/-- The historical exact-PDE construction is consumed here directly.
Only normalized Laplacian convergence and a uniform normalized state
bound are used. No TwoNorm, Along, ShapeAt, or strong physical trace. -/
theorem connect_prescribed_rate
    (hT : 0 < T) (hS : 1 ≤ S) (hm : 1 ≤ m)
    (hc : ∀ t ∈ Ico 0 T, S+1 ≤ Item47.clock T (3/2) t)
    (hf : Fits (3/2) 0 (S+1) M A V R (Paths.ev S m) L₀ x)
    (heq : equation T (physical T (3/2) 0 M V (Paths.ev S m) x))
    (Wg : E →L[ℝ] H) (hwg : ∀ a : E, Gradient (M.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (M.field a) (W₂ a))
    (G : H2) (hG : Lap Item14.ground G)
    (hV : Tendsto (fun s => W₂ (V s)) atTop (𝓝 G))
    (hb : ∀ s ≥ S, ‖V s‖ ≤ Bnd) (hrad : ∀ a : E, Radial (M.field a)) :
    FixedRateResult T := by
  have hν : (1:ℝ) < 3/2 := by norm_num
  let p := physical T (3/2) 0 M V (Paths.ev S m) x
  have each (t : ℝ) : ∃ U : H, ∃ Z : H2, t ∈ Ico 0 T →
      Radial (p t) ∧ Gradient (p t) U ∧ Lap (p t) Z ∧
      ‖U‖ ≤ ‖Wg‖*(Bnd+‖x‖) ∧
      ‖Z‖ = freq T (3/2) t *
        ‖W₂ (V (Item47.clock T (3/2) t) + Paths.ev S m (Item47.clock T (3/2) t) x)‖ := by
    by_cases ht : t ∈ Ico 0 T
    · let s := Item47.clock T (3/2) t
      let a := V s + Paths.ev S m s x
      let k := freq T (3/2) t
      let θ := (0:ℝ)*Real.log (T-t)
      have hs : S ≤ s := by have h := hc t ht; dsimp [s]; linarith
      have hk : 0 < k := by
        obtain ⟨hpos,he⟩ := scale_formula hν ht.2
        change 0 < freq T (3/2) t
        rw [he]
        exact inv_pos.mpr hpos
      have hr : ContDiff ℝ 2 (M.field a) := by
        change ContDiff ℝ 2 (corrected M V (Paths.ev S m) x s)
        rw [path_add, Pi.add_apply]
        exact (hf.base s (hc t ht)).2.add (hf.variation s (hc t ht)).2
      have he : p t = wave (M.field a) k θ :=
        wave_eq _ _ _ _ _ hν ht.2
      obtain ⟨U,hU,hUn⟩ := wave_isometry _ (hr.differentiable (by norm_num)) (Wg a) (hwg a) k θ hk
      obtain ⟨Z,hZ,hZn⟩ := wave_lap_norm _ hr (W₂ a) (hw₂ a) k θ hk
      have ha : ‖a‖ ≤ Bnd+‖x‖ := by
        have hh := Paths.upper (m := m) (one_pos.trans_le hS) s hs x
        have h1 : 1 ≤ s^m := Real.one_le_rpow (hS.trans hs) (by linarith)
        have hq : ‖Paths.ev S m s x‖ ≤ ‖x‖ :=
          (le_mul_of_one_le_left (norm_nonneg _) h1).trans hh
        exact (norm_add_le _ _).trans (add_le_add (hb s hs) hq)
      have hu : ‖U‖ ≤ ‖Wg‖*(Bnd+‖x‖) := by
        rw [hUn]
        exact (Wg.le_opNorm a).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg Wg))
      refine ⟨U,Z,fun _ => ⟨?_,?_,?_,hu,hZn⟩⟩
      · rw [he]
        intro y z hyz
        unfold wave
        rw [hrad a (k • y) (k • z) (by rw [norm_smul,norm_smul,hyz])]
      · rw [he]
        exact hU
      · rw [he]
        exact hZ
    · exact ⟨0,0,fun h => (ht h).elim⟩
  choose U Z h using each
  refine ⟨p,U,Z,heq,fun t ht => ⟨(h t ht).1,(h t ht).2.1,(h t ht).2.2.1⟩,
    ⟨‖Wg‖*(Bnd+‖x‖),fun t ht => (h t ht).2.2.2.1⟩,?_⟩
  have hq := correction_decay hS hm W₂ x
  have hsum : Tendsto (fun s => W₂ (V s+Paths.ev S m s x)) atTop (𝓝 G) := by
    simpa only [map_add,add_zero] using hV.add hq
  have hlim := hsum.norm.comp (Item47.clock_limit hν T)
  rw [actual_ground_lap_norm G hG] at hlim
  apply hlim.congr'
  have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hi.eventually (lt_mem_nhds hT)] with t ht hp
  have ht' : t ∈ Ico 0 T := ⟨le_of_lt hp,ht⟩
  change ‖W₂ (V (Item47.clock T (3/2) t) + Paths.ev S m (Item47.clock T (3/2) t) x)‖ =
    (T-t)^2 * ‖Z t‖
  rw [(h t ht').2.2.2.2, freq_fixed T t ht'.2, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (sub_pos.mpr ht'.2).ne'),one_mul]
end

section
universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D P Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace Ω]
    {N : ℝ} {V : ℝ → E} {R₀ : Item47.Field}

/-- A single realized approximate orbit suffices. The remaining analytic
input is exactly LinearData for that orbit and its true residual,
not a family of approximate profiles indexed by arbitrarily small
radiation tolerance. This theorem is a conditional construction
criterion, not the unconditional existence theorem. -/
theorem final_single_profile
    (A : Item41.Factors E D P P) (B : Item41.Spatial E D P)
    (hA : B.Realizes A)
    (d : LinearData Ω A B (3/2) 0 N V R₀) (hr : Item45.errorBound R₀ N)
    (Wg : E →L[ℝ] H) (hwg : ∀ a : E, Gradient (B.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (B.field a) (W₂ a))
    (G : H2) (hG : Lap Item14.ground G)
    (hV : Tendsto (fun s => W₂ (V s)) atTop (𝓝 G))
    (hrad : ∀ a : E, Radial (B.field a)) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀, FixedRateResult T := by
  have hν : (1:ℝ) < 3/2 := by norm_num
  obtain ⟨m,hm,hmu,hN,go⟩ := construct A d.G d.ext hν d.hk d.hH d.hq d.hc
    d.he d.hL d.hN d.gap d.U d.small hr B hA 0
  obtain ⟨a,ha⟩ := eventually_atTop.mp (go 1 one_pos)
  obtain ⟨S,hs,F,c,hu,hv,hR,vc,rc,gen,bg⟩ := d.supply m hm hmu hN a
  obtain ⟨x,_,hf,_,heq⟩ := (ha S hs).2.2 F c gen.law hu V d.R hv hR vc rc (bg.matched c gen)
  obtain ⟨b,hb,hclock⟩ := Item47.whole_interval hν (S+1)
  refine ⟨b,hb,?_⟩
  intro T ht
  exact connect_prescribed_rate ht.1 (ha S hs).1 hm (hclock T ht) hf
    (heq T (hclock T ht)) Wg hwg W₂ hw₂ G hG hV hv hrad
end

#print axioms actual_ground_lap_norm
#print axioms connect_prescribed_rate
#print axioms final_single_profile

end HBL.V7.Item50
end


/-! R33: retain the bounds of finite-terminal approximations by weak
convergence in the actual physical gradient and Laplacian L2 spaces.
This avoids the old global linear propagator in the endpoint argument.
Weak compactness and the limiting PDE itself still have to be proved. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HBL.V7.Item50
open Item50Energy (H)
open Item50Terminal

/-- The closed-ball part of weak compactness, using the limit itself
as the test vector. The ambient scalar product is the real one, also
when the fields are complex. -/
theorem weak_bound_from_tests {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ℕ → E) (vlim : E) (C : ℝ) (hC : 0 ≤ C)
    (hweak : ∀ w : E, Tendsto (fun n => inner ℝ w (v n)) atTop (𝓝 (inner ℝ w vlim)))
    (hb : ∀ᶠ n in atTop, ‖v n‖ ≤ C) :
    ‖vlim‖ ≤ C := by
  have hlim := hweak vlim
  rw [real_inner_self_eq_norm_sq] at hlim
  have he : ∀ᶠ n in atTop, inner ℝ vlim (v n) ≤ ‖vlim‖*C :=
    hb.mono fun n hn => (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have h := le_of_tendsto hlim he
  by_cases hz : ‖vlim‖ = 0
  · rw [hz]; exact hC
  · have hp : 0 < ‖vlim‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact (mul_le_mul_iff_of_pos_left hp).mp (by simpa only [pow_two] using h)

/-- Once a finite-terminal sequence has weak limits at each physical
time, neither a strong Laplacian trace nor strong convergence of the
approximating Laplacians is necessary to obtain the prescribed rate. -/
theorem finite_terminal_rate_bound
    {T : ℝ} (hT : 0 < T)
    (G₀ : H2) (hG : Lap Item14.ground G₀)
    (U : ℝ → H) (Z B : ℝ → H2)
    (Un : ℕ → ℝ → H) (Zn : ℕ → ℝ → H2)
    (K : ℝ) (hK : 0 ≤ K) (err : ℝ → ℝ)
    (herr : ∀ t ∈ Ico 0 T, 0 ≤ err t)
    (hdec : Tendsto err (𝓝[<] T) (𝓝 0))
    (hB : ∀ t ∈ Ico 0 T, Lap (Core T (3/2) 0 t) (B t))
    (hU : ∀ t ∈ Ico 0 T, ∀ w : H,
      Tendsto (fun n => inner ℝ w (Un n t)) atTop (𝓝 (inner ℝ w (U t))))
    (hZ : ∀ t ∈ Ico 0 T, ∀ w : H2,
      Tendsto (fun n => inner ℝ w (Zn n t)) atTop (𝓝 (inner ℝ w (Z t))))
    (hbound : ∀ t ∈ Ico 0 T, ∀ᶠ n in atTop,
      ‖Un n t‖ ≤ K ∧ (T-t)^2*‖Zn n t-B t‖ ≤ err t) :
    (∀ t ∈ Ico 0 T, ‖U t‖ ≤ K) ∧
      Tendsto (fun t => (T-t)^2*‖Z t‖) (𝓝[<] T) (𝓝 R28.rateConstant) := by
  have hν : (1:ℝ) < 3/2 := by norm_num
  have hu (t : ℝ) (ht : t ∈ Ico 0 T) : ‖U t‖ ≤ K :=
    weak_bound_from_tests (fun n => Un n t) (U t) K hK (hU t ht)
      ((hbound t ht).mono fun _ hn => hn.1)
  have hz (t : ℝ) (ht : t ∈ Ico 0 T) :
      (T-t)^2 * ‖Z t-B t‖ ≤ err t := by
    have hp : 0 < (T-t)^2 := sq_pos_of_pos (sub_pos.mpr ht.2)
    have hw (w : H2) : Tendsto (fun n => inner ℝ w (Zn n t-B t)) atTop
        (𝓝 (inner ℝ w (Z t-B t))) := by
      simpa only [inner_sub_right] using (hZ t ht w).sub_const (inner ℝ w (B t))
    have he : ‖Z t-B t‖ ≤ err t/(T-t)^2 :=
      weak_bound_from_tests (fun n => Zn n t-B t) (Z t-B t) _
        (div_nonneg (herr t ht) hp.le) hw
        ((hbound t ht).mono fun n hn => (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hn.2))
    exact (by
      have h := (le_div_iff₀ hp).mp he
      simpa only [mul_comm] using h)
  have hcore (t : ℝ) (ht : t ∈ Ico 0 T) :
      (T-t)^2 * ‖B t‖ = R28.rateConstant := by
    have hp : 0 < freq T (3/2) t := by
      rw [freq_fixed T t ht.2]
      exact inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr ht.2))
    obtain ⟨C,hC,hCn⟩ := wave_lap_norm Item14.ground Item14.ground_smooth
      G₀ hG (freq T (3/2) t) (0*Real.log (T-t)) hp
    have he : B t = C := by
      apply Lp.ext
      have hb := hB t ht
      change Lap (wave Item14.ground (freq T (3/2) t) (0*Real.log (T-t))) (B t) at hb
      filter_upwards [hb,hC] with y hy hy'
      exact hy.trans hy'.symm
    rw [he,hCn,actual_ground_lap_norm G₀ hG,freq_fixed T t ht.2,
      ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 (sub_pos.mpr ht.2).ne'),one_mul]
  refine ⟨hu,?_⟩
  have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htime : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [self_mem_nhdsWithin,hi.eventually (lt_mem_nhds hT)] with t ht hp
    exact ⟨le_of_lt hp,ht⟩
  have hupper : ∀ᶠ t in 𝓝[<] T,
      (T-t)^2*‖Z t‖ ≤ R28.rateConstant + err t := by
    filter_upwards [htime] with t ht
    have h := mul_le_mul_of_nonneg_left
      (norm_add_le (Z t-B t) (B t)) (sq_nonneg (T-t))
    rw [sub_add_cancel,mul_add,hcore t ht] at h
    linarith [hz t ht]
  have hlower : ∀ᶠ t in 𝓝[<] T,
      R28.rateConstant - err t ≤ (T-t)^2*‖Z t‖ := by
    filter_upwards [htime] with t ht
    have h := mul_le_mul_of_nonneg_left
      (norm_add_le (B t-Z t) (Z t)) (sq_nonneg (T-t))
    rw [sub_add_cancel,mul_add,norm_sub_rev,hcore t ht] at h
    linarith [hz t ht]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun t => R28.rateConstant-err t) (𝓝[<] T) (𝓝 R28.rateConstant) by
      simpa only [sub_zero] using (tendsto_const_nhds (x := R28.rateConstant)).sub hdec)
    (show Tendsto (fun t => R28.rateConstant+err t) (𝓝[<] T) (𝓝 R28.rateConstant) by
      simpa only [add_zero] using (tendsto_const_nhds (x := R28.rateConstant)).add hdec)
    hlower hupper

#print axioms weak_bound_from_tests
#print axioms finite_terminal_rate_bound

end HBL.V7.Item50
end


/-! R34: the critical energy cannot have a strong terminal limit if
each fixed shrinking-mask test detects a common positive mass. This
consumes the actual physical vector-valued L2 realization, not an
assumed strong radiation trace. The concentration lower bound for the
PDE follows on paper from the normalized Laplacian estimate and the
usual homogeneous Sobolev inequality. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HBL.V7.Item50
open Item50Energy (H)

/-- Positive concentration in all sufficiently small neighborhoods of
the origin prevents strong convergence of the actual gradient field. -/
theorem no_strong_gradient_from_masks {ι : Type*} {l : Filter ι} [l.NeBot]
    (U : ι → H) {c : ℝ} (hc : 0 < c)
    (hconc : ∀ n : ℕ, ∀ᶠ t in l,
      c ≤ ∫ y : Item50Energy.X, (1-Item50Weak.mask n y)*‖U t y‖^2) :
    ∀ g : H, ¬ Tendsto U l (𝓝 g) := by
  intro g hg
  have hineq (n : ℕ) :
      c ≤ ∫ y : Item50Energy.X, (1-Item50Weak.mask n y)*‖g y‖^2 := by
    let φ : Item50Energy.X → ℝ := fun y => 1-Item50Weak.mask n y
    have hφ : Continuous φ := continuous_const.sub (Item50Weak.mask_cont n)
    have hb : ∀ y, |φ y| ≤ (1:ℝ) := by
      intro y
      change |1-Item50Weak.mask n y| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr (Item50Weak.mask_range n y).2)]
      exact sub_le_self _ (Item50Weak.mask_range n y).1
    have hi : Tendsto (fun t => inner ℝ (Item50Energy.mult hφ hb (U t)) (U t)) l
        (𝓝 (inner ℝ (Item50Energy.mult hφ hb g) g)) :=
      (Item50Energy.mult_cont hφ hb hg).inner hg
    have hd : Tendsto (fun t => ∫ y : Item50Energy.X,
        (1-Item50Weak.mask n y)*‖U t y‖^2) l
        (𝓝 (∫ y : Item50Energy.X, (1-Item50Weak.mask n y)*‖g y‖^2)) := by
      simpa only [Item50Energy.diag hφ hb, φ] using hi
    by_contra! hn
    obtain ⟨t, ht⟩ := ((hconc n).and (hd.eventually (gt_mem_nhds hn))).exists
    exact (not_lt_of_ge ht.1) ht.2
  obtain ⟨n,hn⟩ := ((Item50Weak.vanish g).eventually (gt_mem_nhds hc)).exists
  exact (not_lt_of_ge (hineq n)) hn

#print axioms no_strong_gradient_from_masks

end HBL.V7.Item50
end


/-! R35: revised weights for the original environment 50 high-frequency
bootstrap. The mixed Y bound is an analytic lemma, not an axiom of this
numerical certificate. The finite-terminal route, unlike the previous
single-profile abstract contraction, allows the high-frequency exponent
to be below one. -/
namespace HBL.V7.Item50

theorem r35_mixed_high_frequency_budget :
    let p : ℝ := 33/32
    let m : ℝ := 63/64
    let eta : ℝ := 3/32
    let a : ℝ := 25/32
    let beta : ℝ := 2/3
    let k : ℝ := 14
    m = p-eta/2 ∧ a = p-1/4 ∧ p > 1 ∧
      (p+m)/2-1 = 1/128 ∧
      25/12-1-m = 19/192 ∧
      5/4+a-1-m = 3/64 ∧
      5/4-1 = (1/4:ℝ) ∧
      a+eta*(k-1/2)-1-m = 1/16 ∧
      p+eta/2-m = 3/32 ∧
      m-beta = 61/192 ∧
      a-beta = 11/96 ∧
      beta+a-5/4 = 19/96 ∧
      2*a-5/4 = 5/16 ∧
      1+a-5/4 = 17/32 ∧
      25/12-1-p = 5/96 ∧
      5/4-p = 7/32 ∧
      2*m = 2*p-eta := by
  norm_num

#print axioms r35_mixed_high_frequency_budget
end HBL.V7.Item50


/-! R36: the actual weighted three-dimensional ground-state Hartree row.
The second moment is integrable, and the exact Cartesian convolution
gives the full M^-2 gain for the pure neutral-mode cutoff term. This
does not claim the remaining nonlinear mixed-background HLS proof or
the PDE evolution as formalized. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def virialGround (x : Item14.X) : ℝ := bubble ‖x‖

def virialCutoff (M : ℝ) (x : Item14.X) : ℝ :=
  min 1 (‖x‖^2 / M^2)

def virialMoment (x : Item14.X) : ℝ :=
  ‖x‖^2 * virialGround x ^ 6

/-- The integrand is the actual inverse-square kernel, not a supplied
abstract bilinear-form estimate. The coefficient is the normalized κ. -/
def virialGroundRow (M : ℝ) (z : Item14.X × Item14.X) : ℝ :=
  (virialCutoff M z.1 * virialGround z.1^4 * hartreeKappa) *
    (physicalHartreeKernel (z.2-z.1) * virialGround z.2^4)

theorem virialMoment_integrable : Integrable virialMoment := by
  have hi := integrable_rpow_neg_one_add_norm_sq
    (μ := (volume : Measure Item14.X)) (r := 4) (by norm_num [Item14.X])
  have hc : Continuous virialMoment := by
    unfold virialMoment virialGround
    exact (continuous_norm.pow 2).mul ((bubble_contDiff_infty.continuous.comp continuous_norm).pow 6)
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards with x
  have hp : 0 < 1+‖x‖^2 := by positivity
  have hW : virialGround x^6 = ((1+‖x‖^2)^3)⁻¹ := by
    rw [show virialGround x^6 = (virialGround x^2)^3 by ring,
      virialGround, bubble_sq, inv_pow]
  rw [Real.norm_of_nonneg (by unfold virialMoment; positivity),virialMoment,hW,
    show -(4:ℝ)/2 = -(2:ℝ) by norm_num,
    Real.rpow_neg hp.le, Real.rpow_two]
  rw [← div_eq_mul_inv]
  calc
    _ ≤ (1+‖x‖^2)/(1+‖x‖^2)^3 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp [hp.ne']

private theorem virialCutoff_nonneg (M : ℝ) (x : Item14.X) :
    0 ≤ virialCutoff M x := by
  unfold virialCutoff
  positivity

private theorem virial_cutoff_moment_le (M : ℝ) (x : Item14.X) :
    virialCutoff M x * virialGround x^6 ≤ (M^2)⁻¹ * virialMoment x := by
  unfold virialCutoff virialMoment
  calc
    _ ≤ (‖x‖^2/M^2)*virialGround x^6 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = _ := by ring

private theorem virial_cutoff_moment_integrable (M : ℝ) :
    Integrable (fun x : Item14.X => virialCutoff M x * virialGround x^6) := by
  have hc : Continuous (fun x : Item14.X => virialCutoff M x * virialGround x^6) := by
    unfold virialCutoff virialGround
    exact (continuous_const.min ((continuous_norm.pow 2).div_const (M^2))).mul
      ((bubble_contDiff_infty.continuous.comp continuous_norm).pow 6)
  apply (virialMoment_integrable.const_mul ((M^2)⁻¹)).mono' hc.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (virialCutoff_nonneg M x) (by positivity))]
  exact virial_cutoff_moment_le M x

theorem virial_ground_row_exact (M : ℝ) (x : Item14.X) (hx : x ≠ 0) :
    (∫ y : Item14.X, virialGroundRow M (x,y)) =
      3 * (virialCutoff M x * virialGround x^6) := by
  obtain ⟨_, h⟩ := Item19PhysicalRieszRow.physical_bubble_four_row x hx
  unfold virialGroundRow virialGround
  change (∫ y : Item14.X, (virialCutoff M x * bubble ‖x‖^4 * hartreeKappa) *
      (physicalHartreeKernel (y-x) * bubble ‖y‖^4)) = 3 * (virialCutoff M x * bubble ‖x‖^6)
  rw [integral_const_mul]
  calc
    _ = (virialCutoff M x * bubble ‖x‖^4) *
        (hartreeKappa * ∫ y : Item14.X, physicalHartreeKernel (y-x) * bubble ‖y‖^4) := by ring
    _ = _ := by rw [h]; ring

private theorem virial_ground_row_nonneg (M : ℝ) (z : Item14.X × Item14.X) :
    0 ≤ virialGroundRow M z := by
  have h := virialCutoff_nonneg M z.1
  unfold virialGroundRow physicalHartreeKernel hartreeKappa
  positivity

theorem virial_ground_row_integrable (M : ℝ) :
    Integrable (virialGroundRow M) ((volume : Measure Item14.X).prod volume) := by
  have hm : Measurable (virialGroundRow M) := by
    unfold virialGroundRow virialCutoff virialGround physicalHartreeKernel
    have hb : Measurable bubble := bubble_contDiff_infty.continuous.measurable
    have h1 : Measurable (fun z : Item14.X × Item14.X => bubble ‖z.1‖) :=
      hb.comp measurable_fst.norm
    have h2 : Measurable (fun z : Item14.X × Item14.X => bubble ‖z.2‖) :=
      hb.comp measurable_snd.norm
    have h3 : Measurable (fun z : Item14.X × Item14.X => min 1 (‖z.1‖^2/M^2)) := by fun_prop
    have h4 : Measurable (fun z : Item14.X × Item14.X => (‖z.2-z.1‖^2)⁻¹) := by fun_prop
    exact ((h3.mul (h1.pow_const 4)).mul measurable_const).mul (h4.mul (h2.pow_const 4))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [Measure.ae_ne (volume : Measure Item14.X) 0] with x hx
    exact ((Item19PhysicalRieszRow.physical_bubble_four_row x hx).1.const_mul
      (virialCutoff M x * virialGround x^4 * hartreeKappa))
  · apply ((virial_cutoff_moment_integrable M).const_mul 3).congr
    filter_upwards [Measure.ae_ne (volume : Measure Item14.X) 0] with x hx
    rw [show (fun y : Item14.X => ‖virialGroundRow M (x,y)‖) =
      (fun y : Item14.X => virialGroundRow M (x,y)) from
        funext (fun y => Real.norm_of_nonneg (virial_ground_row_nonneg M (x,y)))]
    exact (virial_ground_row_exact M x hx).symm

/-- Uniform M^-2 bound for the actual six-ground-state/two-neutral-mode
dominating kernel. The constant is a finite physical second moment. -/
theorem virial_ground_row_bound (M : ℝ) :
    (∫ z, virialGroundRow M z ∂((volume : Measure Item14.X).prod volume)) ≤
      (3*(M^2)⁻¹) * ∫ x : Item14.X, virialMoment x := by
  rw [integral_prod _ (virial_ground_row_integrable M)]
  calc
    _ = ∫ x : Item14.X, 3 * (virialCutoff M x * virialGround x^6) := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure Item14.X) 0] with x hx
      exact virial_ground_row_exact M x hx
    _ ≤ ∫ x : Item14.X, (3*(M^2)⁻¹) * virialMoment x := by
      apply integral_mono ((virial_cutoff_moment_integrable M).const_mul 3)
        (virialMoment_integrable.const_mul _)
      intro x
      calc
        _ ≤ 3 * ((M^2)⁻¹ * virialMoment x) :=
          mul_le_mul_of_nonneg_left (virial_cutoff_moment_le M x) (by norm_num)
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]

theorem r36_neutral_margins :
    (1/48:ℝ)+5/16=1/3 ∧
    (1/5:ℝ)+3/10=1/2 ∧
    (2/3:ℝ)*(7/16)-1/4=1/24 ∧
    (2/3:ℝ)*(9/10)-1/2=1/10 ∧
    (1/2:ℝ)-1/4=1/4 ∧
    (1:ℝ)-1/2=1/2 := by norm_num

#print axioms virialMoment_integrable
#print axioms virial_ground_row_exact
#print axioms virial_ground_row_integrable
#print axioms virial_ground_row_bound
#print axioms r36_neutral_margins

end HBL.V7.Item50
end


/-! R37: centered physical Hartree kernel for the R14 approximate
profile residual. Pairing y with -y removes the entire first-order
term before integration. No expansion at the singular diagonal is used. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HBL.V7.Item50

private theorem centered_inverse_scalar (a b : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/4) (hb : b^2 ≤ 4*a) :
    |((1+a-b)⁻¹+(1+a+b)⁻¹)/2-1| ≤ 6*a := by
  have hd : (1/2:ℝ) ≤ (1+a)^2-b^2 := by
    nlinarith [sq_nonneg a]
  have hp : 0 < (1+a)^2-b^2 := by linarith
  have h1 : 1+a-b ≠ 0 := by
    intro h
    have hh : (1+a)^2-b^2 = (1+a-b)*(1+a+b) := by ring
    rw [hh,h,zero_mul] at hp
    exact (lt_irrefl _ hp)
  have h2 : 1+a+b ≠ 0 := by
    intro h
    have hh : (1+a)^2-b^2 = (1+a-b)*(1+a+b) := by ring
    rw [hh,h,mul_zero] at hp
    exact (lt_irrefl _ hp)
  have he : ((1+a-b)⁻¹+(1+a+b)⁻¹)/2-1 =
      (b^2-a-a^2)/((1+a)^2-b^2) := by
    field_simp [h1,h2,hp.ne']
    all_goals ring
  rw [he,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  have hn : |b^2-a-a^2| ≤ 3*a := by
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg b,mul_nonneg ha (sub_nonneg.mpr ha')]
    · nlinarith [sq_nonneg a]
  exact hn.trans (by
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 6*a by positivity)
    linarith)

/-- Actual inverse-square kernel, expressed in the Euclidean metric.
The gain is quadratic in the observation radius and fourth order in
the source radius. This is the far-source part of the center calibration. -/
theorem centered_physical_kernel (x y : Item14.X)
    (hy : y ≠ 0) (hxy : 2*‖x‖ ≤ ‖y‖) :
    |(((‖x-y‖^2)⁻¹+(‖x+y‖^2)⁻¹)/2) - (‖y‖^2)⁻¹| ≤
      6*‖x‖^2/‖y‖^4 := by
  let T : ℝ := ‖y‖^2
  let a : ℝ := ‖x‖^2/T
  let b : ℝ := 2*inner ℝ x y/T
  have ht : 0 < T := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1/4 := by
    apply (div_le_iff₀ ht).2
    dsimp [T]
    have hs := mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ ‖y‖+2*‖x‖ by positivity)
    nlinarith
  have hb : b^2 ≤ 4*a := by
    dsimp [b,a]
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos ht)).2
    have hh := pow_le_pow_left₀ (abs_nonneg (inner ℝ x y))
      (abs_real_inner_le_norm x y) 2
    rw [sq_abs,mul_pow] at hh
    have he : 4*(‖x‖^2/T)*T^2 = 4*‖x‖^2*T := by
      field_simp [ht.ne']
    rw [he]
    dsimp [T]
    nlinarith
  have hsub : ‖x-y‖^2 = T*(1+a-b) := by
    rw [norm_sub_sq_real]
    dsimp [a,b,T]
    have hy' : ‖y‖^2 ≠ 0 := ht.ne'
    field_simp [hy']
    all_goals ring
  have hadd : ‖x+y‖^2 = T*(1+a+b) := by
    rw [norm_add_sq_real]
    dsimp [a,b,T]
    have hy' : ‖y‖^2 ≠ 0 := ht.ne'
    field_simp [hy']
    all_goals ring
  have h := centered_inverse_scalar a b ha ha' hb
  rw [hsub,hadd,mul_inv,mul_inv]
  have he : (T⁻¹*(1+a-b)⁻¹+T⁻¹*(1+a+b)⁻¹)/2-T⁻¹ =
      T⁻¹*(((1+a-b)⁻¹+(1+a+b)⁻¹)/2-1) := by ring
  change |(T⁻¹*(1+a-b)⁻¹+T⁻¹*(1+a+b)⁻¹)/2-T⁻¹| ≤ _
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ T⁻¹*(6*a) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)
    _ = _ := by
      dsimp [a,T]
      rw [show ‖y‖^4 = (‖y‖^2)^2 by ring]
      field_simp [show ‖y‖^2 ≠ 0 from ht.ne']

#print axioms centered_physical_kernel
end HBL.V7.Item50
end


/-! R38: exact concentrated outer potential and the inner density
factorization. The actual inverse-square convolution is evaluated
with the pinned physical ground-state row and Haar covariance.
The profile estimates and terminal evolution remain separate inputs. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

/-- The physical density L * (|y|²+L²)^(-2), not an abstract delta mass. -/
def concentratedDensity (L : ℝ) (y : Item14.X) : ℝ :=
  L / (‖y‖^2+L^2)^2

def concentratedRow (L : ℝ) (x y : Item14.X) : ℝ :=
  physicalHartreeKernel (y-x) * concentratedDensity L y

theorem concentrated_density_scale (L : ℝ) (hL : 0 < L) (y : Item14.X) :
    concentratedDensity L y = (L⁻¹)^3 * virialGround (L⁻¹ • y)^4 := by
  unfold concentratedDensity virialGround
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),
    show bubble (L⁻¹*‖y‖)^4 = (bubble (L⁻¹*‖y‖)^2)^2 by ring,
    bubble_sq,inv_pow]
  have h1 : 0 < ‖y‖^2+L^2 := by positivity
  have h2 : 0 < 1+(L⁻¹*‖y‖)^2 := by positivity
  field_simp [hL.ne',h1.ne',h2.ne']
  ring

private theorem concentrated_row_scale (L : ℝ) (hL : 0 < L) (x y : Item14.X) :
    concentratedRow L x y = (L⁻¹)^5 *
      Item14.densityRow Item14.ground (L⁻¹ • x) (L⁻¹ • y) := by
  let k : ℝ := L⁻¹
  have hk : 0 < k := inv_pos.mpr hL
  have hK : physicalHartreeKernel (y-x) =
      k^2*physicalHartreeKernel (k • y-k • x) := by
    rw [← smul_sub,physicalHartreeKernel,physicalHartreeKernel,norm_smul,
      Real.norm_eq_abs,abs_of_pos hk,mul_pow,mul_inv,
      ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hk.ne'),one_mul]
  unfold concentratedRow
  rw [concentrated_density_scale L hL y]
  change physicalHartreeKernel (y-x) * (k^3*virialGround (k • y)^4) =
    k^5 * Item14.densityRow Item14.ground (k • x) (k • y)
  rw [hK,Item14.densityRow,Item14.ground_norm,virialGround]
  ring

theorem concentrated_row_integrable (L : ℝ) (hL : 0 < L) (x : Item14.X) :
    Integrable (concentratedRow L x) := by
  have hk : 0 < L⁻¹ := inv_pos.mpr hL
  have hi := (Item14.ground_row_integrable_all (L⁻¹ • x)).comp_smul hk.ne'
  exact (hi.const_mul ((L⁻¹)^5)).congr
    (Eventually.of_forall fun y => (concentrated_row_scale L hL x y).symm)

private theorem ground_potential_all (x : Item14.X) :
    hartreeKappa * (∫ y : Item14.X, Item14.densityRow Item14.ground x y) =
      3 * virialGround x^2 := by
  by_cases hx : x = 0
  · subst x
    rw [Item14.ground_origin_row.2]
    norm_num [virialGround,bubble]
  · simpa only [Item14.densityRow,Item14.ground_norm,virialGround] using
      (Item19PhysicalRieszRow.physical_bubble_four_row x hx).2

/-- Exact physical concentrated potential, including the origin.
There is no error from replacing the concentrated density by a measure. -/
theorem concentrated_potential_exact (L : ℝ) (hL : 0 < L) (x : Item14.X) :
    hartreeKappa * (∫ y : Item14.X, concentratedRow L x y) =
      3 / (‖x‖^2+L^2) := by
  let k : ℝ := L⁻¹
  have hk : 0 < k := inv_pos.mpr hL
  have hi : (∫ y : Item14.X, concentratedRow L x y) =
      k^2 * ∫ y : Item14.X, Item14.densityRow Item14.ground (k • x) y := by
    simp_rw [concentrated_row_scale L hL x]
    change (∫ y : Item14.X, k^5 * Item14.densityRow Item14.ground (k • x) (k • y)) = _
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg
      (volume : Measure Item14.X) (Item14.densityRow Item14.ground (k • x)) k (hR := hk.le),
      show Module.finrank ℝ Item14.X = 3 by simp [Item14.X],smul_eq_mul]
    field_simp [hk.ne']
  rw [hi,mul_left_comm hartreeKappa,ground_potential_all,virialGround,bubble_sq,
    norm_smul,Real.norm_eq_abs,abs_of_pos hk]
  dsimp [k]
  have h1 : 0 < ‖x‖^2+L^2 := by positivity
  have h2 : 0 < 1+(L⁻¹*‖x‖)^2 := by positivity
  field_simp [hL.ne',h1.ne',h2.ne']
  ring

theorem concentrated_outer_defect (L r : ℝ) (hL : 0 < L) (hr : 0 < r) :
    |3/(r^2+L^2)-3/r^2| ≤ 3*L^2/r^4 := by
  have hd : 0 < r^2+L^2 := by positivity
  have he : 3/(r^2+L^2)-3/r^2 = -(3*L^2/(r^2*(r^2+L^2))) := by
    field_simp [hr.ne',hd.ne']
    ring
  rw [he,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 3*L^2/(r^2*(r^2+L^2)))]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < r^4)
  rw [show r^4 = r^2*r^2 by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg L)) (sq_nonneg r)

/-- Exact quartic density remainder, with all first and second static
terms removed. r and b are the real and imaginary radiation. The
four surviving third-order terms are visible without a formal series. -/
theorem inner_density_factorization (W g h r b e y : ℝ) :
    (((W+g+h+r)^2+b^2)^2 - W^4-4*W^3*(g+h)-6*W^2*g^2) -
        (12*W^2*g*h+4*W*g^3+4*W^3*e+2*W^2*y^2) =
      6*W^2*h^2+4*W*(3*g^2*h+3*g*h^2+h^3)+(g+h)^4 +
      4*((W+g+h)^3*(r-e)+(g+h)*((W+g+h)^2+(W+g+h)*W+W^2)*e) +
      2*((W+g+h)^2*(b-y)*(b+y)+(g+h)*(2*W+g+h)*y^2) +
      6*(W+g+h)^2*r^2+4*(W+g+h)*r*(r^2+b^2)+(r^2+b^2)^2 := by
  ring

theorem r38_density_budget :
    (2:ℝ)+3*(3/2) = 13/2 ∧
    (5:ℝ)-2*(3/2)=2 ∧
    (6:ℝ)-2*(3/2)=3 ∧
    (6:ℝ)-3/2=9/2 ∧
    (4:ℝ)-2*(3/2)=1 ∧
    (6:ℝ)-(3/2)*3=3/2 ∧
    (8:ℝ)-6=2 ∧ (25:ℝ)/12-1-33/32=5/96 := by norm_num

#print axioms concentrated_density_scale
#print axioms concentrated_row_integrable
#print axioms concentrated_potential_exact
#print axioms concentrated_outer_defect
#print axioms inner_density_factorization
#print axioms r38_density_budget
end HBL.V7.Item50
end


/-! R39: physical near/far kernel masses and a convolution bound
needed for the static cutoff. These estimates replace pointwise
asymptotics of the Fredholm remainder. The bound is proved for an
arbitrary translated density; it does not assume a formal delta source. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation.Monopole

def nearKernelRadial (R t : ℝ) : ℝ :=
  if t ≤ R then (t^2)⁻¹ else 0

def farKernelSquareRadial (R t : ℝ) : ℝ :=
  if R < t then (t^4)⁻¹ else 0

theorem near_kernel_mass (R : ℝ) (hR : 0 < R) :
    (∫ x : Item14.X, nearKernelRadial R ‖x‖) = 4*Real.pi*R := by
  have he : (fun t : ℝ => t^2*nearKernelRadial R t) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (Iic R).indicator (fun _ => (1:ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hp : 0 < t := ht
    by_cases h : t ≤ R
    · rw [nearKernelRadial,ite_eq_left h,indicator_of_mem (show t ∈ Iic R from h),mul_inv_cancel₀ (pow_ne_zero 2 hp.ne')]
    · rw [nearKernelRadial,ite_eq_right h,indicator_of_notMem (show t ∉ Iic R from h),mul_zero]
  rw [physicalRadial3_integral (nearKernelRadial R),integral_congr_ae he,
    setIntegral_indicator measurableSet_Iic,
    show Ioi (0:ℝ) ∩ Iic R = Ioc 0 R from rfl]
  have h : (∫ t in Ioc (0:ℝ) R, (1:ℝ)) = R := by
    simp [integral_const,measureReal_def,Measure.restrict_apply,Real.volume_Ioc,hR.le]
  rw [h]

theorem far_kernel_square_mass (R : ℝ) (hR : 0 < R) :
    (∫ x : Item14.X, farKernelSquareRadial R ‖x‖) = 4*Real.pi/R := by
  have he : (fun t : ℝ => t^2*farKernelSquareRadial R t) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (Ioi R).indicator (fun t => t^(-2:ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hp : 0 < t := ht
    by_cases h : R < t
    · rw [farKernelSquareRadial,ite_eq_left h,indicator_of_mem (show t ∈ Ioi R from h),
        Real.rpow_neg hp.le,Real.rpow_two]
      rw [show t^4 = t^2*t^2 by ring,mul_inv,← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'),one_mul]
    · rw [farKernelSquareRadial,ite_eq_right h,indicator_of_notMem (show t ∉ Ioi R from h),mul_zero]
  have he' : Ioi (0:ℝ) ∩ Ioi R = Ioi R := by
    ext t
    exact ⟨fun h => h.2,fun h => ⟨hR.trans h,h⟩⟩
  rw [physicalRadial3_integral (farKernelSquareRadial R),integral_congr_ae he,
    setIntegral_indicator measurableSet_Ioi,he',
    integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hR,
    show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg hR.le,Real.rpow_one]
  ring

theorem near_kernel_integrable (R : ℝ) (hR : 0 < R) :
    Integrable (fun x : Item14.X => nearKernelRadial R ‖x‖) := by
  by_contra h
  have he := near_kernel_mass R hR
  rw [integral_undef h] at he
  have hp : 0 < 4*Real.pi*R := by positivity
  linarith

theorem far_kernel_square_integrable (R : ℝ) (hR : 0 < R) :
    Integrable (fun x : Item14.X => farKernelSquareRadial R ‖x‖) := by
  by_contra h
  have he := far_kernel_square_mass R hR
  rw [integral_undef h] at he
  have hp : 0 < 4*Real.pi/R := by positivity
  linarith

/-- A genuine Cartesian inverse-square convolution against any bounded
square-integrable real density, in translated coordinates. The Young
inequality on the far part is enough for the static correction. -/
theorem physical_kernel_split_bound (R C : ℝ) (hR : 0 < R)
    (f : Item14.X → ℝ) (hf : Measurable f)
    (hf2 : Integrable (fun x => f x^2))
    (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun x => physicalHartreeKernel x*f x) ∧
    |∫ x, physicalHartreeKernel x*f x| ≤
      C*(4*Real.pi*R)+(1/2)*(4*Real.pi/R+∫ x, f x^2) := by
  have hn := near_kernel_integrable R hR
  have hfar := far_kernel_square_integrable R hR
  have hm : Integrable (fun x : Item14.X =>
      C*nearKernelRadial R ‖x‖+(1/2)*(farKernelSquareRadial R ‖x‖+f x^2)) :=
    (hn.const_mul C).add ((hfar.add hf2).const_mul (1/2))
  have hp (x : Item14.X) :
      ‖physicalHartreeKernel x*f x‖ ≤
        C*nearKernelRadial R ‖x‖+(1/2)*(farKernelSquareRadial R ‖x‖+f x^2) := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by unfold physicalHartreeKernel; positivity)]
    by_cases h : ‖x‖ ≤ R
    · rw [nearKernelRadial,ite_eq_left h,farKernelSquareRadial,ite_eq_right (not_lt_of_ge h),
        physicalHartreeKernel,zero_add]
      have hb := mul_le_mul_of_nonneg_left (hC x) (inv_nonneg.mpr (sq_nonneg ‖x‖))
      nlinarith [sq_nonneg (f x)]
    · have ht : R < ‖x‖ := lt_of_not_ge h
      rw [nearKernelRadial,ite_eq_right h,farKernelSquareRadial,ite_eq_left ht,mul_zero,zero_add,
        physicalHartreeKernel,
        show (‖x‖^4)⁻¹ = ((‖x‖^2)⁻¹)^2 by
          rw [show ‖x‖^4 = (‖x‖^2)^2 by ring, ← inv_pow]]
      nlinarith [sq_nonneg ((‖x‖^2)⁻¹-|f x|),sq_abs (f x)]
  have hmk : Measurable (fun x : Item14.X => physicalHartreeKernel x*f x) := by
    have hk : Measurable (physicalHartreeKernel : Item14.X → ℝ) := by
      unfold physicalHartreeKernel
      fun_prop
    exact hk.mul hf
  refine ⟨hm.mono' hmk.aestronglyMeasurable (Eventually.of_forall hp),?_⟩
  calc
    _ ≤ ∫ x : Item14.X, C*nearKernelRadial R ‖x‖+
        (1/2)*(farKernelSquareRadial R ‖x‖+f x^2) := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_of_norm_le hm (Eventually.of_forall hp)
    _ = _ := by
      have h1 := integral_add (hn.const_mul C) ((hfar.add hf2).const_mul (1/2))
      simp only [Pi.add_apply] at h1
      rw [h1,integral_const_mul,integral_const_mul]
      have h2 := integral_add hfar hf2
      rw [h2,near_kernel_mass R hR,far_kernel_square_mass R hR]

#print axioms near_kernel_mass
#print axioms far_kernel_square_mass
#print axioms physical_kernel_split_bound
end HBL.V7.Item50
end


/-! R40: finite-terminal shooting from strict improvements in the
closed tube. The first contact is constructed, not assumed. The
trajectory and its continuity are supplied by finite-interval
truncated local well-posedness; the analytic bootstrap is still an input. -/
noncomputable section
open Set
open scoped Topology
namespace HBL.V7.Item50

/-- In backward time, the other barriers improve strictly whenever
the whole preceding segment stays in the tube. Then the only possible
first contact is the shooting coordinate. No exit-time function and
no separate hypothesis that failed trajectories hit the unstable
boundary are required. -/
theorem finite_tube_shooting (L : ℝ) (hL : 0 < L)
    (u other : ℝ → ℝ → ℝ)
    (hdep : Backward.SegmentDependence (fun (_ : ℝ) t => t ≤ L+1) u)
    (hcu : ∀ a ∈ Icc (-1:ℝ) 1, Continuous (u a))
    (hco : ∀ a ∈ Icc (-1:ℝ) 1, Continuous (other a))
    (hi : ∀ a ∈ Icc (-1:ℝ) 1, u a 0 = a)
    (hinit : ∀ a ∈ Icc (-1:ℝ) 1, other a 0 < 1)
    (hstrict : ∀ a ∈ Icc (-1:ℝ) 1, ∀ t ∈ Icc 0 L,
      (∀ r ∈ Icc 0 t, max |u a r| (other a r) ≤ 1) → other a t < 1)
    (hderiv : ∀ a ∈ Icc (-1:ℝ) 1, ∀ t ∈ Icc 0 L,
      (∀ r ∈ Icc 0 t, max |u a r| (other a r) ≤ 1) →
      |u a t| = 1 → ∃ v : ℝ, HasDerivAt (u a) v t ∧ 0 < u a t*v) :
    ∃ a ∈ Icc (-1:ℝ) 1, ∀ t ∈ Icc 0 L, max |u a t| (other a t) ≤ 1 := by
  let Alive : ℝ → ℝ → Prop := fun _ t => t ≤ L+1
  have hzero (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) :
      max |u a 0| (other a 0) ≤ 1 := by
    apply max_le
    · rw [hi a ha]
      exact abs_le.mpr ha
    · exact (hinit a ha).le
  have key (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) (t : ℝ) (ht : t ∈ Icc 0 L)
      (hprev : ∀ r ∈ Ico 0 t, max |u a r| (other a r) < 1)
      (hprefix : ∀ r ∈ Icc 0 t, max |u a r| (other a r) ≤ 1)
      (habs : |u a t| = 1) :
      (u a t = 1 → a ∈ Backward.exitUp Alive u) ∧
      (u a t = -1 → a ∈ Backward.exitUp Alive (fun b r => -u b r)) := by
    obtain ⟨v,hd,hv⟩ := hderiv a ha t ht hprefix habs
    have hext : ∃ T > t, ∀ r ∈ Ioc t T, Alive a r := by
      refine ⟨L+1,by linarith [ht.2],?_⟩
      intro r hr
      exact hr.2
    constructor
    · intro hy
      rw [hy,one_mul] at hv
      exact Backward.positive_contact ht.1 (hcu a ha).continuousOn
        (fun r hr => (abs_lt.mp ((le_max_left _ _).trans_lt (hprev r hr))).1)
        hext hy hd hv
    · intro hy
      rw [hy] at hv
      exact Backward.positive_contact (u := fun b r => -u b r) ht.1
        (hcu a ha).continuousOn.neg
        (fun r hr => by
          have h := (abs_lt.mp ((le_max_left _ _).trans_lt (hprev r hr))).2
          linarith)
        hext (by simp [hy]) hd.neg (by linarith)
  have key0 (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) (habs : |u a 0| = 1) :
      (u a 0 = 1 → a ∈ Backward.exitUp Alive u) ∧
      (u a 0 = -1 → a ∈ Backward.exitUp Alive (fun b r => -u b r)) :=
    key a ha 0 ⟨le_rfl,hL.le⟩
      (fun r hr => (hr.2.not_ge hr.1).elim)
      (fun r hr => by
        have he : r = 0 := le_antisymm hr.2 hr.1
        rw [he]
        exact hzero a ha) habs
  have hpos : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hneg : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hp : (1:ℝ) ∈ Backward.exitUp Alive u :=
    (key0 1 hpos (by rw [hi 1 hpos]; norm_num)).1 (hi 1 hpos)
  have hn : (-1:ℝ) ∈ Backward.exitUp Alive (fun b r => -u b r) :=
    (key0 (-1) hneg (by rw [hi (-1) hneg]; norm_num)).2 (hi (-1) hneg)
  refine Backward.shooting hdep hp hn
    (fun a => ∀ t ∈ Icc 0 L, max |u a t| (other a t) ≤ 1) ?_
  intro a ha hbad
  obtain ⟨r,hr,hgt⟩ : ∃ r ∈ Icc 0 L, 1 < max |u a r| (other a r) := by
    by_contra! h
    exact hbad h
  let F : ℝ → ℝ := fun t => max |u a t| (other a t)
  have hf : Continuous F := (hcu a ha).abs.max (hco a ha)
  let E : Set ℝ := Icc 0 L ∩ F ⁻¹' Ici 1
  have hcompact : IsCompact E := isCompact_Icc.inter_right (isClosed_Ici.preimage hf)
  obtain ⟨t,ht,hmin⟩ := hcompact.exists_isMinOn ⟨r,hr,hgt.le⟩ continuous_id.continuousOn
  have ht' : t ∈ Icc 0 L := ht.1
  have hge : 1 ≤ F t := ht.2
  have hprev (z : ℝ) (hz : z ∈ Ico 0 t) : F z < 1 := by
    by_contra! h
    have hz' : z ∈ E := ⟨⟨hz.1,hz.2.le.trans ht'.2⟩,h⟩
    exact hz.2.not_ge (hmin hz')
  have hle : F t ≤ 1 := by
    by_contra! h
    by_cases ht0 : t = 0
    · rw [ht0] at h
      exact h.not_ge (hzero a ha)
    have htp : 0 < t := lt_of_le_of_ne ht'.1 (fun h => ht0 h.symm)
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hf.continuousAt
      (F t-1) (sub_pos.mpr h)
    let d : ℝ := min (t/2) (δ/2)
    have hdpos : 0 < d := lt_min (half_pos htp) (half_pos hδ)
    have hdt : d ≤ t/2 := min_le_left _ _
    have hdδ : d ≤ δ/2 := min_le_right _ _
    let z := t-d
    have hz : z ∈ Ico 0 t := by
      change 0 ≤ t-d ∧ t-d < t
      constructor <;> linarith
    have hdist : dist z t < δ := by
      rw [Real.dist_eq,show z-t = -d by dsimp [z]; ring,abs_neg,abs_of_pos hdpos]
      linarith
    have hh := hd hdist
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).1,hprev z hz]
  have hprefix (z : ℝ) (hz : z ∈ Icc 0 t) :
      max |u a z| (other a z) ≤ 1 := by
    rcases hz.2.eq_or_lt with he|hl
    · rw [he]
      exact hle
    · exact (hprev z ⟨hz.1,hl⟩).le
  have hot := hstrict a ha t ht' hprefix
  have habs : |u a t| = 1 := by
    apply le_antisymm ((le_max_left _ _).trans hle)
    by_contra! h
    exact (max_lt h hot).not_ge hge
  have hk := key a ha t ht' hprev hprefix habs
  rcases le_total 0 (u a t) with h|h
  · rw [abs_of_nonneg h] at habs
    exact Or.inl (hk.1 habs)
  · rw [abs_of_nonpos h] at habs
    exact Or.inr (hk.2 (by linarith))

#print axioms finite_tube_shooting
end HBL.V7.Item50
end


/-! R41: the same mixed neutral-mode estimates suffice for the
hyperbolic projections. Derive the finite-tube strict improvement
from the two rescaled energy inequalities and the scalar projected
equations; do not assume the strict improvement separately. -/
noncomputable section
open Set Filter
open scoped Topology

namespace HBL.V7.Item50

private theorem r41_power_pair {s a b c : ℝ} (hs : 1 ≤ s)
    (h : c ≤ a+b) :
    s^(-a) * s^(-b) ≤ s^(-c) := by
  rw [← Real.rpow_add (zero_lt_one.trans_le hs)]
  exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)

/-- Quantitative gain of the actual five projected-error contributions
once the R36 analytic mixed bounds and the first-order tube hold.
This is a scalar estimate, not a formalization of those HLS bounds. -/
theorem r41_projected_error {s H Z : ℝ} (hs : 1 ≤ s)
    (hH : 0 ≤ H) (hZ : 0 ≤ Z)
    (hh : H ≤ s^(-(33/32):ℝ)) (hz : Z ≤ s^(-(25/32):ℝ)) :
    s^((5/4):ℝ) *
      (s^(-(7/24):ℝ)*H+s^(-(3/5):ℝ)*Z+
      s^(-1:ℝ)*(H+Z)+(H+Z)^2+s^(-(65/32):ℝ)) ≤
      9*s^(-(7/96):ℝ) := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  let w := s^(-(127/96):ℝ)
  have h1 : s^(-(7/24):ℝ)*H ≤ w :=
    (mul_le_mul_of_nonneg_left hh (by positivity)).trans
      (r41_power_pair hs (by norm_num : (127/96:ℝ) ≤ 7/24+33/32))
  have h2 : s^(-(3/5):ℝ)*Z ≤ w :=
    (mul_le_mul_of_nonneg_left hz (by positivity)).trans
      (r41_power_pair hs (by norm_num : (127/96:ℝ) ≤ 3/5+25/32))
  have hsum : H+Z ≤ 2*s^(-(25/32):ℝ) := by
    have ht := Real.rpow_le_rpow_of_exponent_le hs
      (by norm_num : (-(33/32):ℝ) ≤ -(25/32))
    linarith
  have h3 : s^(-1:ℝ)*(H+Z) ≤ 2*w := by
    calc
      _ ≤ s^(-1:ℝ)*(2*s^(-(25/32):ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2*(s^(-1:ℝ)*s^(-(25/32):ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (r41_power_pair hs (by norm_num : (127/96:ℝ) ≤ 1+25/32)) (by norm_num)
  have h4 : (H+Z)^2 ≤ 4*w := by
    calc
      _ ≤ (2*s^(-(25/32):ℝ))^2 :=
        pow_le_pow_left₀ (add_nonneg hH hZ) hsum 2
      _ = 4*(s^(-(25/32):ℝ)*s^(-(25/32):ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (r41_power_pair hs (by norm_num : (127/96:ℝ) ≤ 25/32+25/32)) (by norm_num)
  have h5 : s^(-(65/32):ℝ) ≤ w :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hsum' : s^(-(7/24):ℝ)*H+s^(-(3/5):ℝ)*Z+
      s^(-1:ℝ)*(H+Z)+(H+Z)^2+s^(-(65/32):ℝ) ≤ 9*w := by linarith
  calc
    _ ≤ s^(5/4:ℝ)*(9*w) := mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ = 9*s^(-(7/96):ℝ) := by
      unfold w
      rw [mul_left_comm, ← Real.rpow_add hp,
        show (5/4:ℝ)+ -(127/96) = -(7/96) by norm_num]

/-- Forward version of the finite-interval barrier: a differentiable
energy cannot increase above its initial upper bound if its derivative
is negative whenever above that bound. Use the historical rightward
increase lemma after reversing the observation time. -/
theorem r41_forward_barrier {t B : ℝ} {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc 0 t)) (h0 : F 0 ≤ B)
    (hd : ∀ r ∈ Ioc 0 t, B < F r →
      ∃ v : ℝ, HasDerivAt F v r ∧ v < 0) :
    ∀ r ∈ Icc 0 t, F r ≤ B := by
  intro r hr
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨r,hr⟩ hc
  by_contra! hbad
  have hgt : B < F x := hbad.trans_le (hm hr)
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (fun h => by
    rw [← h] at hgt
    exact hgt.not_ge h0)
  obtain ⟨v,hv,hneg⟩ := hd x ⟨hxpos,hx.2⟩ hgt
  let G : ℝ → ℝ := fun z => F (x-z)
  have hin : HasDerivAt (fun z : ℝ => x-z) (-1) 0 := by
    exact HasDerivAt.const_sub x (hasDerivAt_id' (0:ℝ))
  have hout : HasDerivAt F v (x-(0:ℝ)) := by simpa only [sub_zero] using hv
  have hg : HasDerivAt G (-v) 0 := by
    simpa only [G,Function.comp_def,mul_neg,mul_one] using hout.comp 0 hin
  obtain ⟨z,hz,hgrow⟩ := Backward.increase hxpos hg (neg_pos.mpr hneg)
  change F (x-0) < F (x-z) at hgrow
  rw [sub_zero] at hgrow
  exact hgrow.not_ge (hm (show x-z ∈ Icc 0 t from
    ⟨sub_nonneg.mpr hz.2,(sub_le_self x hz.1.le).trans hx.2⟩))

/-- A rescaled energy on one closed prefix of the tube. The inputs
are the actual derivative inequality and coercivity, rather than the
conclusion that a barrier has already improved. -/
structure R41EnergyBudget (N t κ : ℝ) (d : ℝ → ℝ) where
  F : ℝ → ℝ
  c : ℝ
  A : ℝ
  B : ℝ
  E : ℝ
  hc : 0 < c
  hAB : A ≤ κ*B
  margin : B+E ≤ c/4
  cont : ContinuousOn F (Icc 0 t)
  initial : F 0 ≤ B
  differential : ∀ r ∈ Ioc 0 t, ∃ v : ℝ, HasDerivAt F v r ∧
    κ*F r-A ≤ (N-r)*(-v)
  coercive : ∀ r ∈ Icc 0 t, c * (d r)^2 ≤ F r+E

theorem R41EnergyBudget.improves {N t κ : ℝ} {d : ℝ → ℝ}
    (q : R41EnergyBudget N t κ d) (hκ : 0 < κ) (htN : t < N) :
    ∀ r ∈ Icc 0 t, d r ≤ 1/2 := by
  have hF := r41_forward_barrier (F := q.F) q.cont q.initial (fun r hr hgt => by
    obtain ⟨v,hv,hb⟩ := q.differential r hr
    have hp : 0 < κ*q.F r-q.A :=
      sub_pos.mpr (q.hAB.trans_lt (mul_lt_mul_of_pos_left hgt hκ))
    have hn := hp.trans_le hb
    have hs : 0 < N-r := sub_pos.mpr (hr.2.trans_lt htN)
    have hv' : 0 < -v := pos_of_mul_pos_right hn hs.le
    exact ⟨v,hv,neg_pos.mp hv'⟩)
  intro r hr
  have hFE : q.F r + q.E ≤ q.B + q.E := by linarith [hF r hr]
  have hh := (q.coercive r hr).trans (hFE.trans q.margin)
  have hsq : d r^2 ≤ (1/2:ℝ)^2 := by
    apply (mul_le_mul_iff_of_pos_left q.hc).mp
    linarith
  by_contra! h
  nlinarith

/-- The weighted stable-in-backward-time hyperbolic coordinate has
a strict barrier estimate, without a separate improper-integral
construction of that coordinate. -/
theorem r41_plus_improves {t ω : ℝ} (hω : 0 < ω) (y : ℝ → ℝ)
    (hc : ContinuousOn y (Icc 0 t)) (h0 : y 0 = 0)
    (hd : ∀ r ∈ Ioc 0 t, ∃ b e : ℝ, 0 ≤ b ∧ |e| ≤ ω/4 ∧
      HasDerivAt y (-(ω+b)*y r+e) r) :
    ∀ r ∈ Icc 0 t, |y r| ≤ 1/2 := by
  have hF : ∀ r ∈ Icc 0 t, y r^2 ≤ 1/4 := by
    apply r41_forward_barrier (F := fun r => y r ^ 2) (hc.pow 2) (by rw [h0]; norm_num)
    intro r hr hgt
    obtain ⟨b,e,hb,he,hy⟩ := hd r hr
    have ha : 1/2 < |y r| := by
      by_contra! h
      have hh := pow_le_pow_left₀ (abs_nonneg (y r)) h 2
      rw [sq_abs] at hh
      linarith
    have he' : y r*e ≤ |y r| * (ω/4) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact
        mul_le_mul_of_nonneg_left he (abs_nonneg _))
    have hgap : (1/4:ℝ) * |y r| < y r^2 := by
      have h := mul_lt_mul_of_pos_right (show (1/4:ℝ) < |y r| by linarith)
        (show 0 < |y r| by linarith)
      rw [← pow_two,sq_abs] at h
      exact h
    have hgap' := mul_lt_mul_of_pos_left hgap hω
    refine ⟨(-(ω+b)*y r+e)*y r+y r*(-(ω+b)*y r+e),?_,?_⟩
    · have hder := hy.fun_pow' 2
      norm_num [Finset.sum_range_succ] at hder
      convert hder using 1
      ring
    · nlinarith only [hgap',he',mul_nonneg hb (sq_nonneg (y r))]
  intro r hr
  by_contra! h
  have hh := mul_lt_mul_of_pos_right h (show 0 < |y r| by linarith)
  rw [← pow_two,sq_abs] at hh
  nlinarith [hF r hr]

/-- Directly assemble the two energy budgets and both weighted
hyperbolic equations into the already verified finite-tube shooting
theorem. The analytic budgets on the actual PDE path still have to
be supplied. In particular this is not an unconditional blowup theorem. -/
theorem r41_joint_tube_shooting (L N ω : ℝ) (hL : 0 < L) (hLN : L < N) (hω : 0 < ω)
    (u d₁ d₂ y : ℝ → ℝ → ℝ)
    (hdep : Backward.SegmentDependence (fun (_ : ℝ) t => t ≤ L+1) u)
    (hcu : ∀ a ∈ Icc (-1:ℝ) 1, Continuous (u a))
    (hc₁ : ∀ a ∈ Icc (-1:ℝ) 1, Continuous (d₁ a))
    (hc₂ : ∀ a ∈ Icc (-1:ℝ) 1, Continuous (d₂ a))
    (hcy : ∀ a ∈ Icc (-1:ℝ) 1, Continuous (y a))
    (hi : ∀ a ∈ Icc (-1:ℝ) 1, u a 0 = a)
    (hinit₁ : ∀ a ∈ Icc (-1:ℝ) 1, d₁ a 0 < 1)
    (hinit₂ : ∀ a ∈ Icc (-1:ℝ) 1, d₂ a 0 < 1)
    (hy0 : ∀ a ∈ Icc (-1:ℝ) 1, y a 0 = 0)
    (hbudget : ∀ a ∈ Icc (-1:ℝ) 1, ∀ t ∈ Icc 0 L,
      (∀ r ∈ Icc 0 t, max |u a r| (max (d₁ a r) (max (d₂ a r) |y a r|)) ≤ 1) →
      Nonempty (R41EnergyBudget N t (9/16) (d₁ a)) ∧
      Nonempty (R41EnergyBudget N t (61/96) (d₂ a)))
    (hplus : ∀ a ∈ Icc (-1:ℝ) 1, ∀ t ∈ Icc 0 L,
      (∀ r ∈ Icc 0 t, max |u a r| (max (d₁ a r) (max (d₂ a r) |y a r|)) ≤ 1) →
      ∀ r ∈ Ioc 0 t, ∃ b e : ℝ, 0 ≤ b ∧ |e| ≤ ω/4 ∧
        HasDerivAt (y a) (-(ω+b)*y a r+e) r)
    (hminus : ∀ a ∈ Icc (-1:ℝ) 1, ∀ t ∈ Icc 0 L,
      (∀ r ∈ Icc 0 t, max |u a r| (max (d₁ a r) (max (d₂ a r) |y a r|)) ≤ 1) →
      |u a t| = 1 → ∃ b e : ℝ, b ≤ ω/4 ∧ |e| ≤ ω/4 ∧
        HasDerivAt (u a) ((ω-b)*u a t+e) t) :
    ∃ a ∈ Icc (-1:ℝ) 1, ∀ t ∈ Icc 0 L,
      max |u a t| (max (d₁ a t) (max (d₂ a t) |y a t|)) ≤ 1 := by
  let other : ℝ → ℝ → ℝ := fun a r => max (d₁ a r) (max (d₂ a r) |y a r|)
  have hother : ∀ a ∈ Icc (-1:ℝ) 1, Continuous (other a) :=
    fun a ha => (hc₁ a ha).max ((hc₂ a ha).max (hcy a ha).abs)
  have h0 : ∀ a ∈ Icc (-1:ℝ) 1, other a 0 < 1 := by
    intro a ha
    dsimp [other]
    rw [hy0 a ha,abs_zero]
    exact max_lt (hinit₁ a ha) (max_lt (hinit₂ a ha) zero_lt_one)
  refine finite_tube_shooting L hL u other hdep hcu hother hi h0 ?_ ?_
  · intro a ha t ht hp
    obtain ⟨⟨q₁⟩,⟨q₂⟩⟩ := hbudget a ha t ht hp
    have htn := ht.2.trans_lt hLN
    have h₁ := q₁.improves (by norm_num) htn t ⟨ht.1,le_rfl⟩
    have h₂ := q₂.improves (by norm_num) htn t ⟨ht.1,le_rfl⟩
    have h₃ := r41_plus_improves hω (y a) (hcy a ha).continuousOn
      (hy0 a ha) (hplus a ha t ht hp) t ⟨ht.1,le_rfl⟩
    exact (max_le h₁ (max_le h₂ h₃)).trans_lt (by norm_num)
  · intro a ha t ht hp habs
    obtain ⟨b,e,hb,he,hd⟩ := hminus a ha t ht hp habs
    refine ⟨_,hd,?_⟩
    have hq : u a t = 1 ∨ u a t = -1 := by
      rcases le_total 0 (u a t) with h|h
      · left; rwa [abs_of_nonneg h] at habs
      · right; rw [abs_of_nonpos h] at habs; linarith
    rcases hq with h|h <;> rw [h] <;>
      linarith only [hω,hb,(abs_le.mp he).1,(abs_le.mp he).2]

#print axioms r41_projected_error
#print axioms r41_forward_barrier
#print axioms R41EnergyBudget.improves
#print axioms r41_plus_improves
#print axioms r41_joint_tube_shooting
end HBL.V7.Item50
end


/-! R42: directly reuse the true radial Volterra gap on the positive
slice. A single negative vector transfers that gap to the hyperbolic
constraints. No completeness of the transferred sine modes, nor any
new compactness argument, is required for this coercivity step. -/
noncomputable section
open scoped RealInnerProductSpace

namespace HBL.V7.Item50
open HBL.L2Kernel HBL.Modulation.AffineTail HBL.Modulation.Monopole
local notation "Xr" => RealL2 halfLineMeasure

/-- Actual two-channel Hessian in the historical physical-energy
coordinates. The common factor 4π is restored by the physical form
identity. -/
def r42Q (u v : Xr) : ℝ :=
  inner ℝ (weightedVolterraAPlus u) u +
    inner ℝ (weightedVolterraAMinus v) v

def r42Pair (u v n₁ n₂ : Xr) : ℝ :=
  inner ℝ (weightedVolterraAPlus u) n₁ +
    inner ℝ (weightedVolterraAMinus v) n₂

theorem r42_positive_slice (u v : Xr)
    (h₀ : inner ℝ (weightedVolterraSineMode 0) u = 0)
    (h₁ : inner ℝ (weightedVolterraSineMode 1) u = 0)
    (h₂ : inner ℝ (weightedVolterraSineMode 0) v = 0) :
    (22/35:ℝ)*(‖u‖^2+‖v‖^2) ≤ r42Q u v := by
  have hp := weightedVolterraAPlus_tail_coercive u h₀ h₁
  have hm := weightedVolterraAMinus_tail_coercive v h₂
  unfold r42Q
  linarith only [hp, hm, mul_nonneg (by norm_num : (0:ℝ) ≤ 4/5-22/35) (sq_nonneg ‖v‖)]

private theorem r42_Qsub (u v n₁ n₂ : Xr) (k : ℝ) :
    r42Q (u-k • n₁) (v-k • n₂) =
      r42Q u v-2*k*r42Pair u v n₁ n₂+k^2*r42Q n₁ n₂ := by
  have h₁ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    weightedVolterraAPlus_selfAdjoint
  have h₂ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    weightedVolterraAMinus_selfAdjoint
  have h₁' : inner ℝ (weightedVolterraAPlus n₁) u =
      inner ℝ (weightedVolterraAPlus u) n₁ := by
    exact (h₁ n₁ u).trans (real_inner_comm _ _)
  have h₂' : inner ℝ (weightedVolterraAMinus n₂) v =
      inner ℝ (weightedVolterraAMinus v) n₂ := by
    exact (h₂ n₂ v).trans (real_inner_comm _ _)
  simp only [r42Q,r42Pair,map_sub,map_smul,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,h₁',h₂']
  ring

private theorem r42_norm_sub_bound (u n : Xr) (k : ℝ) :
    ‖u‖^2 ≤ 2*‖u-k • n‖^2+2*k^2*‖n‖^2 := by
  let w := u-k • n
  have hn : ‖u‖ ≤ ‖w‖+|k| * ‖n‖ := by
    have h := norm_add_le w (k • n)
    rw [show w+k • n=u by dsimp [w]; abel,norm_smul,Real.norm_eq_abs] at h
    exact h
  calc
    _ ≤ (‖w‖+|k| * ‖n‖)^2 := pow_le_pow_left₀ (norm_nonneg u) hn 2
    _ ≤ 2*‖w‖^2+2*(|k| * ‖n‖)^2 := by
      nlinarith only [sq_nonneg (‖w‖-|k| * ‖n‖)]
    _ = _ := by
      rw [mul_pow,sq_abs]
      dsimp [w]
      ring

private theorem r42_young (δ k e : ℝ) (hd : 0 < δ) :
    (δ/2)*k^2 ≤ δ*k^2+2*k*e+(2/δ)*e^2 := by
  have he : δ*(2/δ)=2 := by field_simp
  apply (mul_le_mul_iff_of_pos_left hd).mp
  calc
    _ ≤ δ*(δ*k^2+2*k*e)+2*e^2 := by
      nlinarith only [sq_nonneg (δ*k+2*e)]
    _ = δ*(δ*k^2+2*k*e)+δ*((2/δ)*e^2) := by rw [← mul_assoc,he]
    _ = _ := by ring

/-- The negative direction can be any genuinely negative radial
two-channel vector in the zero-mode slice. In application it is the
kernel-orthogonal part of e₊-e₋ or e₊+e₋ with the correct sign.
This lemma supplies the quantitative hyperbolic coercivity from the
verified positive slice, but does not construct that eigenpair. -/
theorem r42_negative_direction_coercivity (n₁ n₂ : Xr)
    (hn₁ : inner ℝ (weightedVolterraSineMode 1) n₁ = 0)
    (hn₂ : inner ℝ (weightedVolterraSineMode 0) n₂ = 0)
    (hneg : r42Q n₁ n₂ < 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u v : Xr,
      inner ℝ (weightedVolterraSineMode 1) u = 0 →
      inner ℝ (weightedVolterraSineMode 0) v = 0 →
      c*(‖u‖^2+‖v‖^2) ≤ r42Q u v + C*(r42Pair u v n₁ n₂)^2 := by
  let δ : ℝ := -r42Q n₁ n₂
  have hd : 0 < δ := neg_pos.mpr hneg
  let R : ℝ := ‖n₁‖^2+‖n₂‖^2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let c : ℝ := min (11/35) (δ/(4*(1+R)))
  have hc : 0 < c := lt_min (by norm_num) (div_pos hd (by positivity))
  have hc₀ : 2*c ≤ 22/35 := by
    have h : c ≤ 11/35 := min_le_left _ _
    linarith
  have hcR : 2*c*R ≤ δ/2 := by
    have h : c ≤ δ/(4*(1+R)) := min_le_right _ _
    have hh := (le_div_iff₀ (show 0 < 4*(1+R) by positivity)).mp h
    nlinarith only [hh,hc.le]
  have hnegcoord : inner ℝ (weightedVolterraSineMode 0) n₁ ≠ 0 := by
    intro h
    have hg := r42_positive_slice n₁ n₂ h hn₁ hn₂
    have hp : 0 ≤ (22/35:ℝ)*(‖n₁‖^2+‖n₂‖^2) := by positivity
    exact hneg.not_ge (hp.trans hg)
  refine ⟨c,2/δ,hc,div_pos (by norm_num) hd,?_⟩
  intro u v hu hv
  let k : ℝ := inner ℝ (weightedVolterraSineMode 0) u /
    inner ℝ (weightedVolterraSineMode 0) n₁
  let w₁ := u-k • n₁
  let w₂ := v-k • n₂
  let e := r42Pair u v n₁ n₂
  have hzero : inner ℝ (weightedVolterraSineMode 0) w₁ = 0 := by
    dsimp [w₁]
    rw [inner_sub_right,real_inner_smul_right]
    dsimp [k]
    rw [div_mul_cancel₀ _ hnegcoord,sub_self]
  have horth₁ : inner ℝ (weightedVolterraSineMode 1) w₁ = 0 := by
    dsimp [w₁]
    rw [inner_sub_right,real_inner_smul_right,hu,hn₁,mul_zero,sub_zero]
  have horth₂ : inner ℝ (weightedVolterraSineMode 0) w₂ = 0 := by
    dsimp [w₂]
    rw [inner_sub_right,real_inner_smul_right,hv,hn₂,mul_zero,sub_zero]
  have hg := r42_positive_slice w₁ w₂ hzero horth₁ horth₂
  have hform : r42Q w₁ w₂ = r42Q u v-2*k*e-δ*k^2 := by
    dsimp [w₁,w₂,e,δ]
    rw [r42_Qsub]
    ring
  have hn : ‖u‖^2+‖v‖^2 ≤ 2*(‖w₁‖^2+‖w₂‖^2)+2*k^2*R := by
    dsimp [w₁,w₂,R]
    linarith only [r42_norm_sub_bound u n₁ k,r42_norm_sub_bound v n₂ k]
  have hy := r42_young δ k e hd
  have hw : c*(‖u‖^2+‖v‖^2) ≤
      (22/35:ℝ)*(‖w₁‖^2+‖w₂‖^2)+(δ/2)*k^2 := by
    calc
      _ ≤ c*(2*(‖w₁‖^2+‖w₂‖^2)+2*k^2*R) :=
        mul_le_mul_of_nonneg_left hn hc.le
      _ = (2*c)*(‖w₁‖^2+‖w₂‖^2)+(2*c*R)*k^2 := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right hc₀ (by positivity))
        (mul_le_mul_of_nonneg_right hcR (sq_nonneg k))
  change c*(‖u‖^2+‖v‖^2) ≤ r42Q u v+(2/δ)*e^2
  linarith only [hw,hg,hform,hy]

#print axioms r42_positive_slice
#print axioms r42_negative_direction_coercivity
end HBL.V7.Item50
end


/-! R43: bounded positive compact Birman--Schwinger crossing.
This theorem uses the standard compact-operator Fredholm alternative
and Rayleigh quotient theorem in pinned Mathlib. The physical family
D(D^2+ω^2)^(-1), its square root, and its compactness are constructed
on paper in Original50_R43_Hyperbolic_CN.md, not assumed verified. -/
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace HBL.V7.Item50

theorem r43_positive_norm_in_spectrum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (T : E →L[ℝ] E) (hp : T.IsPositive) :
    ‖T‖ ∈ spectrum ℝ T := by
  by_contra h
  have hr : algebraMap ℝ ℝ ‖T‖ ∈ resolventSet ℝ T := by
    simpa only [spectrum,Set.mem_compl_iff,not_not,Algebra.algebraMap_self, RingHom.id_apply] using h
  obtain ⟨ε,hε,hb⟩ := T.rayleighQuotient_le_of_norm_mem_resolventSet hr
  have hn (x : E) : 0 ≤ T.rayleighQuotient x := by
    change 0 ≤ inner ℝ (T x) x / ‖x‖^2
    exact div_nonneg (hp.inner_nonneg_left x) (sq_nonneg _)
  have hu : ∀ x : E, |T.rayleighQuotient x| ≤ ‖T‖-ε := by
    intro x
    rw [abs_of_nonneg (hn x)]
    exact hb x
  have hsup : (⨆ x : E, |T.rayleighQuotient x|) ≤ ‖T‖-ε := ciSup_le hu
  rw [← T.norm_eq_iSup_rayleighQuotient hp.isSymmetric] at hsup
  linarith

/-- The crossing produces an actual nonzero eigenvector. The family
hypotheses contain compactness, positivity, continuity and two strict
norm inequalities, but do not contain spectral existence. -/
theorem r43_compact_positive_crossing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (C : ℝ → E →L[ℝ] E) {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    (hc : ContinuousOn C (Icc lo hi))
    (hk : ∀ w ∈ Icc lo hi, IsCompactOperator (C w))
    (hp : ∀ w ∈ Icc lo hi, (C w).IsPositive)
    (hl : 1 < ‖C lo‖) (hh : ‖C hi‖ < 1) :
    ∃ w ∈ Icc lo hi, 0 < w ∧ ∃ z : E, z ≠ 0 ∧ C w z = z := by
  have hmem : (1:ℝ) ∈ Icc ‖C hi‖ ‖C lo‖ := ⟨hh.le,hl.le⟩
  obtain ⟨w,hw,hn⟩ := intermediate_value_Icc' hle hc.norm hmem
  have hs := r43_positive_norm_in_spectrum (C w) (hp w hw)
  change ‖C w‖ = 1 at hn
  rw [hn] at hs
  have he := ((hk w hw).hasEigenvalue_iff_mem_spectrum (by norm_num : (1:ℝ) ≠ 0)).mpr hs
  obtain ⟨z,hz,hne⟩ := he.exists_hasEigenvector
  refine ⟨w,hw,hlo.trans_le hw.1,z,hne,?_⟩
  simp only [Module.End.mem_genEigenspace_one,one_smul] at hz
  exact hz

#print axioms r43_positive_norm_in_spectrum
#print axioms r43_compact_positive_crossing
end HBL.V7.Item50
end


/-! R44: use the actual historical Volterra kernel to control the
exterior derivative coordinate in the localized first-order energy.
The tail estimate is on the real kernel L2 space. It is not a
postulated compactness or a new positive-slice axiom. -/
noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace HBL.V7.Item50
open HBL.L2Kernel HBL.Modulation.AffineTail HBL.Modulation.Monopole

def r44TailKernel (R r t : ℝ) : ℝ :=
  if R < r then weightedVolterraKernel r t else 0

private theorem r44TailKernel_meas (R : ℝ) :
    Measurable (Function.uncurry (r44TailKernel R)) := by
  unfold r44TailKernel Function.uncurry
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    weightedVolterraKernel_measurable measurable_const

theorem r44TailKernel_memLp (R : ℝ) :
    MemLp (Function.uncurry (r44TailKernel R)) 2
      (halfLineMeasure.prod halfLineMeasure) := by
  apply weightedVolterraKernel_memLp.mono'
    (r44TailKernel_meas R).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs]
  change |r44TailKernel R z.1 z.2| ≤ weightedVolterraKernel z.1 z.2
  by_cases h : R < z.1
  · simp [r44TailKernel,h,abs_of_nonneg (weightedVolterraKernel_nonneg z.1 z.2)]
  · simp [r44TailKernel,h,weightedVolterraKernel_nonneg z.1 z.2]

private theorem r44_tail_row (R r : ℝ) (hr : 0 < r) :
    (∫ t : ℝ, r44TailKernel R r t ^ 2 ∂halfLineMeasure) =
      if R < r then freeGreenMajorant r else 0 := by
  by_cases h : R < r
  · simp only [r44TailKernel,h,ite_true,pow_two]
    rw [weightedVolterraKernel_overlap r r hr hr]
    unfold weightedFreeGreen freeGreenMajorant
    rw [min_self,abs_of_pos hr]
    ring
  · simp [r44TailKernel,h]

/-- The squared Hilbert--Schmidt mass of the actual exterior-output
Volterra kernel is bounded by the integral of r^(-3) on (R,∞). -/
theorem r44_tail_kernel_norm_sq (R : ℝ) (hR : 0 < R) :
    ‖(r44TailKernel_memLp R).toLp (Function.uncurry (r44TailKernel R))‖^2 ≤
      1/(2*R^2) := by
  let μ := halfLineMeasure
  let k := (r44TailKernel_memLp R).toLp (Function.uncurry (r44TailKernel R))
  have hi : Integrable (fun z : ℝ × ℝ => r44TailKernel R z.1 z.2 ^ 2)
      (μ.prod μ) :=
    (memLp_two_iff_integrable_sq (r44TailKernel_meas R).aestronglyMeasurable).mp
      (r44TailKernel_memLp R)
  have hnorm : ‖k‖^2 =
      ∫ z : ℝ × ℝ, r44TailKernel R z.1 z.2 ^ 2 ∂(μ.prod μ) := by
    rw [← real_inner_self_eq_norm_sq k,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(r44TailKernel_memLp R).coeFn_toLp] with z hz
    change inner ℝ (k z) (k z) = r44TailKernel R z.1 z.2 ^ 2
    rw [hz]
    simp [Function.uncurry,Real.norm_eq_abs,sq_abs]
  change ‖k‖^2 ≤ _
  rw [hnorm,integral_prod _ hi]
  have he : (fun r : ℝ => ∫ t : ℝ, r44TailKernel R r t ^ 2 ∂μ) =ᵐ[μ]
      (Ioi R).indicator freeGreenMajorant := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    rw [r44_tail_row R r hr]
    by_cases h : R < r <;> simp [Set.indicator,Set.mem_Ioi,h]
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioi]
  change (∫ r in Ioi R, freeGreenMajorant r
    ∂(volume.restrict (Ioi (0:ℝ)))) ≤ _
  rw [Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hR.le)]
  have hg : IntegrableOn (fun r : ℝ => r^(-3:ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  calc
    _ ≤ ∫ r in Ioi R, r^(-3:ℝ) := by
      apply integral_mono_ae freeGreenMajorant_integrable.integrableOn hg
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have hp : 0 < t := hR.trans ht
      rw [freeGreenMajorant,abs_of_pos hp,Real.rpow_neg hp.le,
        show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      have hden : 0 < 1+t^2 := by positivity
      have hpos : 0 < (1+t^2)^2 := sq_pos_of_pos hden
      have htp : 0 < t^3 := pow_pos hp 3
      calc
        _ = t / (1+t^2)^2 := by
          rw [div_eq_mul_inv,inv_pow]
        _ ≤ (t^3)⁻¹ := by
          apply (div_le_iff₀ hpos).2
          rw [inv_mul_eq_div]
          apply (le_div_iff₀ htp).2
          nlinarith [sq_nonneg (t^2),sq_nonneg t]
        _ = _ := rfl
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (a := -3) (by norm_num) hR,
        show (-3:ℝ)+1 = -2 by norm_num,Real.rpow_neg hR.le,Real.rpow_two]
      field_simp [hR.ne']

/-- The true exterior-support estimate for the historical radial
gradient-coordinate Volterra operator. No regularity or decay of
the input is assumed beyond L2 and its stated support. -/
theorem r44_volterra_exterior (R : ℝ) (hR : 0 < R)
    (f : RealL2 halfLineMeasure)
    (hf : ∀ᵐ t ∂halfLineMeasure, t ≤ R → f t = 0) :
    ‖weightedVolterraOperator f‖^2 ≤ (1/(2*R^2))*‖f‖^2 := by
  let k := (r44TailKernel_memLp R).toLp (Function.uncurry (r44TailKernel R))
  have he : weightedVolterraOperator f = operator k f := by
    apply Lp.ext
    have h1 := operator_toLp_ae_eq_integral weightedVolterraKernel
      weightedVolterraKernel_memLp f
    have h2 := operator_toLp_ae_eq_integral (r44TailKernel R)
      (r44TailKernel_memLp R) f
    change ((weightedVolterraOperator f : RealL2 halfLineMeasure) : ℝ → ℝ)
      =ᵐ[halfLineMeasure] (operator k f : ℝ → ℝ)
    filter_upwards [h1,h2] with r h1r h2r
    change (weightedVolterraOperator f) r =
      ∫ t : ℝ, weightedVolterraKernel r t * f t ∂halfLineMeasure at h1r
    change (operator k f) r =
      ∫ t : ℝ, r44TailKernel R r t * f t ∂halfLineMeasure at h2r
    rw [h1r,h2r]
    apply integral_congr_ae
    filter_upwards [hf] with t ht
    by_cases hr : R < r
    · simp [r44TailKernel,hr]
    · by_cases hs : t < r
      · have hzero := ht (hs.le.trans (le_of_not_gt hr))
        simp [hzero]
      · simp [r44TailKernel,hr,weightedVolterraKernel,hs]
  rw [he]
  have hn : ‖operator k f‖ ≤ ‖k‖*‖f‖ :=
    ((operator k).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (operator_norm_le k) (norm_nonneg f))
  calc
    _ ≤ (‖k‖*‖f‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = ‖k‖^2*‖f‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (r44_tail_kernel_norm_sq R hR) (sq_nonneg _)

#print axioms r44_tail_kernel_norm_sq
#print axioms r44_volterra_exterior
end HBL.V7.Item50
end


/-! R45: integrate the exact free resolvent filter in the true frequency
measure. No constant evaluation, Fourier basis completeness or
postulated high-frequency coercivity is needed for this integral step.
The interacting resolvent bounds and physical Fourier identification are
separate analytic inputs. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50

def r45Base (k : ℕ) (t : ℝ) : ℝ := ((1+t^2)⁻¹)^(k+1)

def r45Filter (k : ℕ) (a lam : ℝ) : ℝ :=
  (a^2/(lam^2+a^2))^(k+1)

def r45Constant (k : ℕ) : ℝ :=
  ∫ t in Ioi (0:ℝ), r45Base k t

private theorem r45Base_integrable (k : ℕ) : Integrable (r45Base k) := by
  apply integrable_inv_one_add_sq.mono'
  · unfold r45Base
    fun_prop
  · filter_upwards with t
    have hp : 0 < 1+t^2 := by positivity
    have hb : 0 ≤ (1+t^2)⁻¹ := inv_nonneg.mpr hp.le
    have h1 : (1+t^2)⁻¹ ≤ 1 := by
      rw [← one_div]
      exact (div_le_iff₀ hp).2 (by linarith [sq_nonneg t])
    unfold r45Base
    rw [Real.norm_of_nonneg (pow_nonneg hb _),pow_succ]
    exact mul_le_of_le_one_left hb (pow_le_one₀ hb h1)

theorem r45_constant_positive (k : ℕ) : 0 < r45Constant k := by
  unfold r45Constant
  rw [integral_pos_iff_support_of_nonneg (fun t => by unfold r45Base; positivity)
    (r45Base_integrable k).integrableOn]
  have h : Function.support (r45Base k) = univ := by
    ext t
    simp only [Function.mem_support,mem_univ,iff_true]
    unfold r45Base
    exact pow_ne_zero _ (inv_ne_zero (by positivity))
  rw [h,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioi]
  simp

private theorem r45_filter_scale (k : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ) :
    r45Filter k a lam = r45Base k (a⁻¹*lam) := by
  unfold r45Filter r45Base
  congr 1
  have h1 : lam^2+a^2 ≠ 0 := by positivity
  have h2 : 1+(a⁻¹*lam)^2 ≠ 0 := by positivity
  field_simp [ha.ne',h1,h2]
  ring

/-- Exact positive frequency integral, including the zero frequency.
The constant need not be evaluated. -/
theorem r45_filter_integral (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∫ lam in Ioi (0:ℝ), r45Filter k a lam) = a*r45Constant k := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simp [r45Filter]
  · simp_rw [r45_filter_scale k a h]
    rw [integral_comp_mul_left_Ioi (r45Base k) 0 (inv_pos.mpr h),
      inv_inv,mul_zero,smul_eq_mul]
    rfl

theorem r45_filter_integrable (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (r45Filter k a) (Ioi (0:ℝ)) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    have he : r45Filter k 0 = (fun _ : ℝ => 0) := by
      funext t
      simp [r45Filter]
    rw [he]
    change Integrable (0 : ℝ → ℝ) (volume.restrict (Ioi (0:ℝ)))
    simp
  · by_contra hn
    have he := r45_filter_integral k a ha
    rw [integral_undef hn] at he
    exact (mul_pos h (r45_constant_positive k)).ne' he.symm

/-- Genuine frequency-space Fubini identity for any nonnegative spectral
density w. In three dimensions a(ξ)=|ξ|² and w(ξ)=|ξ|²|v̂(ξ)|² give the
full integrated free-filter gradient energy. The result uses actual
Bochner integrals, including their integrability, not a supplied
spectral-sum identity. -/
theorem r45_integrated_filter {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (k : ℕ) (a w : X → ℝ)
    (ha : Measurable a) (hw : Measurable w)
    (han : ∀ x, 0 ≤ a x) (hwn : ∀ x, 0 ≤ w x)
    (hi : Integrable (fun x => w x*a x) μ) :
    Integrable (fun z : X × ℝ => w z.1*r45Filter k (a z.1) z.2)
      (μ.prod (volume.restrict (Ioi (0:ℝ)))) ∧
    (∫ lam in Ioi (0:ℝ), ∫ x, w x*r45Filter k (a x) lam ∂μ) =
      r45Constant k * ∫ x, w x*a x ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let f : X × ℝ → ℝ := fun z => w z.1*r45Filter k (a z.1) z.2
  have hm : Measurable f := by
    unfold f r45Filter
    fun_prop
  have hp (x : X) (t : ℝ) : 0 ≤ f (x,t) := by
    dsimp [f,r45Filter]
    exact mul_nonneg (hwn x) (pow_nonneg (div_nonneg (sq_nonneg _) (by positivity)) _)
  have hr (x : X) : (∫ t, f (x,t) ∂ν) =
      r45Constant k * (w x*a x) := by
    change (∫ t in Ioi (0:ℝ), w x*r45Filter k (a x) t) = _
    rw [integral_const_mul,r45_filter_integral k (a x) (han x)]
    ring
  have hf : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun x =>
        (r45_filter_integrable k (a x) (han x)).const_mul (w x)
    · apply (hi.const_mul (r45Constant k)).congr
      filter_upwards with x
      have he : (fun t => ‖f (x,t)‖) = fun t => f (x,t) :=
        funext fun t => Real.norm_of_nonneg (hp x t)
      rw [he,hr]
  refine ⟨hf,?_⟩
  change (∫ t, ∫ x, f (x,t) ∂μ ∂ν) = _
  rw [← integral_prod_symm _ hf,integral_prod _ hf]
  simp_rw [hr]
  rw [integral_const_mul]

#print axioms r45_constant_positive
#print axioms r45_filter_integral
#print axioms r45_filter_integrable
#print axioms r45_integrated_filter
end HBL.V7.Item50
end


/-! R46: the moving-frequency argument only differentiates a bounded
perturbation of the fixed free resolvent. Use actual Banach-algebra
inversion, rather than postulating a differentiable inverse or a
commutator of unbounded operators. -/
noncomputable section
namespace HBL.V7.Item50

section BanachAlgebra
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [HasSummableGeomSeries R] [NormOneClass R]

/-- The perturbative inverse is defined by the actual ring inverse.
For resolvents the multiplication is composition of bounded maps. -/
def r46Resolvent (T₀ B : R) : R :=
  T₀ * Ring.inverse (1-B*T₀)

omit [NormedAlgebra ℝ R] in
theorem r46_inverse_norm (X : R) (hX : ‖X‖ ≤ 1/2) :
    ‖Ring.inverse (1-X)‖ ≤ 2 := by
  have hlt : ‖X‖ < 1 := by linarith
  rw [← geom_series_eq_inverse X hlt]
  have h := tsum_geometric_le_of_norm_lt_one X hlt
  rw [norm_one,sub_self,zero_add] at h
  have hp : 0 < 1-‖X‖ := by linarith
  refine h.trans ?_
  rw [← one_div]
  apply (div_le_iff₀ hp).2
  linarith

omit [NormedAlgebra ℝ R] in
theorem r46_resolvent_norm (T₀ B : R) (h : ‖B*T₀‖ ≤ 1/2) :
    ‖r46Resolvent T₀ B‖ ≤ 2*‖T₀‖ := by
  unfold r46Resolvent
  calc
    _ ≤ ‖T₀‖*‖Ring.inverse (1-B*T₀)‖ := norm_mul_le _ _
    _ ≤ ‖T₀‖*2 := mul_le_mul_of_nonneg_left (r46_inverse_norm _ h) (norm_nonneg _)
    _ = _ := mul_comm _ _

omit [NormOneClass R] in
private theorem r46_inverse_hasDerivAt (F : ℝ → R) (dF : R) (s : ℝ)
    (U : Rˣ) (hu : (U:R) = F s) (h : HasDerivAt F dF s) :
    HasDerivAt (fun t => Ring.inverse (F t))
      (-( (↑U⁻¹:R)*dF*(↑U⁻¹:R))) s := by
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) U).comp_hasDerivAt_of_eq s h hu
  simpa only [Function.comp_def,neg_apply,
    ContinuousLinearMap.mulLeftRight_apply] using hd

omit [NormOneClass R] in
/-- The true derivative of the bounded perturbative resolvent. Only
B is differentiated; the free resolvent is fixed. No differentiation
of the unbounded free generator is used. -/
theorem r46_resolvent_derivative (T₀ : R) (B : ℝ → R) (dB : R) (s : ℝ)
    (hB : HasDerivAt B dB s) (hsmall : ‖B s*T₀‖ < 1) :
    HasDerivAt (fun t => r46Resolvent T₀ (B t))
      (r46Resolvent T₀ (B s)*dB*r46Resolvent T₀ (B s)) s := by
  let F : ℝ → R := fun t => 1-B t*T₀
  let U : Rˣ := Units.oneSub (B s*T₀) hsmall
  have hu : (U:R) = F s := rfl
  have hF : HasDerivAt F (-(dB*T₀)) s :=
    HasDerivAt.const_sub 1 (hB.mul_const T₀)
  have hd := (r46_inverse_hasDerivAt F (-(dB*T₀)) s U hu hF).const_mul T₀
  have hU : Ring.inverse (F s) = (↑U⁻¹:R) := by
    rw [← hu,Ring.inverse_unit]
  change HasDerivAt (fun t => T₀*Ring.inverse (F t))
    ((T₀*Ring.inverse (F s))*dB*(T₀*Ring.inverse (F s))) s
  rw [hU]
  convert hd using 1
  noncomm_ring

omit [NormOneClass R] in
/-- Apply the derivative directly to the actual finite-power filter;
the finite sum gives the differentiated factor at every position. -/
theorem r46_filter_derivative (T₀ : R) (B : ℝ → R) (dB : R)
    (s : ℝ) (ell : ℝ) (k : ℕ)
    (hB : HasDerivAt B dB s) (hsmall : ‖B s*T₀‖ < 1) :
    let T := r46Resolvent T₀ (B s)
    let F := 1-ell • T
    HasDerivAt (fun t => (1-ell • r46Resolvent T₀ (B t))^k)
      (∑ j ∈ Finset.range k, F^(k.pred-j)*(-(ell • (T*dB*T)))*F^j) s := by
  dsimp only
  have hd := r46_resolvent_derivative T₀ B dB s hB hsmall
  exact (HasDerivAt.const_sub 1 (hd.const_smul ell)).fun_pow' k

end BanachAlgebra

#print axioms r46_inverse_norm
#print axioms r46_resolvent_norm
#print axioms r46_resolvent_derivative
#print axioms r46_filter_derivative
end HBL.V7.Item50
end


/-! R47: exact covariance of the true physical Hartree potential and
its real nonlinear pairing. These identities use the actual
three-dimensional Haar measure, not an abstract invariance hypothesis.
They are used to differentiate relative energy in moving coordinates. -/
noncomputable section
open MeasureTheory
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

/-- The actual iterated inverse-square Hartree energy integral. -/
def r47Potential (v : Item14.Field) : ℝ :=
  (hartreeKappa/8) *
    ∫ x : Item14.X, (∫ y : Item14.X, Item14.densityRow v x y) * ‖v x‖^4

def r47RealPair (v q : Item14.Field) : ℝ :=
  ∫ x : Item14.X, (Item14.hartree v x).re*(q x).re +
    (Item14.hartree v x).im*(q x).im

theorem r47_potential_covariant (v : Item14.Field) (l g : ℝ) (hl : 0 < l) :
    r47Potential (Item14.scaled l g v) = r47Potential v := by
  have hdim : Module.finrank ℝ Item14.X = 3 := by simp [Item14.X]
  have hrow (x : Item14.X) :
      (∫ y : Item14.X, Item14.densityRow (Item14.scaled l g v) x y) =
        l * ∫ y : Item14.X, Item14.densityRow v (l • x) y := by
    simp_rw [Item14.density_scaled l g hl v x]
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg
      (volume : Measure Item14.X) (Item14.densityRow v (l • x)) l (hR := hl.le),
      hdim,smul_eq_mul]
    field_simp [hl.ne']
  have hdens (x : Item14.X) :
      ‖Item14.scaled l g v x‖^4 = l^2*‖v (l • x)‖^4 := by
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,
      Item14.scaled_norm_sq l g hl,mul_pow,pow_mul]
  unfold r47Potential
  simp_rw [hrow,hdens]
  have he (x : Item14.X) :
      (l*(∫ y : Item14.X, Item14.densityRow v (l • x) y)) *
        (l^2*‖v (l • x)‖^4) =
        l^3*((∫ y : Item14.X, Item14.densityRow v (l • x) y)*‖v (l • x)‖^4) := by ring
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg
    (volume : Measure Item14.X)
    (fun x => (∫ y : Item14.X, Item14.densityRow v x y)*‖v x‖^4)
    l (hR := hl.le),hdim,smul_eq_mul]
  field_simp [hl.ne']

/-- The nonlinear pairing, with the actual complex field and the real
duality used in energy differentiation, is invariant under the critical
dilation. No Sobolev differentiability is asserted by this identity. -/
theorem r47_pair_covariant (v q : Item14.Field) (l : ℝ) (hl : 0 < l) :
    r47RealPair (Item14.scaled l 0 v) (Item14.scaled l 0 q) =
      r47RealPair v q := by
  have hdim : Module.finrank ℝ Item14.X = 3 := by simp [Item14.X]
  have hp : Item14.phase 0 = 1 := by simp [Item14.phase]
  have hpoint (x : Item14.X) :
      (Item14.hartree (Item14.scaled l 0 v) x).re*(Item14.scaled l 0 q x).re +
      (Item14.hartree (Item14.scaled l 0 v) x).im*(Item14.scaled l 0 q x).im =
      l^3*((Item14.hartree v (l • x)).re*(q (l • x)).re +
        (Item14.hartree v (l • x)).im*(q (l • x)).im) := by
    rw [Item14.hartree_scale l 0 hl v x]
    have hc : (Real.sqrt l : ℂ) * (l:ℂ)^2 =
        ((Real.sqrt l*l^2 : ℝ):ℂ) := by push_cast; ring
    simp only [Item14.scaled,hp,one_mul,hc,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    have hs : (Real.sqrt l)^2 = l := Real.sq_sqrt hl.le
    -- Separate the real scale factor from the actual complex pairing.
    linear_combination
      (l^2*((Item14.hartree v (l • x)).re*(q (l • x)).re +
        (Item14.hartree v (l • x)).im*(q (l • x)).im))*hs
  unfold r47RealPair
  simp_rw [hpoint]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg
    (volume : Measure Item14.X)
    (fun x => (Item14.hartree v x).re*(q x).re+(Item14.hartree v x).im*(q x).im)
    l (hR := hl.le),hdim,smul_eq_mul]
  field_simp [hl.ne']

def r47RelativePotential (v q : Item14.Field) : ℝ :=
  r47Potential (v+q)-r47Potential v-r47RealPair v q

theorem r47_relative_covariant (v q : Item14.Field) (l : ℝ) (hl : 0 < l) :
    r47RelativePotential (Item14.scaled l 0 v) (Item14.scaled l 0 q) =
      r47RelativePotential v q := by
  have he : Item14.scaled l 0 v + Item14.scaled l 0 q =
      Item14.scaled l 0 (v+q) := by
    funext x
    simp only [Item14.scaled,Pi.add_apply,mul_add]
  unfold r47RelativePotential
  rw [he,r47_potential_covariant _ _ _ hl,r47_potential_covariant _ _ _ hl,
    r47_pair_covariant _ _ _ hl]

#print axioms r47_potential_covariant
#print axioms r47_pair_covariant
#print axioms r47_relative_covariant
end HBL.V7.Item50
end


/-! R48: actual one-dimensional radial kinetic and mass-flux integration
by parts on finite intervals. Both identities include the origin boundary
and use the real derivative theorem, not a supplied virial identity.
The half-line Sobolev extension and time evolution are in the paper note. -/
noncomputable section
open Set MeasureTheory
namespace HBL.V7.Item50

def r48KineticBoundary (u u₁ v v₁ v₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -v r*(u₁ r)^2/2-v₁ r*u₁ r*u r/2+v₂ r*(u r)^2/4

def r48KineticDensity (u u₁ u₂ v v₁ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(u₂ r)*(v r*u₁ r+v₁ r*u r/2)

def r48KineticMain (u u₁ v₁ v₃ : ℝ → ℝ) (r : ℝ) : ℝ :=
  v₁ r*(u₁ r)^2-v₃ r*(u r)^2/4

private theorem r48_kinetic_deriv (u u₁ u₂ v v₁ v₂ v₃ : ℝ → ℝ)
    (r : ℝ) (hu : HasDerivAt u (u₁ r) r) (hu₁ : HasDerivAt u₁ (u₂ r) r)
    (hv : HasDerivAt v (v₁ r) r) (hv₁ : HasDerivAt v₁ (v₂ r) r)
    (hv₂ : HasDerivAt v₂ (v₃ r) r) :
    HasDerivAt (r48KineticBoundary u u₁ v v₁ v₂)
      (r48KineticDensity u u₁ u₂ v v₁ r-r48KineticMain u u₁ v₁ v₃ r) r := by
  have h1 := (hv.neg.fun_mul (hu₁.fun_pow 2)).div_const 2
  have h2 := ((hv₁.fun_mul hu₁).fun_mul hu).div_const 2
  have h3 := (hv₂.fun_mul (hu.fun_pow 2)).div_const 4
  have h := (h1.fun_sub h2).fun_add h3
  simp only [Pi.neg_apply] at h
  unfold r48KineticBoundary r48KineticDensity r48KineticMain
  convert h using 1
  ring

/-- The actual radial free kinetic commutator on the smooth core.
Take the real and imaginary components separately, and add.
The identity contains no assumed integration-by-parts equality. -/
theorem r48_kinetic_integral (u u₁ u₂ v v₁ v₂ v₃ : ℝ → ℝ) (R : ℝ)
    (hu : ∀ r, HasDerivAt u (u₁ r) r)
    (hu₁ : ∀ r, HasDerivAt u₁ (u₂ r) r)
    (hv : ∀ r, HasDerivAt v (v₁ r) r)
    (hv₁ : ∀ r, HasDerivAt v₁ (v₂ r) r)
    (hv₂ : ∀ r, HasDerivAt v₂ (v₃ r) r)
    (cu₂ : Continuous u₂) (cv₃ : Continuous v₃)
    (hzero : u 0 = 0) (hvzero : v 0 = 0)
    (hend : u R = 0) (hend₁ : u₁ R = 0) :
    (∫ r in (0:ℝ)..R, r48KineticDensity u u₁ u₂ v v₁ r) =
      ∫ r in (0:ℝ)..R, r48KineticMain u u₁ v₁ v₃ r := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun r => (hu r).continuousAt
  have cu₁ : Continuous u₁ := continuous_iff_continuousAt.mpr fun r => (hu₁ r).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun r => (hv r).continuousAt
  have cv₁ : Continuous v₁ := continuous_iff_continuousAt.mpr fun r => (hv₁ r).continuousAt
  have c1 : Continuous (r48KineticDensity u u₁ u₂ v v₁) := by
    unfold r48KineticDensity
    fun_prop
  have c2 : Continuous (r48KineticMain u u₁ v₁ v₃) := by
    unfold r48KineticMain
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := R)
    (fun r _ => r48_kinetic_deriv u u₁ u₂ v v₁ v₂ v₃ r
      (hu r) (hu₁ r) (hv r) (hv₁ r) (hv₂ r))
    ((c1.sub c2).intervalIntegrable 0 R)
  have h0 : r48KineticBoundary u u₁ v v₁ v₂ 0 = 0 := by
    simp [r48KineticBoundary,hzero,hvzero]
  have hR : r48KineticBoundary u u₁ v v₁ v₂ R = 0 := by
    simp [r48KineticBoundary,hend,hend₁]
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable 0 R)
    (c2.intervalIntegrable 0 R),hR,h0,sub_zero] at h
  exact sub_eq_zero.mp h

def r48FluxBoundary (a a₁ b b₁ w : ℝ → ℝ) (r : ℝ) : ℝ :=
  w r*(a₁ r*b r-b₁ r*a r)

def r48FluxDensity (a a₂ b b₂ w : ℝ → ℝ) (r : ℝ) : ℝ :=
  w r*(a₂ r*b r-b₂ r*a r)

def r48FluxMain (a a₁ b b₁ w₁ : ℝ → ℝ) (r : ℝ) : ℝ :=
  w₁ r*(b₁ r*a r-a₁ r*b r)

private theorem r48_flux_deriv (a a₁ a₂ b b₁ b₂ w w₁ : ℝ → ℝ)
    (r : ℝ) (ha : HasDerivAt a (a₁ r) r) (ha₁ : HasDerivAt a₁ (a₂ r) r)
    (hb : HasDerivAt b (b₁ r) r) (hb₁ : HasDerivAt b₁ (b₂ r) r)
    (hw : HasDerivAt w (w₁ r) r) :
    HasDerivAt (r48FluxBoundary a a₁ b b₁ w)
      (r48FluxDensity a a₂ b b₂ w r-r48FluxMain a a₁ b b₁ w₁ r) r := by
  have h := hw.fun_mul ((ha₁.fun_mul hb).fun_sub (hb₁.fun_mul ha))
  unfold r48FluxBoundary r48FluxDensity r48FluxMain
  convert h using 1
  ring

/-- Real and imaginary parts of the radial Schrödinger mass flux.
This gives the actual sign of the free part of J' in R14. -/
theorem r48_mass_flux_integral (a a₁ a₂ b b₁ b₂ w w₁ : ℝ → ℝ) (R : ℝ)
    (ha : ∀ r, HasDerivAt a (a₁ r) r)
    (ha₁ : ∀ r, HasDerivAt a₁ (a₂ r) r)
    (hb : ∀ r, HasDerivAt b (b₁ r) r)
    (hb₁ : ∀ r, HasDerivAt b₁ (b₂ r) r)
    (hw : ∀ r, HasDerivAt w (w₁ r) r)
    (ca₂ : Continuous a₂) (cb₂ : Continuous b₂) (cw₁ : Continuous w₁)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (haR : a R = 0) (hbR : b R = 0) :
    (∫ r in (0:ℝ)..R, r48FluxDensity a a₂ b b₂ w r) =
      ∫ r in (0:ℝ)..R, r48FluxMain a a₁ b b₁ w₁ r := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun r => (ha r).continuousAt
  have cb : Continuous b := continuous_iff_continuousAt.mpr fun r => (hb r).continuousAt
  have ca₁ : Continuous a₁ := continuous_iff_continuousAt.mpr fun r => (ha₁ r).continuousAt
  have cb₁ : Continuous b₁ := continuous_iff_continuousAt.mpr fun r => (hb₁ r).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun r => (hw r).continuousAt
  have c1 : Continuous (r48FluxDensity a a₂ b b₂ w) := by
    unfold r48FluxDensity
    fun_prop
  have c2 : Continuous (r48FluxMain a a₁ b b₁ w₁) := by
    unfold r48FluxMain
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := R)
    (fun r _ => r48_flux_deriv a a₁ a₂ b b₁ b₂ w w₁ r
      (ha r) (ha₁ r) (hb r) (hb₁ r) (hw r))
    ((c1.sub c2).intervalIntegrable 0 R)
  have h0 : r48FluxBoundary a a₁ b b₁ w 0 = 0 := by
    simp [r48FluxBoundary,ha0,hb0]
  have hR : r48FluxBoundary a a₁ b b₁ w R = 0 := by
    simp [r48FluxBoundary,haR,hbR]
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable 0 R)
    (c2.intervalIntegrable 0 R),hR,h0,sub_zero] at h
  exact sub_eq_zero.mp h

#print axioms r48_kinetic_integral
#print axioms r48_mass_flux_integral
end HBL.V7.Item50
end


/-! R49: remove the global mass-tightness and radiation-trace
requirements. The physical bubble and its 1/r compensator are not
separately square integrable. Their difference is, with an explicit
bound obtained from the actual near/far kernel integrals above. -/
noncomputable section
open MeasureTheory Filter Set
namespace HBL.V7.Item50

def r49BubbleTail (L : ℝ) (x : Item14.X) : ℝ :=
  ‖x‖⁻¹ - (Real.sqrt (‖x‖^2+L^2))⁻¹

private theorem r49_tail_pointwise (L r : ℝ) (hL : 0 < L) (hr : 0 < r) :
    (r⁻¹-(Real.sqrt (r^2+L^2))⁻¹)^2 ≤
      nearKernelRadial L r+L^2*farKernelSquareRadial L r := by
  let a := Real.sqrt (r^2+L^2)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hasq : a^2 = r^2+L^2 := Real.sq_sqrt (by positivity)
  have hra : r ≤ a := by
    apply (sq_le_sq₀ hr.le ha.le).mp
    rw [hasq]
    linarith [sq_nonneg L]
  have har : a ≤ r+L := by
    apply (sq_le_sq₀ ha.le (by positivity : 0 ≤ r+L)).mp
    rw [hasq]
    nlinarith [mul_nonneg hr.le hL.le]
  have hnon : 0 ≤ r⁻¹-a⁻¹ := sub_nonneg.mpr (by
    simpa only [one_div] using one_div_le_one_div_of_le hr hra)
  change (r⁻¹-a⁻¹)^2 ≤ _
  by_cases h : r ≤ L
  · rw [nearKernelRadial,ite_eq_left h,farKernelSquareRadial,
      ite_eq_right (not_lt_of_ge h),mul_zero,add_zero]
    have hh : r⁻¹-a⁻¹ ≤ r⁻¹ := sub_le_self _ (inv_nonneg.mpr ha.le)
    have hs := pow_le_pow_left₀ hnon hh 2
    rwa [inv_pow] at hs
  · rw [nearKernelRadial,ite_eq_right h,farKernelSquareRadial,
      ite_eq_left (lt_of_not_ge h),zero_add]
    have hia : (r+L)⁻¹ ≤ a⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le ha har
    have hbound : r⁻¹-a⁻¹ ≤ L/r^2 := by
      calc
        _ ≤ r⁻¹-(r+L)⁻¹ := sub_le_sub_left hia _
        _ = L/(r*(r+L)) := by
          field_simp [hr.ne',show r+L ≠ 0 by positivity]
          ring
        _ ≤ L/r^2 := div_le_div_of_nonneg_left hL.le (sq_pos_of_pos hr)
          (by nlinarith [mul_nonneg hr.le hL.le])
    have hs := pow_le_pow_left₀ hnon hbound 2
    rw [div_pow,show (r^2)^2=r^4 by ring,div_eq_mul_inv] at hs
    exact hs

/-- A genuine physical L² estimate for the compensated bubble,
without assuming integrability of either uncompensated term. -/
theorem r49_compensated_bubble_mass (L : ℝ) (hL : 0 < L) :
    Integrable (fun x : Item14.X => (r49BubbleTail L x)^2) ∧
    (∫ x : Item14.X, (r49BubbleTail L x)^2) ≤ 8*Real.pi*L := by
  let F : Item14.X → ℝ := fun x => (r49BubbleTail L x)^2
  let G : Item14.X → ℝ := fun x =>
    nearKernelRadial L ‖x‖+L^2*farKernelSquareRadial L ‖x‖
  have hn := near_kernel_integrable L hL
  have ht := (far_kernel_square_integrable L hL).const_mul (L^2)
  have hG : Integrable G := hn.fun_add ht
  have hle : ∀ᵐ x : Item14.X ∂volume, F x ≤ G x := by
    filter_upwards [Measure.ae_ne (volume : Measure Item14.X) 0] with x hx
    exact r49_tail_pointwise L ‖x‖ hL (norm_pos_iff.mpr hx)
  have hm : Measurable F := by
    unfold F r49BubbleTail
    fun_prop
  have hF : Integrable F := hG.mono' hm.aestronglyMeasurable
    (hle.mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hx)
  refine ⟨hF,?_⟩
  change (∫ x, F x) ≤ _
  calc
    _ ≤ ∫ x, G x := integral_mono_ae hF hG hle
    _ = _ := by
      unfold G
      rw [integral_add hn ht,integral_const_mul,near_kernel_mass L hL,
        far_kernel_square_mass L hL]
      field_simp [hL.ne']
      ring

#print axioms r49_compensated_bubble_mass
end HBL.V7.Item50
end


/-! R50: the fixed R35/R41 exponents require different residual norms.
This replaces the unnecessarily stronger common 25/12 source order
in the analytical proof route; it is not an assertion that the
physical approximate orbit satisfies these two bounds. -/
noncomputable section
namespace HBL.V7.Item50

theorem r50_split_residual_budget (s C g d : ℝ) (hs : 1 ≤ s)
    (hC : 0 ≤ C)
    (hg : g ≤ C*s^(-(391/192):ℝ))
    (hd : d ≤ C*s^(-(511/256):ℝ)) :
    s^(65/32:ℝ)*g ≤ C*s^(-(1/192):ℝ) ∧
    s^(255/128:ℝ)*(g+d) ≤ 2*C*s^(-(1/256):ℝ) := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  have hg' : g ≤ C*s^(-(511/256):ℝ) :=
    hg.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)) hC)
  have hsum : g+d ≤ (2*C)*s^(-(511/256):ℝ) := by
    linarith only [hg',hd]
  constructor
  · calc
      _ ≤ s^(65/32:ℝ)*(C*s^(-(391/192):ℝ)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by
        rw [mul_left_comm,← Real.rpow_add hp,
          show (65/32:ℝ)+ -(391/192) = -(1/192) by norm_num]
  · calc
      _ ≤ s^(255/128:ℝ)*((2*C)*s^(-(511/256):ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
        rw [mul_left_comm,← Real.rpow_add hp,
          show (255/128:ℝ)+ -(511/256) = -(1/256) by norm_num]

#print axioms r50_split_residual_budget
end HBL.V7.Item50
end


/-! R51: cancel the compactly supported leading forcing directly in
the relative energy instead of constructing a static elliptic inverse
for that forcing. The exact cancellation is in a real Hilbert space;
the physical source envelopes and actual path must still be supplied. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HBL.V7.Item50

/-- The core forcing is removed from the energy derivative by adding
its linear pairing with the solution. In the moving spatial
coordinates the differentiated core forcing includes the dual
dilation derivative. No inverse of the Hessian is used. -/
theorem r51_cancel_core_forcing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (J : E →ₗ[ℝ] E)
    (hJ : ∀ x y : E, inner ℝ x (J y) = -inner ℝ y (J x))
    (energy : ℝ → ℝ) (q fc : ℝ → E) (G fr dc : E)
    (s e : ℝ)
    (hE : HasDerivAt energy (e-inner ℝ G (J (fc s+fr))) s)
    (hq : HasDerivAt q (-J (G+fc s+fr)) s)
    (hc : HasDerivAt fc dc s) :
    HasDerivAt (fun t => energy t+inner ℝ (fc t) (q t))
      (e-inner ℝ G (J fr)+inner ℝ dc (q s)-inner ℝ (fc s) (J fr)) s := by
  have hself : inner ℝ (fc s) (J (fc s)) = 0 := by
    linarith only [hJ (fc s) (fc s)]
  have hd := hE.fun_add (hc.inner ℝ hq)
  convert hd using 1
  simp only [map_add,inner_add_right,inner_neg_right,hself,hJ (fc s) G]
  ring

#print axioms r51_cancel_core_forcing
end HBL.V7.Item50
end


/-! R52: integrate the actual regularized exterior residual in physical
time. The primitive uses Bochner integration, and its time derivative
cancels the chosen forcing exactly. No outer Taylor coefficient or
static inverse is required in this step. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item50

def r52OuterPrimitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (h : ℝ → E) (t : ℝ) : E :=
  J (∫ r in (0:ℝ)..t, h r)

/-- Here J is multiplication by -i on the real complex-field space.
It is enough that its square is -Id; no differential equation is
assumed for the primitive. -/
theorem r52_outer_primitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (J : E →L[ℝ] E) (h : ℝ → E) (t : ℝ)
    (hJ : ∀ x, J (J x) = -x)
    (hi : IntervalIntegrable h volume 0 t)
    (hm : StronglyMeasurableAtFilter h (𝓝 t))
    (hc : ContinuousAt h t) :
    HasDerivAt (r52OuterPrimitive J h) (J (h t)) t ∧
      J (deriv (r52OuterPrimitive J h) t) = -(h t) := by
  have hd := intervalIntegral.integral_hasDerivAt_right hi hm hc
  have hder : HasDerivAt (r52OuterPrimitive J h) (J (h t)) t :=
    J.hasFDerivAt.comp_hasDerivAt t hd
  exact ⟨hder, by rw [hder.deriv,hJ]⟩

/-- Integrate the actual power envelope on a finite physical interval.
Used with exponents for the regularized exterior source in H^j;
logarithms may first be bounded by an arbitrarily small power loss. -/
theorem r52_outer_primitive_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (J : E →L[ℝ] E) (h : ℝ → E) (t p C : ℝ)
    (ht : 0 ≤ t) (hp : -1 < p)
    (hi : IntervalIntegrable h volume 0 t)
    (hb : ∀ r ∈ Icc 0 t, ‖h r‖ ≤ C*r^p) :
    ‖r52OuterPrimitive J h t‖ ≤ ‖J‖*(C*(t^(p+1)/(p+1))) := by
  have hpow : IntervalIntegrable (fun r : ℝ => C*r^p) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' hp).const_mul C
  have hnorm : ‖∫ r in (0:ℝ)..t, h r‖ ≤
      C*(t^(p+1)/(p+1)) := by
    calc
      _ ≤ ∫ r in (0:ℝ)..t, ‖h r‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ r in (0:ℝ)..t, C*r^p :=
        intervalIntegral.integral_mono_on ht hi.norm hpow hb
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl hp),
          Real.zero_rpow (by linarith : p+1 ≠ 0),sub_zero]
  unfold r52OuterPrimitive
  exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

#print axioms r52_outer_primitive
#print axioms r52_outer_primitive_bound
end HBL.V7.Item50
end


/-! R53: replace exact center fixed-point selection by three actual
evaluations of the center density integral. The resulting O(tau^7)
defect is sufficient for the retained residual budget. The analytic
estimates on the actual profile are not replaced by axioms. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

/-- Polar integration at the actual Cartesian origin, for a signed
radial density (including the subtracted quartic density). -/
theorem r53_origin_density (n : ℝ → ℝ)
    (hn : IntegrableOn n (Ioi (0:ℝ))) :
    Integrable (fun x : Item14.X => physicalHartreeKernel x*n ‖x‖) ∧
      hartreeKappa*(∫ x : Item14.X, physicalHartreeKernel x*n ‖x‖) =
        4*Real.pi*hartreeKappa*∫ r in Ioi (0:ℝ), n r := by
  let N : ℝ → ℝ := fun r => (r^2)⁻¹*n r
  have he : (fun r : ℝ => r^2*N r) =ᵐ[volume.restrict (Ioi (0:ℝ))] n := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    have hp : 0 < r := hr
    unfold N
    rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'),one_mul]
  change Integrable (fun x : Item14.X => N ‖x‖) ∧
    hartreeKappa*(∫ x : Item14.X, N ‖x‖) = _
  constructor
  · have hd : Module.finrank ℝ Item14.X = 3 := by simp [Item14.X]
    apply (integrable_fun_norm_addHaar (volume : Measure Item14.X)).2
    simp only [hd,Nat.reduceSub,smul_eq_mul]
    exact hn.congr he.symm
  · rw [physicalRadial3_integral N,integral_congr_ae he]
    ring

/-- Exactly the subtracted center density of the R14 ansatz.
Here A and A2 are the radial static profiles, V is the actual
normalized ansatz as a function of the real calibration parameter. -/
def r53CenterDensity (L : ℝ) (A A₂ : ℝ → ℝ)
    (V : ℝ → ℝ → ℂ) (z r : ℝ) : ℝ :=
  ‖V z r‖^4-bubble r^4-
    4*bubble r^3*(L*z*A r+(L*z)^2*A₂ r)-
    6*(L*z)^2*bubble r^2*(A r)^2

def r53CenterMap (L : ℝ) (A A₂ : ℝ → ℝ)
    (V : ℝ → ℝ → ℂ) (z : ℝ) : ℝ :=
  (4*Real.pi*hartreeKappa*∫ r in Ioi (0:ℝ),
    r53CenterDensity L A A₂ V z r)/L

/-- Three explicit evaluations, not a chosen solution of an implicit
equation. This requires no fixed-point theorem or inverse. -/
def r53Three (F : ℝ → ℝ) (m : ℝ) : ℝ := F (F (F m))

theorem r53_three_step (F : ℝ → ℝ) (m a k : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1/2)
    (hk : 0 ≤ k) (hk1 : k ≤ 1/2)
    (hinit : |F m-m| ≤ a)
    (hlip : ∀ x y : ℝ, |x-m| ≤ 1 → |y-m| ≤ 1 →
      |F x-F y| ≤ k*|x-y|) :
    |r53Three F m-m| ≤ 2*a ∧
      |F (r53Three F m)-r53Three F m| ≤ k^3*a := by
  have hm : |m-m| ≤ (1:ℝ) := by simp
  have him : |F m-m| ≤ 1 := hinit.trans (by linarith)
  have hs (x : ℝ) (hx : |x-m| ≤ 2*a) : |F x-m| ≤ 2*a := by
    have hx1 : |x-m| ≤ 1 := hx.trans (by linarith)
    have ht := hlip x m hx1 hm
    calc
      _ = |(F x-F m)+(F m-m)| := by rw [show F x-m=(F x-F m)+(F m-m) by ring]
      _ ≤ |F x-F m|+|F m-m| := abs_add_le _ _
      _ ≤ k*(2*a)+a := by
        exact add_le_add (ht.trans (mul_le_mul_of_nonneg_left hx hk)) hinit
      _ ≤ 2*a := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hk1)]
  have h2 : |F (F m)-m| ≤ 2*a := hs (F m) (hinit.trans (by linarith))
  have h3 : |F (F (F m))-m| ≤ 2*a := hs _ h2
  have h21 := (hlip (F m) m him hm).trans (mul_le_mul_of_nonneg_left hinit hk)
  have h31 := (hlip (F (F m)) (F m) (h2.trans (by linarith)) him).trans
    (mul_le_mul_of_nonneg_left h21 hk)
  have h41 := (hlip (F (F (F m))) (F (F m)) (h3.trans (by linarith))
    (h2.trans (by linarith))).trans (mul_le_mul_of_nonneg_left h31 hk)
  refine ⟨h3,?_⟩
  unfold r53Three
  convert h41 using 1
  ring

/-- The finite calibration error in the actual physical inverse-square
center integral. The two scalar hypotheses are exactly the leading
center expansion estimates to prove for the concrete ansatz. -/
theorem r53_actual_center_defect (tau C m : ℝ) (A A₂ : ℝ → ℝ)
    (V : ℝ → ℝ → ℂ) (ht : 0 < tau) (hC : 0 ≤ C)
    (ha : C*tau^2 ≤ 1/2) (hk : C*tau ≤ 1/2)
    (hinit : |r53CenterMap (tau^2) A A₂ V m-m| ≤ C*tau^2)
    (hlip : ∀ x y : ℝ, |x-m| ≤ 1 → |y-m| ≤ 1 →
      |r53CenterMap (tau^2) A A₂ V x-r53CenterMap (tau^2) A A₂ V y| ≤
        (C*tau)*|x-y|)
    (hn : ∀ z, |z-m| ≤ 1 →
      IntegrableOn (r53CenterDensity (tau^2) A A₂ V z) (Ioi (0:ℝ))) :
    let z := r53Three (r53CenterMap (tau^2) A A₂ V) m
    |z-m| ≤ 2*C*tau^2 ∧
      Integrable (fun x : Item14.X =>
        physicalHartreeKernel x*r53CenterDensity (tau^2) A A₂ V z ‖x‖) ∧
      |hartreeKappa*(∫ x : Item14.X,
        physicalHartreeKernel x*r53CenterDensity (tau^2) A A₂ V z ‖x‖)
        -tau^2*z| ≤ C^4*tau^7 := by
  let F := r53CenterMap (tau^2) A A₂ V
  let z := r53Three F m
  obtain ⟨hz,hd⟩ := r53_three_step F m (C*tau^2) (C*tau)
    (by positivity) ha (mul_nonneg hC ht.le) hk hinit hlip
  change |z-m| ≤ 2*(C*tau^2) at hz
  change |F z-z| ≤ (C*tau)^3*(C*tau^2) at hd
  obtain ⟨hi,he⟩ := r53_origin_density _ (hn z (hz.trans (by linarith)))
  change |z-m| ≤ 2*C*tau^2 ∧ _ ∧ _
  refine ⟨by simpa only [mul_assoc] using hz,hi,?_⟩
  have hF : tau^2*F z =
      4*Real.pi*hartreeKappa*∫ r in Ioi (0:ℝ),
        r53CenterDensity (tau^2) A A₂ V z r := by
    unfold F r53CenterMap
    field_simp [ht.ne']
  rw [he,← hF,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg tau)]
  calc
    _ ≤ tau^2*((C*tau)^3*(C*tau^2)) :=
      mul_le_mul_of_nonneg_left hd (sq_nonneg tau)
    _ = _ := by ring

#print axioms r53_origin_density
#print axioms r53_three_step
#print axioms r53_actual_center_defect
end HBL.V7.Item50
end


/-! R54: prove the actual mixed physical center-density Lipschitz
estimate, not a postulated Lipschitz constant of the center map.
The extra order of the real radiation at the origin removes the
singular denominator from the cubic cross term. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def r54MixedDensity (tau p : ℝ) (z : ℂ) : ℝ :=
  ‖((tau*p:ℝ):ℂ)+z‖^4-(tau*p)^4

theorem r54_mixed_density_expand (tau p : ℝ) (z : ℂ) :
    r54MixedDensity tau p z =
      ‖z‖^4+4*tau*p*‖z‖^2*z.re+
      tau^2*p^2*(2*‖z‖^2+4*z.re^2)+4*tau^3*p^3*z.re := by
  unfold r54MixedDensity
  rw [show ‖((tau*p:ℝ):ℂ)+z‖^4 = (‖((tau*p:ℝ):ℂ)+z‖^2)^2 by ring,
    show ‖z‖^4 = (‖z‖^2)^2 by ring]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_add]
  ring

/-- Pointwise bound for the actual mixed density. The only input is
the elementary spatial envelope of the base and radiation; in
particular no bound on a density derivative is a hypothesis. -/
theorem r54_mixed_density_lipschitz (tau r K p q : ℝ) (z : ℂ)
    (ht : 0 ≤ tau) (ht1 : tau ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hK : 0 ≤ K)
    (hp : r*|p| ≤ K) (hq : r*|q| ≤ K)
    (hz : ‖z‖ ≤ K*r) (ha : |z.re| ≤ K*r)
    (ha2 : |z.re| ≤ 2*K*r^2) :
    |r54MixedDensity tau p z-r54MixedDensity tau q z| ≤
      40*tau*K^3*|p-q| := by
  have hsum : r*|p+q| ≤ 2*K := by
    calc
      _ ≤ r*(|p| +|q|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hr
      _ ≤ _ := by linarith only [hp,hq]
  have hquad : r^2*|p^2+p*q+q^2| ≤ 3*K^2 := by
    have hpp : (r*|p|)^2 ≤ K^2 :=
      pow_le_pow_left₀ (mul_nonneg hr (abs_nonneg _)) hp 2
    have hqq : (r*|q|)^2 ≤ K^2 :=
      pow_le_pow_left₀ (mul_nonneg hr (abs_nonneg _)) hq 2
    have hpq : (r*|p|)*(r*|q|) ≤ K*K :=
      mul_le_mul hp hq (mul_nonneg hr (abs_nonneg _)) hK
    calc
      _ ≤ r^2*(|p^2+p*q| +|q^2|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg r)
      _ ≤ r^2*((|p^2| +|p*q|)+|q^2|) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add_left (abs_add_le _ _) _) (sq_nonneg r)
      _ = (r*|p|)^2+(r*|p|)*(r*|q|)+(r*|q|)^2 := by
        rw [abs_pow,abs_mul,abs_pow]
        ring
      _ ≤ _ := by nlinarith only [hpp,hqq,hpq]
  have hnorm : ‖z‖^2 ≤ K^2*r^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rwa [mul_pow] at h
  have hreal : z.re^2 ≤ K^2*r^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg z.re) ha 2
    rwa [sq_abs,mul_pow] at h
  have hr3 : r^3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hr hr1 3
  have h1 : ‖z‖^2*|z.re| ≤ K^3 := by
    calc
      _ ≤ (K^2*r^2)*(K*r) := mul_le_mul hnorm ha (abs_nonneg _) (by positivity)
      _ = K^3*r^3 := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr3 (pow_nonneg hK 3)
  have h2 : |p+q| *(2*‖z‖^2+4*z.re^2) ≤ 12*K^3 := by
    have he : 2*‖z‖^2+4*z.re^2 ≤ 6*K^2*r^2 := by linarith only [hnorm,hreal]
    calc
      _ ≤ |p+q| *(6*K^2*r^2) := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = (6*K^2*r)*(r*|p+q|) := by ring
      _ ≤ (6*K^2*r)*(2*K) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 12*K^3*r := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ 12*K^3)
  have h3 : |p^2+p*q+q^2| *|z.re| ≤ 6*K^3 := by
    calc
      _ ≤ |p^2+p*q+q^2| *(2*K*r^2) :=
        mul_le_mul_of_nonneg_left ha2 (abs_nonneg _)
      _ = (2*K)*(r^2*|p^2+p*q+q^2|) := by ring
      _ ≤ (2*K)*(3*K^2) := mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = _ := by ring
  have hfactor :
      r54MixedDensity tau p z-r54MixedDensity tau q z =
        (p-q)*(4*tau*(‖z‖^2*z.re)+
          tau^2*((p+q)*(2*‖z‖^2+4*z.re^2))+
          4*tau^3*((p^2+p*q+q^2)*z.re)) := by
    rw [r54_mixed_density_expand,r54_mixed_density_expand]
    ring
  have ht2 : tau^2 ≤ tau := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have ht3 : tau^3 ≤ tau := by nlinarith [mul_nonneg (sq_nonneg tau) (sub_nonneg.mpr ht1)]
  have hcoef :
      |4*tau*(‖z‖^2*z.re)+tau^2*((p+q)*(2*‖z‖^2+4*z.re^2))+
        4*tau^3*((p^2+p*q+q^2)*z.re)| ≤ 40*tau*K^3 := by
    calc
      _ ≤ |4*tau*(‖z‖^2*z.re)| +
        |tau^2*((p+q)*(2*‖z‖^2+4*z.re^2))| +
        |4*tau^3*((p^2+p*q+q^2)*z.re)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = (4*tau)*(‖z‖^2*|z.re|)+
        tau^2*(|p+q| *(2*‖z‖^2+4*z.re^2))+
        (4*tau^3)*(|p^2+p*q+q^2| *|z.re|) := by
        simp only [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)),
          abs_of_nonneg ht,abs_of_nonneg (sq_nonneg ‖z‖),
          abs_of_nonneg (sq_nonneg tau),abs_of_nonneg (pow_nonneg ht 3),
          abs_of_nonneg (by positivity : 0 ≤ 2*‖z‖^2+4*z.re^2)]
      _ ≤ (4*tau)*K^3+tau^2*(12*K^3)+(4*tau^3)*(6*K^3) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right ht2 (pow_nonneg hK 3),
        mul_le_mul_of_nonneg_right ht3 (pow_nonneg hK 3)]
  rw [hfactor,abs_mul]
  exact (mul_le_mul_of_nonneg_left hcoef (abs_nonneg _)).trans_eq (by ring)

/-- Integrated mixed component of the true physical center map.
All parameter dependence lies in the real base p; the complex
radiation is the same, and the bases coincide beyond their cutoff.
The difference is integrable without assuming either center density
difference estimate or its integrability. -/
theorem r54_mixed_center_integral (tau K d : ℝ) (p q : ℝ → ℝ)
    (z : ℝ → ℂ) (ht : 0 ≤ tau) (ht1 : tau ≤ 1) (hK : 0 ≤ K)
    (hp : Measurable p) (hq : Measurable q) (hz : Measurable z)
    (hb : ∀ r ∈ Ioc (0:ℝ) 1,
      r*|p r| ≤ K ∧ r*|q r| ≤ K ∧ ‖z r‖ ≤ K*r ∧
      |(z r).re| ≤ K*r ∧ |(z r).re| ≤ 2*K*r^2 ∧ |p r-q r| ≤ K*d)
    (hout : ∀ r > 1, p r=q r) :
    IntegrableOn (fun r => r54MixedDensity tau (p r) (z r)-
      r54MixedDensity tau (q r) (z r)) (Ioi (0:ℝ)) ∧
    |∫ r in Ioi (0:ℝ), r54MixedDensity tau (p r) (z r)-
      r54MixedDensity tau (q r) (z r)| ≤ 40*tau*K^4*d := by
  let F : ℝ → ℝ := fun r => r54MixedDensity tau (p r) (z r)-
      r54MixedDensity tau (q r) (z r)
  let B := 40*tau*K^4*d
  have hconst : IntegrableOn (fun _ : ℝ => B) (Ioc (0:ℝ) 1) :=
    integrableOn_const (by simp)
  have hmaj : IntegrableOn ((Ioc (0:ℝ) 1).indicator (fun _ => B)) (Ioi (0:ℝ)) :=
    (hconst.integrable_indicator measurableSet_Ioc).integrableOn
  have hm : Measurable F := by
    unfold F r54MixedDensity
    fun_prop
  have hle : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      ‖F r‖ ≤ (Ioc (0:ℝ) 1).indicator (fun _ => B) r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]
    by_cases h : r ≤ 1
    · have hh := hb r ⟨hr,h⟩
      rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) 1 from ⟨hr,h⟩)]
      exact (r54_mixed_density_lipschitz tau r K (p r) (q r) (z r)
        ht ht1 (le_of_lt hr) h hK hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1
        hh.2.2.2.2.1).trans
        (by
          unfold B
          calc
            _ ≤ (40*tau*K^3)*(K*d) :=
              mul_le_mul_of_nonneg_left hh.2.2.2.2.2 (by positivity)
            _ = _ := by ring)
    · rw [indicator_of_notMem (show r ∉ Ioc (0:ℝ) 1 from fun h' => h h'.2)]
      simp only [F,hout r (lt_of_not_ge h),sub_self,abs_zero,le_refl]
  have hi : IntegrableOn F (Ioi (0:ℝ)) :=
    hmaj.mono' hm.aestronglyMeasurable.restrict hle
  refine ⟨hi,?_⟩
  change |∫ r in Ioi (0:ℝ), F r| ≤ B
  calc
    _ ≤ ∫ r in Ioi (0:ℝ), ‖F r‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm F
    _ ≤ ∫ r in Ioi (0:ℝ), (Ioc (0:ℝ) 1).indicator (fun _ => B) r :=
      integral_mono_ae hi.norm hmaj hle
    _ = B := by
      rw [setIntegral_indicator measurableSet_Ioc,
        show Ioi (0:ℝ) ∩ Ioc 0 1=Ioc 0 1 by ext r; simp only [mem_inter_iff,mem_Ioi,mem_Ioc]; tauto]
      simp [integral_const,measureReal_def,Measure.restrict_apply,Real.volume_Ioc]

#print axioms r54_mixed_density_expand
#print axioms r54_mixed_density_lipschitz
#print axioms r54_mixed_center_integral
end HBL.V7.Item50
end


/-! R55: only O(L²) is needed in the pure real center-density
integral before division by L. Integrate the exact quartic remainder
with the genuine ground-state weight. The missing cutoff terms have
separate elementary integral bounds (see the paper note). -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def r55PureRemainder (w g h : ℝ) : ℝ :=
  (w+g+h)^4-w^4-4*w^3*(g+h)-6*w^2*g^2

theorem r55_pure_expand (w g h : ℝ) :
    r55PureRemainder w g h =
      6*w^2*(2*g*h+h^2)+4*w*(g+h)^3+(g+h)^4 := by
  unfold r55PureRemainder
  ring

private theorem r55_pow_difference (n : ℕ) (x y B D : ℝ)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hd : |x-y| ≤ D) :
    |x^n-y^n| ≤ D*(n:ℝ)*B^(n-1) := by
  have hD := (abs_nonneg (x-y)).trans hd
  have hmax : max |x| |y| ≤ B := max_le hx hy
  have hpow := pow_le_pow_left₀
    ((abs_nonneg x).trans (le_max_left (|x|) (|y|))) hmax (n-1)
  exact (abs_pow_sub_pow_le (a := x) (b := y) (n := n)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)) hpow
      (pow_nonneg ((abs_nonneg x).trans (le_max_left _ _)) _)
      (mul_nonneg hD (Nat.cast_nonneg n)))

private theorem r55_product_difference (g h g' h' B d : ℝ)
    (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hg' : |g'| ≤ B) (hh : |h| ≤ B)
    (hgd : |g-g'| ≤ B*d) (hhd : |h-h'| ≤ B*d) :
    |g*h-g'*h'| ≤ 2*B^2*d := by
  rw [show g*h-g'*h'=(g-g')*h+g'*(h-h') by ring]
  calc
    _ ≤ |(g-g')*h| +|g'*(h-h')| := abs_add_le _ _
    _ = |g-g'| * |h| +|g'| * |h-h'| := by simp only [abs_mul]
    _ ≤ (B*d)*B+B*(B*d) :=
      add_le_add
        (mul_le_mul hgd hh (abs_nonneg _) (mul_nonneg hB hd))
        (mul_le_mul hg' hhd (abs_nonneg _) hB)
    _ = _ := by ring

/-- No asymptotic expansion of A2 is used. This is the exact
polynomial with its low real terms already subtracted. -/
theorem r55_pure_density_lipschitz (w g h g' h' B d : ℝ)
    (hw : |w| ≤ 1) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hg : |g| ≤ B) (hh : |h| ≤ B)
    (hg' : |g'| ≤ B) (hh' : |h'| ≤ B)
    (hgd : |g-g'| ≤ B*d) (hhd : |h-h'| ≤ B*d) :
    |r55PureRemainder w g h-r55PureRemainder w g' h'| ≤
      36*B^2*d*w^2+96*B^3*d+64*B^4*d := by
  have hprod := r55_product_difference g h g' h' B d hB hd hg' hh hgd hhd
  have hs := r55_pow_difference 2 h h' B (B*d) hh hh' hhd
  norm_num at hs
  have hcross : |2*g*h+h^2-(2*g'*h'+h'^2)| ≤ 6*B^2*d := by
    rw [show 2*g*h+h^2-(2*g'*h'+h'^2)=2*(g*h-g'*h')+(h^2-h'^2) by ring]
    calc
      _ ≤ |2*(g*h-g'*h')| +|h^2-h'^2| := abs_add_le _ _
      _ = 2*|g*h-g'*h'| +|h^2-h'^2| := by rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      _ ≤ 2*(2*B^2*d)+(B*d*2*B) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hprod (by norm_num)) hs
      _ = _ := by ring
  have hu : |g+h| ≤ 2*B := (abs_add_le _ _).trans (by linarith only [hg,hh])
  have hu' : |g'+h'| ≤ 2*B := (abs_add_le _ _).trans (by linarith only [hg',hh'])
  have hud : |g+h-(g'+h')| ≤ 2*B*d := by
    rw [show g+h-(g'+h')=(g-g')+(h-h') by ring]
    exact (abs_add_le _ _).trans (by linarith only [hgd,hhd])
  have h3 := r55_pow_difference 3 (g+h) (g'+h') (2*B) (2*B*d) hu hu' hud
  have h4 := r55_pow_difference 4 (g+h) (g'+h') (2*B) (2*B*d) hu hu' hud
  norm_num at h3 h4
  have h3' : |(g+h)^3-(g'+h')^3| ≤ 24*B^3*d := h3.trans_eq (by ring)
  have h4' : |(g+h)^4-(g'+h')^4| ≤ 64*B^4*d := h4.trans_eq (by ring)
  have hA : |6*w^2*(2*g*h+h^2-(2*g'*h'+h'^2))| ≤ 36*B^2*d*w^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6*w^2)]
    exact (mul_le_mul_of_nonneg_left hcross (by positivity)).trans_eq (by ring)
  have hB' : |4*w*((g+h)^3-(g'+h')^3)| ≤ 96*B^3*d := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ))]
    calc
      _ ≤ (4*1)*(24*B^3*d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) h3' (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have he : r55PureRemainder w g h-r55PureRemainder w g' h' =
      6*w^2*(2*g*h+h^2-(2*g'*h'+h'^2))+
      4*w*((g+h)^3-(g'+h')^3)+((g+h)^4-(g'+h')^4) := by
    rw [r55_pure_expand,r55_pure_expand]
    ring
  rw [he]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB')) h4')

/-- An actual half-line integral, rather than a supplied pure-center
Lipschitz hypothesis. The cutoff radius M may be 1/L, and the
common amplitude B may be K L. This yields O(L² d) with no log. -/
theorem r55_integrated_pure_remainder (M B d : ℝ) (hM : 0 < M)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (g h g' h' : ℝ → ℝ)
    (mg : Measurable g) (mh : Measurable h)
    (mg' : Measurable g') (mh' : Measurable h')
    (hb : ∀ r ∈ Ioc (0:ℝ) M,
      |g r| ≤ B ∧ |h r| ≤ B ∧ |g' r| ≤ B ∧ |h' r| ≤ B ∧
      |g r-g' r| ≤ B*d ∧ |h r-h' r| ≤ B*d)
    (hout : ∀ r > M, g r=0 ∧ h r=0 ∧ g' r=0 ∧ h' r=0) :
    IntegrableOn (fun r => r55PureRemainder (bubble r) (g r) (h r)-
      r55PureRemainder (bubble r) (g' r) (h' r)) (Ioi (0:ℝ)) ∧
    |∫ r in Ioi (0:ℝ), r55PureRemainder (bubble r) (g r) (h r)-
      r55PureRemainder (bubble r) (g' r) (h' r)| ≤
      (36*B^2*d)*(Real.pi/2)+(96*B^3*d+64*B^4*d)*M := by
  let F : ℝ → ℝ := fun r => r55PureRemainder (bubble r) (g r) (h r)-
      r55PureRemainder (bubble r) (g' r) (h' r)
  let C := 96*B^3*d+64*B^4*d
  let A := 36*B^2*d
  let major : ℝ → ℝ := fun r => A*(bubble r)^2+
    (Ioc (0:ℝ) M).indicator (fun _ => C) r
  have hW : IntegrableOn (fun r : ℝ => bubble r^2) (Ioi (0:ℝ)) := by
    simp_rw [bubble_sq]
    exact integrable_inv_one_add_sq.integrableOn
  have h0 : IntegrableOn (fun _ : ℝ => C) (Ioc (0:ℝ) M) :=
    integrableOn_const (by simp)
  have hI : IntegrableOn ((Ioc (0:ℝ) M).indicator (fun _ => C)) (Ioi (0:ℝ)) :=
    (h0.integrable_indicator measurableSet_Ioc).integrableOn
  have hmajor : IntegrableOn major (Ioi (0:ℝ)) := (hW.const_mul A).add hI
  have mw : Measurable bubble := bubble_contDiff_infty.continuous.measurable
  have mf : Measurable F := by unfold F r55PureRemainder; fun_prop
  have hle : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ‖F r‖ ≤ major r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]
    by_cases hM' : r ≤ M
    · have hh := hb r ⟨hr,hM'⟩
      unfold major
      rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) M from ⟨hr,hM'⟩)]
      exact (r55_pure_density_lipschitz (bubble r) (g r) (h r) (g' r) (h' r)
        B d (bubble_abs_le_one r) hB hd hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1
        hh.2.2.2.2.1 hh.2.2.2.2.2).trans_eq (by unfold A C; ring)
    · obtain ⟨h1,h2,h3,h4⟩ := hout r (lt_of_not_ge hM')
      unfold F major
      rw [h1,h2,h3,h4,sub_self,abs_zero,
        indicator_of_notMem (show r ∉ Ioc (0:ℝ) M from fun h' => hM' h'.2)]
      unfold A
      positivity
  have hF : IntegrableOn F (Ioi (0:ℝ)) :=
    hmajor.mono' mf.aestronglyMeasurable.restrict hle
  refine ⟨hF,?_⟩
  change |∫ r in Ioi (0:ℝ), F r| ≤ _
  calc
    _ ≤ ∫ r in Ioi (0:ℝ), ‖F r‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm F
    _ ≤ ∫ r in Ioi (0:ℝ), major r :=
      integral_mono_ae hF.norm hmajor hle
    _ = _ := by
      unfold major
      rw [integral_add (hW.const_mul A) hI,integral_const_mul]
      simp_rw [bubble_sq]
      rw [first_rational_integral,setIntegral_indicator measurableSet_Ioc,
        show Ioi (0:ℝ) ∩ Ioc 0 M=Ioc 0 M by ext r; simp only [mem_inter_iff,mem_Ioi,mem_Ioc]; tauto]
      have hmass : (∫ _ in Ioc (0:ℝ) M, C) = M*C := by
        simp [integral_const,measureReal_def,Measure.restrict_apply,Real.volume_Ioc,hM.le]
      rw [hmass]
      unfold A C
      ring

#print axioms r55_pure_density_lipschitz
#print axioms r55_integrated_pure_remainder
end HBL.V7.Item50
end


/-! R56: retain the untruncated subtraction in the actual center
density. The two cutoff coefficients are integrated against the true
bubble; the pure quartic estimate R55 is then applied to the exact
full density, rather than dropping these coefficients. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private theorem r56_integral_major (f g : ℝ → ℝ) (hf : Measurable f)
    (hg : IntegrableOn g (Ioi (0:ℝ)))
    (hb : ∀ r > 0, |f r| ≤ g r) :
    IntegrableOn f (Ioi (0:ℝ)) ∧
      |∫ r in Ioi (0:ℝ), f r| ≤ ∫ r in Ioi (0:ℝ), g r := by
  have he : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ‖f r‖ ≤ g r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]
    exact hb r hr
  have hi : IntegrableOn f (Ioi (0:ℝ)) :=
    hg.mono' hf.aestronglyMeasurable.restrict he
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ r in Ioi (0:ℝ), ‖f r‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm f
    _ ≤ _ := integral_mono_ae hi.norm hg he

private theorem r56_bubble_nonneg (r : ℝ) : 0 ≤ bubble r := by
  unfold bubble
  positivity

private theorem r56_bubble_one (r : ℝ) : bubble r ≤ 1 :=
  (le_abs_self _).trans (bubble_abs_le_one r)

private theorem r56_bubble_radial_bound (r : ℝ) (hr : 0 ≤ r) :
    (1+r)*bubble r ≤ 2 := by
  have hw := r56_bubble_nonneg r
  have hsq : (r*bubble r)^2 ≤ 1 := by
    rw [mul_pow,bubble_sq,← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity : 0 < 1+r^2)).2 (by linarith)
  have hrw : r*bubble r ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg hr hw) zero_le_one).mp
    simpa only [one_pow] using hsq
  linarith only [hrw,r56_bubble_one r]

def r56CutoffLinear (A chi : ℝ → ℝ) (r : ℝ) : ℝ :=
  bubble r^3*(chi r-1)*A r

def r56CutoffQuadratic (A A₂ chi theta : ℝ → ℝ) (r : ℝ) : ℝ :=
  4*bubble r^3*(theta r-1)*A₂ r+
    6*bubble r^2*(chi r^2-1)*(A r)^2

/-- The three actual cutoff errors of the center subtraction, grouped
into the linear and quadratic parameter coefficients. No limit or
asymptotic expansion of A2 is used. -/
theorem r56_cutoff_integrals (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a)
    (A A₂ chi theta : ℝ → ℝ)
    (mA : Measurable A) (mA₂ : Measurable A₂)
    (mc : Measurable chi) (mt : Measurable theta)
    (hA : ∀ r > 0, |A r| ≤ K)
    (hA₂ : ∀ r > 0, |A₂ r| ≤ K*(1+r))
    (hc : ∀ r > 0, 0 ≤ chi r ∧ chi r ≤ 1)
    (ht : ∀ r > 0, 0 ≤ theta r ∧ theta r ≤ 1)
    (hc1 : ∀ r ∈ Ioc (0:ℝ) a, chi r=1) :
    (IntegrableOn (r56CutoffLinear A chi) (Ioi (0:ℝ)) ∧
      |∫ r in Ioi (0:ℝ), r56CutoffLinear A chi r| ≤ K/a) ∧
    (IntegrableOn (r56CutoffQuadratic A A₂ chi theta) (Ioi (0:ℝ)) ∧
      |∫ r in Ioi (0:ℝ), r56CutoffQuadratic A A₂ chi theta r| ≤
        (8*K+6*K^2)*(Real.pi/2)) := by
  have mw : Measurable bubble := bubble_contDiff_infty.continuous.measurable
  have hW : IntegrableOn (fun r : ℝ => bubble r^2) (Ioi (0:ℝ)) := by
    simp_rw [bubble_sq]
    exact integrable_inv_one_add_sq.integrableOn
  let U : ℝ → ℝ := (Ioi a).indicator (fun r => K*r^(-2:ℝ))
  have hU0 : IntegrableOn (fun r : ℝ => K*r^(-2:ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha).const_mul K
  have hU : IntegrableOn U (Ioi (0:ℝ)) :=
    (hU0.integrable_indicator measurableSet_Ioi).integrableOn
  have hUint : (∫ r in Ioi (0:ℝ), U r) = K/a := by
    unfold U
    have he : Ioi (0:ℝ) ∩ Ioi a = Ioi a := by
      ext r
      exact ⟨fun h => h.2,fun h => ⟨ha.trans h,h⟩⟩
    rw [setIntegral_indicator measurableSet_Ioi,he,integral_const_mul,
      integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha,
      show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg ha.le,Real.rpow_one]
    ring
  have hm1 : Measurable (r56CutoffLinear A chi) := by
    unfold r56CutoffLinear
    fun_prop
  have hm2 : Measurable (r56CutoffQuadratic A A₂ chi theta) := by
    unfold r56CutoffQuadratic
    fun_prop
  have h1 (r : ℝ) (hr : 0 < r) : |r56CutoffLinear A chi r| ≤ U r := by
    by_cases h : r ≤ a
    · unfold r56CutoffLinear U
      rw [hc1 r ⟨hr,h⟩,sub_self,mul_zero,zero_mul,abs_zero,
        indicator_of_notMem (show r ∉ Ioi a from not_lt_of_ge h)]
    · have hw := r56_bubble_nonneg r
      have hw3 : bubble r^3 ≤ r^(-2:ℝ) := by
        calc
          _ = bubble r^2*bubble r := by ring
          _ ≤ bubble r^2*1 :=
            mul_le_mul_of_nonneg_left (r56_bubble_one r) (sq_nonneg _)
          _ = (1+r^2)⁻¹ := by rw [mul_one,bubble_sq]
          _ ≤ (r^2)⁻¹ := by
            simpa only [one_div] using
              one_div_le_one_div_of_le (sq_pos_of_pos hr)
                (by linarith : r^2 ≤ 1+r^2)
          _ = _ := by rw [Real.rpow_neg hr.le,Real.rpow_two]
      have hc' : |chi r-1| ≤ 1 := abs_le.mpr
        ⟨by linarith [(hc r hr).1],by linarith [(hc r hr).2]⟩
      unfold r56CutoffLinear U
      rw [indicator_of_mem (show r ∈ Ioi a from lt_of_not_ge h),
        abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hw 3)]
      calc
        _ ≤ (bubble r^3*1)*K := mul_le_mul
          (mul_le_mul_of_nonneg_left hc' (pow_nonneg hw 3))
          (hA r hr) (abs_nonneg _) (by positivity)
        _ = K*bubble r^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hw3 hK
  have h2 (r : ℝ) (hr : 0 < r) :
      |r56CutoffQuadratic A A₂ chi theta r| ≤
        (8*K+6*K^2)*bubble r^2 := by
    have hw := r56_bubble_nonneg r
    have ht' : |theta r-1| ≤ 1 := abs_le.mpr
      ⟨by linarith [(ht r hr).1],by linarith [(ht r hr).2]⟩
    have hc2 : chi r^2 ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (hc r hr).1 (hc r hr).2 2
    have hc' : |chi r^2-1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [sq_nonneg (chi r)],by linarith⟩
    have hAsq : (A r)^2 ≤ K^2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg (A r)) (hA r hr) 2
      rwa [sq_abs] at hh
    have hf : |4*bubble r^3*(theta r-1)*A₂ r| ≤ 8*K*bubble r^2 := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ)),
        abs_of_nonneg (pow_nonneg hw 3)]
      calc
        _ ≤ (4*bubble r^3*1)*(K*(1+r)) := mul_le_mul
          (mul_le_mul_of_nonneg_left ht' (by positivity))
          (hA₂ r hr) (abs_nonneg _) (by positivity)
        _ = (4*K*bubble r^2)*((1+r)*bubble r) := by ring
        _ ≤ (4*K*bubble r^2)*2 :=
          mul_le_mul_of_nonneg_left (r56_bubble_radial_bound r hr.le) (by positivity)
        _ = _ := by ring
    have hg : |6*bubble r^2*(chi r^2-1)*(A r)^2| ≤ 6*K^2*bubble r^2 := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (6:ℝ)),
        abs_of_nonneg (sq_nonneg (bubble r)),abs_of_nonneg (sq_nonneg (A r))]
      calc
        _ ≤ (6*bubble r^2*1)*K^2 := mul_le_mul
          (mul_le_mul_of_nonneg_left hc' (by positivity)) hAsq
          (sq_nonneg _) (by positivity)
        _ = _ := by ring
    unfold r56CutoffQuadratic
    exact (abs_add_le _ _).trans ((add_le_add hf hg).trans_eq (by ring))
  obtain ⟨i1,b1⟩ := r56_integral_major _ U hm1 hU h1
  obtain ⟨i2,b2⟩ := r56_integral_major _ _ hm2 (hW.const_mul (8*K+6*K^2)) h2
  rw [hUint] at b1
  rw [integral_const_mul] at b2
  simp_rw [bubble_sq] at b2
  rw [first_rational_integral] at b2
  exact ⟨⟨i1,b1⟩,⟨i2,b2⟩⟩

def r56G (L z : ℝ) (A chi : ℝ → ℝ) (r : ℝ) : ℝ :=
  L*z*chi r*A r

def r56H (L z : ℝ) (A₂ theta : ℝ → ℝ) (r : ℝ) : ℝ :=
  (L*z)^2*theta r*A₂ r

/-- The actual pure real center density, with the untruncated
subtraction retained. It is exactly r53CenterDensity with the
complex radiation set to zero. -/
def r56PureDensity (L z : ℝ) (A A₂ chi theta : ℝ → ℝ) (r : ℝ) : ℝ :=
  (bubble r+r56G L z A chi r+r56H L z A₂ theta r)^4-bubble r^4-
    4*bubble r^3*(L*z*A r+(L*z)^2*A₂ r)-
    6*(L*z)^2*bubble r^2*(A r)^2

theorem r56_pure_density_exact (L z : ℝ) (A A₂ chi theta : ℝ → ℝ) (r : ℝ) :
    r56PureDensity L z A A₂ chi theta r =
      r55PureRemainder (bubble r) (r56G L z A chi r) (r56H L z A₂ theta r)+
      4*L*z*r56CutoffLinear A chi r+(L*z)^2*r56CutoffQuadratic A A₂ chi theta r := by
  unfold r56PureDensity r55PureRemainder r56G r56H r56CutoffLinear r56CutoffQuadratic
  ring

/-- Full actual pure-center difference, including all cutoff
subtractions. The amplitude envelopes refer to the displayed
g and h, not to an assumed estimate of the center integral. -/
theorem r56_full_pure_difference (L z y K a M B : ℝ)
    (hK : 0 ≤ K) (ha : 0 < a) (hM : 0 < M) (hB : 0 ≤ B)
    (A A₂ chi theta : ℝ → ℝ)
    (mA : Measurable A) (mA₂ : Measurable A₂)
    (mc : Measurable chi) (mt : Measurable theta)
    (hA : ∀ r > 0, |A r| ≤ K)
    (hA₂ : ∀ r > 0, |A₂ r| ≤ K*(1+r))
    (hc : ∀ r > 0, 0 ≤ chi r ∧ chi r ≤ 1)
    (ht : ∀ r > 0, 0 ≤ theta r ∧ theta r ≤ 1)
    (hc1 : ∀ r ∈ Ioc (0:ℝ) a, chi r=1)
    (hb : ∀ r ∈ Ioc (0:ℝ) M,
      |r56G L z A chi r| ≤ B ∧ |r56H L z A₂ theta r| ≤ B ∧
      |r56G L y A chi r| ≤ B ∧ |r56H L y A₂ theta r| ≤ B ∧
      |r56G L z A chi r-r56G L y A chi r| ≤ B*|z-y| ∧
      |r56H L z A₂ theta r-r56H L y A₂ theta r| ≤ B*|z-y|)
    (hout : ∀ r > M, chi r=0 ∧ theta r=0) :
    IntegrableOn (fun r => r56PureDensity L z A A₂ chi theta r-
      r56PureDensity L y A A₂ chi theta r) (Ioi (0:ℝ)) ∧
    |∫ r in Ioi (0:ℝ), r56PureDensity L z A A₂ chi theta r-
      r56PureDensity L y A A₂ chi theta r| ≤
      36*B^2*|z-y| *(Real.pi/2)+(96*B^3*|z-y| +64*B^4*|z-y|)*M+
      |4*L*(z-y)| *(K/a)+
      |L^2*(z^2-y^2)| *((8*K+6*K^2)*(Real.pi/2)) := by
  let R : ℝ → ℝ := fun r =>
    r55PureRemainder (bubble r) (r56G L z A chi r) (r56H L z A₂ theta r)-
    r55PureRemainder (bubble r) (r56G L y A chi r) (r56H L y A₂ theta r)
  let C₁ := r56CutoffLinear A chi
  let C₂ := r56CutoffQuadratic A A₂ chi theta
  let c₁ := 4*L*(z-y)
  let c₂ := L^2*(z^2-y^2)
  have mg (x : ℝ) : Measurable (r56G L x A chi) := by unfold r56G; fun_prop
  have mh (x : ℝ) : Measurable (r56H L x A₂ theta) := by unfold r56H; fun_prop
  obtain ⟨hR,bR⟩ := r55_integrated_pure_remainder M B |z-y| hM hB
    (abs_nonneg _) (r56G L z A chi) (r56H L z A₂ theta)
    (r56G L y A chi) (r56H L y A₂ theta) (mg z) (mh z) (mg y) (mh y) hb
    (fun r hr => by
      obtain ⟨h1,h2⟩ := hout r hr
      simp [r56G,r56H,h1,h2])
  obtain ⟨⟨hC₁,bC₁⟩,⟨hC₂,bC₂⟩⟩ :=
    r56_cutoff_integrals K a hK ha A A₂ chi theta mA mA₂ mc mt hA hA₂ hc ht hc1
  have he : (fun r => r56PureDensity L z A A₂ chi theta r-
      r56PureDensity L y A A₂ chi theta r) =
      fun r => R r+c₁*C₁ r+c₂*C₂ r := by
    funext r
    rw [r56_pure_density_exact,r56_pure_density_exact]
    unfold R c₁ c₂ C₁ C₂
    ring
  rw [he]
  have i1 : IntegrableOn (fun r => c₁*C₁ r) (Ioi (0:ℝ)) := hC₁.const_mul _
  have i2 : IntegrableOn (fun r => c₂*C₂ r) (Ioi (0:ℝ)) := hC₂.const_mul _
  have iR : IntegrableOn R (Ioi (0:ℝ)) := hR
  refine ⟨(iR.add i1).add i2,?_⟩
  have he₂ : (∫ r in Ioi (0:ℝ), R r+c₁*C₁ r+c₂*C₂ r) =
      (∫ r in Ioi (0:ℝ), R r+c₁*C₁ r)+(∫ r in Ioi (0:ℝ), c₂*C₂ r) := by
    exact integral_add (iR.add i1) i2
  have he₁ : (∫ r in Ioi (0:ℝ), R r+c₁*C₁ r) =
      (∫ r in Ioi (0:ℝ), R r)+(∫ r in Ioi (0:ℝ), c₁*C₁ r) := by
    exact integral_add iR i1
  rw [he₂,he₁,integral_const_mul,integral_const_mul]
  have hb1 : |c₁*(∫ r in Ioi (0:ℝ), C₁ r)| ≤ |c₁| *(K/a) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left bC₁ (abs_nonneg _)
  have hb2 : |c₂*(∫ r in Ioi (0:ℝ), C₂ r)| ≤ |c₂| *((8*K+6*K^2)*(Real.pi/2)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left bC₂ (abs_nonneg _)
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add bR hb1)) hb2)

#print axioms r56_cutoff_integrals
#print axioms r56_pure_density_exact
#print axioms r56_full_pure_difference

/-- The potentially singular cubic cross term in the initial mixed
center integral. The true regularized scale tau² and quadratic
flatness of the real radiation suffice; no logarithmic asymptotic
of the radiation at the origin is required for this step. -/
theorem r56_cubic_center_integral (tau K : ℝ) (ht : 0 < tau) (hK : 0 ≤ K)
    (p : ℝ → ℝ) (z : ℝ → ℂ) (mp : Measurable p) (mz : Measurable z)
    (hp : ∀ r ∈ Ioc (0:ℝ) 1, |p r| ≤ K/(r+tau^2))
    (hz : ∀ r ∈ Ioc (0:ℝ) 1, |(z r).re| ≤ 2*K*r^2) :
    IntegrableOn (fun r => 4*tau^3*(p r)^3*(z r).re) (Ioc (0:ℝ) 1) ∧
    |∫ r in Ioc (0:ℝ) 1, 4*tau^3*(p r)^3*(z r).re| ≤
      16*K^4*tau^2 := by
  let F : ℝ → ℝ := fun r => 4*tau^3*(p r)^3*(z r).re
  let G : ℝ → ℝ := fun r => 8*K^4*tau^2*r^(-1/2:ℝ)
  have hG : IntegrableOn G (Ioc (0:ℝ) 1) :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (a := (0:ℝ)) (b := 1) (r := (-1/2:ℝ)) (by norm_num)).1).const_mul _
  have hm : Measurable F := by unfold F; fun_prop
  have hb : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) 1), ‖F r‖ ≤ G r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    let a := r+tau^2
    have ha : 0 < a := add_pos_of_pos_of_nonneg hr.1 (sq_nonneg tau)
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr.1
    have hsq : r^2 ≤ a^2 :=
      pow_le_pow_left₀ hr.1.le (by unfold a; linarith [sq_nonneg tau]) 2
    have hden : tau*Real.sqrt r ≤ a := by
      unfold a
      nlinarith [Real.sq_sqrt hr.1.le,sq_nonneg (tau-Real.sqrt r),
        mul_nonneg ht.le hsr.le]
    have hratio : tau/a ≤ 1/Real.sqrt r :=
      (div_le_div_iff₀ ha hsr).2 (by simpa only [one_mul] using hden)
    have hfrac : r^2/a^3 ≤ 1/a := by
      apply (div_le_div_iff₀ (pow_pos ha 3) ha).2
      calc
        r^2*a ≤ a^2*a := mul_le_mul_of_nonneg_right hsq ha.le
        _ = 1*a^3 := by ring
    have hp3 : |p r|^3 ≤ K^3/a^3 := by
      have h := pow_le_pow_left₀ (abs_nonneg (p r)) (hp r hr) 3
      rwa [div_pow] at h
    unfold F G
    simp only [Real.norm_eq_abs,abs_mul,abs_pow,
      abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ)),abs_of_nonneg ht.le]
    calc
      _ ≤ (4*tau^3*(K^3/a^3))*(2*K*r^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by positivity)) (hz r hr)
          (abs_nonneg _) (by positivity)
      _ = (8*K^4*tau^3)*(r^2/a^3) := by ring
      _ ≤ (8*K^4*tau^3)*(1/a) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (8*K^4*tau^2)*(tau/a) := by ring
      _ ≤ (8*K^4*tau^2)*(1/Real.sqrt r) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by
        rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hr.1.le,
          ← Real.sqrt_eq_rpow,one_div]
  have hi : IntegrableOn F (Ioc (0:ℝ) 1) :=
    hG.mono' hm.aestronglyMeasurable.restrict hb
  refine ⟨hi,?_⟩
  change |∫ r in Ioc (0:ℝ) 1, F r| ≤ _
  calc
    _ ≤ ∫ r in Ioc (0:ℝ) 1, ‖F r‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm F
    _ ≤ ∫ r in Ioc (0:ℝ) 1, G r := integral_mono_ae hi.norm hG hb
    _ = _ := by
      unfold G
      rw [integral_const_mul,
        ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
        integral_rpow (Or.inl (by norm_num : -1 < (-1/2:ℝ))),
        Real.one_rpow,Real.zero_rpow (by norm_num : (-1/2:ℝ)+1 ≠ 0),sub_zero]
      ring

#print axioms r56_cubic_center_integral

end HBL.V7.Item50
end


/-! R58: connect the actual normalized center to the physical
mixed integral, including the exact change of variables. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def r58ActualAnsatz (tau : ℝ) (p : ℝ → ℝ → ℝ) (w : ℝ → ℂ)
    (z r : ℝ) : ℂ :=
  (tau:ℂ)*(((tau*p z (tau^2*r):ℝ):ℂ)+w (tau^2*r))

theorem r58_center_density_split (tau : ℝ) (ht : 0 < tau)
    (A A₂ chi theta : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (w : ℝ → ℂ)
    (z r : ℝ)
    (hb : tau^2*p z (tau^2*r) =
      bubble r+r56G (tau^2) z A chi r+r56H (tau^2) z A₂ theta r) :
    r53CenterDensity (tau^2) A A₂ (r58ActualAnsatz tau p w) z r =
      r56PureDensity (tau^2) z A A₂ chi theta r+
      tau^4*r54MixedDensity tau (p z (tau^2*r)) (w (tau^2*r)) := by
  have hpow : tau^4*(tau*p z (tau^2*r))^4 =
      (bubble r+r56G (tau^2) z A chi r+r56H (tau^2) z A₂ theta r)^4 := by
    rw [← mul_pow,show tau*(tau*p z (tau^2*r))=tau^2*p z (tau^2*r) by ring,hb]
  unfold r53CenterDensity r58ActualAnsatz r56PureDensity r54MixedDensity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.le,mul_pow,← hpow]
  ring

/-- The exact center map of the physical ansatz is the sum of the
untruncated pure integral divided by tau² and the actual mixed
physical integral, with no scaling loss. -/
theorem r58_center_map_split (tau : ℝ) (ht : 0 < tau)
    (A A₂ chi theta : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (w : ℝ → ℂ)
    (z : ℝ)
    (hb : ∀ r, tau^2*p z (tau^2*r) =
      bubble r+r56G (tau^2) z A chi r+r56H (tau^2) z A₂ theta r)
    (hiS : IntegrableOn (r56PureDensity (tau^2) z A A₂ chi theta) (Ioi (0:ℝ)))
    (hiM : IntegrableOn (fun r => r54MixedDensity tau (p z r) (w r)) (Ioi (0:ℝ))) :
    IntegrableOn (r53CenterDensity (tau^2) A A₂ (r58ActualAnsatz tau p w) z) (Ioi (0:ℝ)) ∧
    r53CenterMap (tau^2) A A₂ (r58ActualAnsatz tau p w) z =
      (4*Real.pi*hartreeKappa)/(tau^2)*
        (∫ r in Ioi (0:ℝ), r56PureDensity (tau^2) z A A₂ chi theta r)+
      (4*Real.pi*hartreeKappa)*
        (∫ r in Ioi (0:ℝ), r54MixedDensity tau (p z r) (w r)) := by
  let S := r56PureDensity (tau^2) z A A₂ chi theta
  let M : ℝ → ℝ := fun r => r54MixedDensity tau (p z r) (w r)
  have hMc : IntegrableOn (fun r => M (tau^2*r)) (Ioi (0:ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff M 0 (sq_pos_of_pos ht)).2
      (by simpa only [mul_zero] using hiM)
  have hi : IntegrableOn (fun r => tau^4*M (tau^2*r)) (Ioi (0:ℝ)) :=
    hMc.const_mul _
  have he : r53CenterDensity (tau^2) A A₂ (r58ActualAnsatz tau p w) z =
      fun r => S r+tau^4*M (tau^2*r) := by
    funext r
    exact r58_center_density_split tau ht A A₂ chi theta p w z r (hb r)
  have hadd : (∫ r in Ioi (0:ℝ), S r+tau^4*M (tau^2*r)) =
      (∫ r in Ioi (0:ℝ), S r)+(∫ r in Ioi (0:ℝ), tau^4*M (tau^2*r)) :=
    integral_add hiS hi
  refine ⟨?_,?_⟩
  · rw [he]
    exact hiS.add hi
  · unfold r53CenterMap
    rw [he,hadd,integral_const_mul,integral_comp_mul_left_Ioi M 0 (sq_pos_of_pos ht)]
    simp only [mul_zero,smul_eq_mul]
    change (4*Real.pi*hartreeKappa*((∫ r in Ioi (0:ℝ), S r)+
      tau^4*((tau^2)⁻¹*(∫ r in Ioi (0:ℝ), M r))))/(tau^2) = _
    change _ = (4*Real.pi*hartreeKappa)/(tau^2)*(∫ r in Ioi (0:ℝ), S r)+
      (4*Real.pi*hartreeKappa)*(∫ r in Ioi (0:ℝ), M r)
    field_simp [ht.ne']

#print axioms r58_center_density_split
#print axioms r58_center_map_split
end HBL.V7.Item50
end


/-! Direct final calibration assembly. The inputs are bounds for the
two concrete spatial integrals, not a postulated bound for the
center map or a fixed point. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def r58PureIntegral (tau : ℝ) (A A₂ chi theta : ℝ → ℝ) (z : ℝ) : ℝ :=
  (4*Real.pi*hartreeKappa)/(tau^2)*
    (∫ r in Ioi (0:ℝ), r56PureDensity (tau^2) z A A₂ chi theta r)

def r58MixedIntegral (tau : ℝ) (p : ℝ → ℝ → ℝ) (w : ℝ → ℂ) (z : ℝ) : ℝ :=
  (4*Real.pi*hartreeKappa)*(∫ r in Ioi (0:ℝ), r54MixedDensity tau (p z r) (w r))

theorem r58_calibration_from_integrals (tau C m : ℝ)
    (A A₂ chi theta : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (w : ℝ → ℂ)
    (ht : 0 < tau) (ht1 : tau ≤ 1) (hC : 0 ≤ C)
    (ha : C*tau^2 ≤ 1/2) (hk : C*tau ≤ 1/2)
    (hb : ∀ z, |z-m| ≤ 1 → ∀ r, tau^2*p z (tau^2*r) =
      bubble r+r56G (tau^2) z A chi r+r56H (tau^2) z A₂ theta r)
    (hiS : ∀ z, |z-m| ≤ 1 →
      IntegrableOn (r56PureDensity (tau^2) z A A₂ chi theta) (Ioi (0:ℝ)))
    (hiM : ∀ z, |z-m| ≤ 1 →
      IntegrableOn (fun r => r54MixedDensity tau (p z r) (w r)) (Ioi (0:ℝ)))
    (hS0 : |r58PureIntegral tau A A₂ chi theta m| ≤ (C/2)*tau^2)
    (hM0 : |r58MixedIntegral tau p w m-m| ≤ (C/2)*tau^2)
    (hS : ∀ x y, |x-m| ≤ 1 → |y-m| ≤ 1 →
      |r58PureIntegral tau A A₂ chi theta x-r58PureIntegral tau A A₂ chi theta y|
        ≤ (C/2)*tau^2*|x-y|)
    (hM : ∀ x y, |x-m| ≤ 1 → |y-m| ≤ 1 →
      |r58MixedIntegral tau p w x-r58MixedIntegral tau p w y|
        ≤ (C/2)*tau*|x-y|) :
    let V := r58ActualAnsatz tau p w
    let z := r53Three (r53CenterMap (tau^2) A A₂ V) m
    |z-m| ≤ 2*C*tau^2 ∧
      Integrable (fun x : Item14.X =>
        physicalHartreeKernel x*r53CenterDensity (tau^2) A A₂ V z ‖x‖) ∧
      |hartreeKappa*(∫ x : Item14.X,
        physicalHartreeKernel x*r53CenterDensity (tau^2) A A₂ V z ‖x‖)
        -tau^2*z| ≤ C^4*tau^7 := by
  let V := r58ActualAnsatz tau p w
  let F := r53CenterMap (tau^2) A A₂ V
  let S := r58PureIntegral tau A A₂ chi theta
  let M := r58MixedIntegral tau p w
  have hsplit (z : ℝ) (hz : |z-m| ≤ 1) :
      IntegrableOn (r53CenterDensity (tau^2) A A₂ V z) (Ioi (0:ℝ)) ∧
      F z = S z+M z :=
    r58_center_map_split tau ht A A₂ chi theta p w z (hb z hz) (hiS z hz) (hiM z hz)
  have hinit : |F m-m| ≤ C*tau^2 := by
    rw [(hsplit m (by simp)).2,add_sub_assoc]
    calc
      _ ≤ |S m|+|M m-m| := abs_add_le _ _
      _ ≤ (C/2)*tau^2+(C/2)*tau^2 := add_le_add hS0 hM0
      _ = _ := by ring
  have hlip (x y : ℝ) (hx : |x-m| ≤ 1) (hy : |y-m| ≤ 1) :
      |F x-F y| ≤ (C*tau)*|x-y| := by
    rw [(hsplit x hx).2,(hsplit y hy).2,
      show S x+M x-(S y+M y)=(S x-S y)+(M x-M y) by ring]
    have ht2 : tau^2 ≤ tau := by
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
    calc
      _ ≤ |S x-S y|+|M x-M y| := abs_add_le _ _
      _ ≤ (C/2)*tau^2*|x-y|+(C/2)*tau*|x-y| :=
        add_le_add (hS x y hx hy) (hM x y hx hy)
      _ ≤ (C/2)*tau*|x-y|+(C/2)*tau*|x-y| :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht2 (show 0 ≤ C/2 by positivity))
              (abs_nonneg (x-y))) le_rfl
      _ = _ := by ring
  exact r53_actual_center_defect tau C m A A₂ V ht hC ha hk hinit hlip
    (fun z hz => (hsplit z hz).1)

#print axioms r58_calibration_from_integrals
end HBL.V7.Item50
end


/-! R59: instantiate the pure center estimate with the true moving
cutoff scales. The amplitude and parameter-difference bounds are
derived from the static profile envelopes, not passed in. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

theorem r59_pure_scaled_difference (L K Z r₀ z y : ℝ)
    (hL : 0 < L) (hL1 : L ≤ 1) (hK : 0 ≤ K) (hZ : 1 ≤ Z)
    (hr₀ : 0 < r₀) (hz : |z| ≤ Z) (hy : |y| ≤ Z)
    (A A₂ chi theta : ℝ → ℝ)
    (mA : Measurable A) (mA₂ : Measurable A₂)
    (mc : Measurable chi) (mt : Measurable theta)
    (hA : ∀ r > 0, |A r| ≤ K)
    (hA₂ : ∀ r > 0, |A₂ r| ≤ K*(1+r))
    (hc : ∀ r > 0, 0 ≤ chi r ∧ chi r ≤ 1)
    (ht : ∀ r > 0, 0 ≤ theta r ∧ theta r ≤ 1)
    (hc1 : ∀ r ∈ Ioc (0:ℝ) (r₀/L), chi r=1)
    (hout : ∀ r > L⁻¹, chi r=0 ∧ theta r=0) :
    let b := 4*K*Z^2
    let C := 36*b^2*(Real.pi/2)+96*b^3+64*b^4+4*K/r₀+
      2*Z*((8*K+6*K^2)*(Real.pi/2))
    IntegrableOn (fun r => r56PureDensity L z A A₂ chi theta r-
      r56PureDensity L y A A₂ chi theta r) (Ioi (0:ℝ)) ∧
    |∫ r in Ioi (0:ℝ), r56PureDensity L z A A₂ chi theta r-
      r56PureDensity L y A A₂ chi theta r| ≤ C*L^2*|z-y| := by
  let b := 4*K*Z^2
  have hZ0 : 0 ≤ Z := by linarith
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hZ2 : Z ≤ Z^2 := by nlinarith [mul_nonneg hZ0 (sub_nonneg.mpr hZ)]
  have hZ4 : Z ≤ 4*Z^2 := by linarith [sq_nonneg Z]
  have hZ41 : 1 ≤ 4*Z^2 := hZ.trans hZ4
  have hsum : |z+y| ≤ 2*Z := (abs_add_le _ _).trans (by linarith)
  have hdiff : |z^2-y^2| ≤ 2*Z*|z-y| := by
    rw [show z^2-y^2=(z+y)*(z-y) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have henv (r : ℝ) (hr : r ∈ Ioc (0:ℝ) L⁻¹) :
      |r56G L z A chi r| ≤ b*L ∧ |r56H L z A₂ theta r| ≤ b*L ∧
      |r56G L y A chi r| ≤ b*L ∧ |r56H L y A₂ theta r| ≤ b*L ∧
      |r56G L z A chi r-r56G L y A chi r| ≤ b*L*|z-y| ∧
      |r56H L z A₂ theta r-r56H L y A₂ theta r| ≤ b*L*|z-y| := by
    have hchi : |chi r| ≤ 1 := by
      rw [abs_of_nonneg (hc r hr.1).1]
      exact (hc r hr.1).2
    have htheta : |theta r| ≤ 1 := by
      rw [abs_of_nonneg (ht r hr.1).1]
      exact (ht r hr.1).2
    have hbase : |chi r*A r| ≤ K := by
      rw [abs_mul]
      calc
        _ ≤ 1*K := mul_le_mul hchi (hA r hr.1) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hbase₂ : |theta r*A₂ r| ≤ K*(1+r) := by
      rw [abs_mul]
      calc
        _ ≤ 1*(K*(1+r)) := mul_le_mul htheta (hA₂ r hr.1) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hrL : L*r ≤ 1 := by
      calc
        _ ≤ L*L⁻¹ := mul_le_mul_of_nonneg_left hr.2 hL.le
        _ = _ := mul_inv_cancel₀ hL.ne'
    have hscale : L*(1+r) ≤ 2 := by nlinarith only [hrL,hL1]
    have hscaled₂ : L*|theta r*A₂ r| ≤ 2*K := by
      calc
        _ ≤ L*(K*(1+r)) := mul_le_mul_of_nonneg_left hbase₂ hL.le
        _ = K*(L*(1+r)) := by ring
        _ ≤ K*2 := mul_le_mul_of_nonneg_left hscale hK
        _ = _ := by ring
    have hG (x : ℝ) (hx : |x| ≤ Z) : |r56G L x A chi r| ≤ b*L := by
      unfold r56G
      rw [show L*x*chi r*A r=L*x*(chi r*A r) by ring,abs_mul,abs_mul,abs_of_nonneg hL.le]
      calc
        _ ≤ L*Z*K := mul_le_mul
          (mul_le_mul_of_nonneg_left hx hL.le) hbase (abs_nonneg _) (by positivity)
        _ ≤ b*L := by
          unfold b
          nlinarith [mul_nonneg (mul_nonneg hL.le hK) (sub_nonneg.mpr hZ4)]
    have hH (x : ℝ) (hx : |x| ≤ Z) : |r56H L x A₂ theta r| ≤ b*L := by
      unfold r56H
      rw [show (L*x)^2*theta r*A₂ r=L*x^2*(L*(theta r*A₂ r)) by ring,
        abs_mul,abs_mul,abs_mul]
      simp only [abs_of_nonneg hL.le,abs_of_nonneg (sq_nonneg x)]
      have hx2 : x^2 ≤ Z^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
      calc
        _ ≤ L*Z^2*(2*K) := mul_le_mul (mul_le_mul_of_nonneg_left hx2 hL.le)
          hscaled₂ (by positivity) (by positivity)
        _ ≤ b*L := by unfold b; nlinarith [mul_nonneg (mul_nonneg hL.le hK) (sq_nonneg Z)]
    have hGd : |r56G L z A chi r-r56G L y A chi r| ≤ b*L*|z-y| := by
      unfold r56G
      rw [show L*z*chi r*A r-L*y*chi r*A r=L*(z-y)*(chi r*A r) by ring,
        abs_mul,abs_mul,abs_of_nonneg hL.le]
      calc
        _ ≤ L*|z-y| *K := mul_le_mul_of_nonneg_left hbase (by positivity)
        _ ≤ b*L*|z-y| := by
          have hbK : K ≤ b := by
            unfold b
            nlinarith [mul_nonneg hK (sub_nonneg.mpr hZ41)]
          calc
            _ = K*(L*|z-y|) := by ring
            _ ≤ b*(L*|z-y|) := mul_le_mul_of_nonneg_right hbK (by positivity)
            _ = _ := by ring
    have hHd : |r56H L z A₂ theta r-r56H L y A₂ theta r| ≤ b*L*|z-y| := by
      unfold r56H
      rw [show (L*z)^2*theta r*A₂ r-(L*y)^2*theta r*A₂ r =
        L*(z^2-y^2)*(L*(theta r*A₂ r)) by ring,
        abs_mul,abs_mul,abs_mul]
      simp only [abs_of_nonneg hL.le]
      calc
        _ ≤ L*(2*Z*|z-y|)*(2*K) := mul_le_mul
          (mul_le_mul_of_nonneg_left hdiff hL.le) hscaled₂ (by positivity) (by positivity)
        _ = (4*K*Z)*(L*|z-y|) := by ring
        _ ≤ b*(L*|z-y|) := mul_le_mul_of_nonneg_right
          (by unfold b; exact mul_le_mul_of_nonneg_left hZ2 (by positivity)) (by positivity)
        _ = _ := by ring
    exact ⟨hG z hz,hH z hz,hG y hy,hH y hy,hGd,hHd⟩
  obtain ⟨hi,hbound⟩ := r56_full_pure_difference L z y K (r₀/L) L⁻¹ (b*L)
    hK (div_pos hr₀ hL) (inv_pos.mpr hL) (mul_nonneg hb0 hL.le)
    A A₂ chi theta mA mA₂ mc mt hA hA₂ hc ht hc1 henv hout
  dsimp only
  refine ⟨hi,hbound.trans ?_⟩
  have hlinear : |4*L*(z-y)| *(K/(r₀/L)) = (4*K/r₀)*L^2*|z-y| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*L)]
    field_simp [hL.ne',hr₀.ne']
  have hquad : |L^2*(z^2-y^2)| *((8*K+6*K^2)*(Real.pi/2)) ≤
      (2*Z*((8*K+6*K^2)*(Real.pi/2)))*L^2*|z-y| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg L)]
    calc
      _ ≤ (L^2*(2*Z*|z-y|))*((8*K+6*K^2)*(Real.pi/2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (sq_nonneg L))
          (by positivity)
      _ = _ := by ring
  have hpoly : (96*(b*L)^3*|z-y|+64*(b*L)^4*|z-y|)*L⁻¹ ≤
      (96*b^3+64*b^4)*L^2*|z-y| := by
    have he : (96*(b*L)^3*|z-y|+64*(b*L)^4*|z-y|)*L⁻¹ =
        (96*b^3+64*b^4*L)*L^2*|z-y| := by
      field_simp [hL.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl
        (by
          calc
            64*b^4*L ≤ 64*b^4*1 := mul_le_mul_of_nonneg_left hL1 (by positivity)
            _ = _ := mul_one _)) (sq_nonneg L)) (abs_nonneg _)
  rw [hlinear]
  calc
    _ ≤ 36*(b*L)^2*|z-y| *(Real.pi/2)+(96*b^3+64*b^4)*L^2*|z-y|+
        (4*K/r₀)*L^2*|z-y|+(2*Z*((8*K+6*K^2)*(Real.pi/2)))*L^2*|z-y| :=
      add_le_add (add_le_add (add_le_add le_rfl hpoly) le_rfl) hquad
    _ = _ := by ring

#print axioms r59_pure_scaled_difference
end HBL.V7.Item50
end


/-! R61: the initial mixed center expansion, using only the low-order
radiation envelopes and the weighted approximation of the real base. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50

def r61LinearDensity (tau q : ℝ) (w e : ℂ) : ℝ :=
  ‖w‖^4+4*tau*‖w‖^2*(w.re*e.re+w.im*e.im+q*w.re)

set_option maxHeartbeats 1000000 in
theorem r61_mixed_initial_pointwise (tau r K p q : ℝ) (z w e : ℂ)
    (ht : 0 ≤ tau) (ht1 : tau ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hK : 0 ≤ K) (hp : r*|p| ≤ K)
    (hz : ‖z‖ ≤ K*r) (hw : ‖w‖ ≤ K*r)
    (he : ‖e‖ ≤ K)
    (hrem : ‖z-w-(tau:ℂ)*e‖ ≤ K*tau^2) :
    |r54MixedDensity tau p z-r61LinearDensity tau q w e-
      4*tau^3*p^3*z.re| ≤
      62*K^4*tau^2+4*tau*K^3*(r^3*|p-q|) := by
  have ht2 : tau^2 ≤ tau := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hd : ‖z-w‖ ≤ 2*K*tau := by
    calc
      _ = ‖(z-w-(tau:ℂ)*e)+(tau:ℂ)*e‖ := by congr 1; ring
      _ ≤ ‖z-w-(tau:ℂ)*e‖+‖(tau:ℂ)*e‖ := norm_add_le _ _
      _ ≤ K*tau^2+tau*K := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
        exact add_le_add hrem (mul_le_mul_of_nonneg_left he ht)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ht2 hK]
  have hzr := (Complex.abs_re_le_norm z).trans hz
  have hwr := (Complex.abs_re_le_norm w).trans hw
  have hwi := (Complex.abs_im_le_norm w).trans hw
  have hdr := (Complex.abs_re_le_norm (z-w)).trans hd
  have hnr : |‖z‖^2-‖w‖^2| ≤ 4*K^2*tau*r := by
    rw [show ‖z‖^2-‖w‖^2=(‖z‖-‖w‖)*(‖z‖+‖w‖) by ring,
      abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ (2*K*tau)*(2*K*r) := mul_le_mul
        ((abs_norm_sub_norm_le z w).trans hd) (by linarith only [hz,hw])
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  let B := w.re*e.re+w.im*e.im
  let u := z-w-(tau:ℂ)*e
  have hu : ‖u‖ ≤ K*tau^2 := hrem
  have huR := (Complex.abs_re_le_norm u).trans hu
  have huI := (Complex.abs_im_le_norm u).trans hu
  have hdot : |w.re*u.re+w.im*u.im| ≤ 2*K^2*tau^2*r := by
    calc
      _ ≤ |w.re*u.re| +|w.im*u.im| := abs_add_le _ _
      _ ≤ (K*r)*(K*tau^2)+(K*r)*(K*tau^2) := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul hwr huR (abs_nonneg _) (by positivity))
          (mul_le_mul hwi huI (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hd2 : ‖z-w‖^2 ≤ (2*K*tau)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hlin : |‖z‖^2-‖w‖^2-2*tau*B| ≤ 8*K^2*tau^2 := by
    have hident : ‖z‖^2-‖w‖^2-2*tau*B =
        ‖z-w‖^2+2*(w.re*u.re+w.im*u.im) := by
      unfold B u
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    rw [hident]
    calc
      _ ≤ |‖z-w‖^2| +|2*(w.re*u.re+w.im*u.im)| := abs_add_le _ _
      _ ≤ (2*K*tau)^2+2*(2*K^2*tau^2*r) := by
        rw [abs_of_nonneg (sq_nonneg ‖z-w‖),abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
        exact add_le_add hd2 (mul_le_mul_of_nonneg_left hdot (by norm_num))
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 4*K^2*tau^2 by positivity)]
  have hw2 : ‖w‖^2 ≤ K^2*r^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hz2 : ‖z‖^2 ≤ K^2*r^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hr2 : r^2 ≤ 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hq4 : |‖z‖^4-‖w‖^4-4*tau*‖w‖^2*B| ≤ 32*K^4*tau^2 := by
    rw [show ‖z‖^4-‖w‖^4-4*tau*‖w‖^2*B =
      (‖z‖^2-‖w‖^2)^2+2*‖w‖^2*(‖z‖^2-‖w‖^2-2*tau*B) by ring]
    calc
      _ ≤ |(‖z‖^2-‖w‖^2)^2| +|2*‖w‖^2*(‖z‖^2-‖w‖^2-2*tau*B)| := abs_add_le _ _
      _ ≤ (4*K^2*tau*r)^2+2*(K^2*r^2)*(8*K^2*tau^2) := by
        rw [abs_pow,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*‖w‖^2)]
        exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hnr 2)
          (mul_le_mul (mul_le_mul_of_nonneg_left hw2 (by norm_num)) hlin (abs_nonneg _) (by positivity))
      _ = 32*K^4*tau^2*r^2 := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr2 (show 0 ≤ 32*K^4*tau^2 by positivity)
  have hcubic : |‖z‖^2*z.re-‖w‖^2*w.re| ≤ 6*K^3*tau*r^2 := by
    rw [show ‖z‖^2*z.re-‖w‖^2*w.re =
      (‖z‖^2-‖w‖^2)*z.re+‖w‖^2*(z.re-w.re) by ring]
    calc
      _ ≤ |(‖z‖^2-‖w‖^2)*z.re| +|‖w‖^2*(z.re-w.re)| := abs_add_le _ _
      _ ≤ (4*K^2*tau*r)*(K*r)+(K^2*r^2)*(2*K*tau) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖w‖)]
        exact add_le_add (mul_le_mul hnr hzr (abs_nonneg _) (by positivity))
          (mul_le_mul hw2 (by simpa only [Complex.sub_re] using hdr) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hw3 : ‖w‖^2*|w.re| ≤ K^3*r^3 :=
    (mul_le_mul hw2 hwr (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hp1 : |p| *r ≤ K := by rwa [mul_comm]
  have hc : |p*(‖z‖^2*z.re-‖w‖^2*w.re)| ≤ 6*K^4*tau := by
    rw [abs_mul]
    calc
      _ ≤ |p| *(6*K^3*tau*r^2) := mul_le_mul_of_nonneg_left hcubic (abs_nonneg _)
      _ = (6*K^3*tau*r)*(|p| *r) := by ring
      _ ≤ (6*K^3*tau*r)*K := mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ = (6*K^4*tau)*r := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 6*K^4*tau by positivity)
  have hbase : |(p-q)*‖w‖^2*w.re| ≤ K^3*(r^3*|p-q|) := by
    rw [show (p-q)*‖w‖^2*w.re=(p-q)*(‖w‖^2*w.re) by ring,
      abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖w‖)]
    exact (mul_le_mul_of_nonneg_left hw3 (abs_nonneg _)).trans_eq (by ring)
  have hcross : |4*tau*p*‖z‖^2*z.re-4*tau*q*‖w‖^2*w.re| ≤
      24*K^4*tau^2+4*tau*K^3*(r^3*|p-q|) := by
    rw [show 4*tau*p*‖z‖^2*z.re-4*tau*q*‖w‖^2*w.re =
      (4*tau)*(p*(‖z‖^2*z.re-‖w‖^2*w.re)+(p-q)*‖w‖^2*w.re) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*tau)]
    calc
      _ ≤ (4*tau)*(|p*(‖z‖^2*z.re-‖w‖^2*w.re)| +|(p-q)*‖w‖^2*w.re|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (4*tau)*(6*K^4*tau+K^3*(r^3*|p-q|)) :=
        mul_le_mul_of_nonneg_left (add_le_add hc hbase) (by positivity)
      _ = _ := by ring
  have hzr2 : z.re^2 ≤ K^2*r^2 := by
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hzr 2
  have hp2 : p^2*r^2 ≤ K^2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg p) hr.le) hp1 2
    simpa only [mul_pow,sq_abs] using h
  have hquad : |tau^2*p^2*(2*‖z‖^2+4*z.re^2)| ≤ 6*K^4*tau^2 := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ tau^2*p^2*(6*K^2*r^2) := mul_le_mul_of_nonneg_left
        (by linarith only [hz2,hzr2]) (by positivity)
      _ = (6*K^2*tau^2)*(p^2*r^2) := by ring
      _ ≤ (6*K^2*tau^2)*K^2 := mul_le_mul_of_nonneg_left hp2 (by positivity)
      _ = _ := by ring
  rw [r54_mixed_density_expand]
  unfold r61LinearDensity
  change |‖z‖^4+4*tau*p*‖z‖^2*z.re+
    tau^2*p^2*(2*‖z‖^2+4*z.re^2)+4*tau^3*p^3*z.re-
    (‖w‖^4+4*tau*‖w‖^2*(B+q*w.re))-4*tau^3*p^3*z.re| ≤ _
  rw [show ‖z‖^4+4*tau*p*‖z‖^2*z.re+
    tau^2*p^2*(2*‖z‖^2+4*z.re^2)+4*tau^3*p^3*z.re-
    (‖w‖^4+4*tau*‖w‖^2*(B+q*w.re))-4*tau^3*p^3*z.re =
    (‖z‖^4-‖w‖^4-4*tau*‖w‖^2*B)+
    (4*tau*p*‖z‖^2*z.re-4*tau*q*‖w‖^2*w.re)+
    tau^2*p^2*(2*‖z‖^2+4*z.re^2) by ring]
  calc
    _ ≤ |‖z‖^4-‖w‖^4-4*tau*‖w‖^2*B| +
      |4*tau*p*‖z‖^2*z.re-4*tau*q*‖w‖^2*w.re| +
      |tau^2*p^2*(2*‖z‖^2+4*z.re^2)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 32*K^4*tau^2+(24*K^4*tau^2+4*tau*K^3*(r^3*|p-q|))+6*K^4*tau^2 :=
      add_le_add (add_le_add hq4 hcross) hquad
    _ = _ := by ring

#print axioms r61_mixed_initial_pointwise
end HBL.V7.Item50
end


noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50

/-- Direct actual initial mixed-center integral. The only weighted
approximation is that of the physical real base; the singular
cubic part uses the already verified regularized-scale estimate. -/
theorem r61_mixed_initial_integral (tau K : ℝ)
    (ht : 0 < tau) (ht1 : tau ≤ 1) (hK : 0 ≤ K)
    (p q : ℝ → ℝ) (z w e : ℝ → ℂ)
    (mp : Measurable p) (mq : Measurable q) (mz : Measurable z)
    (mw : Measurable w) (me : Measurable e)
    (hp : ∀ r ∈ Ioc (0:ℝ) 1, |p r| ≤ K/(r+tau^2))
    (hz : ∀ r ∈ Ioc (0:ℝ) 1, ‖z r‖ ≤ K*r)
    (hzre : ∀ r ∈ Ioc (0:ℝ) 1, |(z r).re| ≤ 2*K*r^2)
    (hw : ∀ r ∈ Ioc (0:ℝ) 1, ‖w r‖ ≤ K*r)
    (he : ∀ r ∈ Ioc (0:ℝ) 1, ‖e r‖ ≤ K)
    (hrem : ∀ r ∈ Ioc (0:ℝ) 1, ‖z r-w r-(tau:ℂ)*e r‖ ≤ K*tau^2)
    (hwi : IntegrableOn (fun r => r^3*|p r-q r|) (Ioc (0:ℝ) 1))
    (hwb : (∫ r in Ioc (0:ℝ) 1, r^3*|p r-q r|) ≤ K*tau) :
    IntegrableOn (fun r => r54MixedDensity tau (p r) (z r)-
      r61LinearDensity tau (q r) (w r) (e r)) (Ioc (0:ℝ) 1) ∧
    |∫ r in Ioc (0:ℝ) 1, r54MixedDensity tau (p r) (z r)-
      r61LinearDensity tau (q r) (w r) (e r)| ≤ 82*K^4*tau^2 := by
  let S := Ioc (0:ℝ) 1
  let F : ℝ → ℝ := fun r => r54MixedDensity tau (p r) (z r)-
    r61LinearDensity tau (q r) (w r) (e r)-4*tau^3*(p r)^3*(z r).re
  let J : ℝ → ℝ := fun r => 4*tau^3*(p r)^3*(z r).re
  let H : ℝ → ℝ := fun r => r^3*|p r-q r|
  let c := 62*K^4*tau^2
  let b := 4*tau*K^3
  let G : ℝ → ℝ := fun r => c+b*H r
  have hci : IntegrableOn (fun _ : ℝ => c) S := integrableOn_const (by simp [S])
  have hbi : IntegrableOn (fun r => b*H r) S := hwi.const_mul _
  have hGi : IntegrableOn G S := hci.add hbi
  have hFm : Measurable F := by
    unfold F r54MixedDensity r61LinearDensity
    fun_prop
  have hFG : ∀ᵐ r ∂volume.restrict S, ‖F r‖ ≤ G r := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet S from measurableSet_Ioc)] with r hr
    have hrp : r*|p r| ≤ K := by
      calc
        _ ≤ r*(K/(r+tau^2)) := mul_le_mul_of_nonneg_left (hp r hr) hr.1.le
        _ = K*(r/(r+tau^2)) := by ring
        _ ≤ K*1 := mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (add_pos_of_pos_of_nonneg hr.1 (sq_nonneg tau))).2
            (by linarith [sq_nonneg tau])) hK
        _ = _ := mul_one _
    rw [Real.norm_eq_abs]
    exact r61_mixed_initial_pointwise tau r K (p r) (q r) (z r) (w r) (e r)
      ht.le ht1 hr.1 hr.2 hK hrp (hz r hr) (hw r hr) (he r hr) (hrem r hr)
  have hFi : IntegrableOn F S := hGi.mono' hFm.aestronglyMeasurable.restrict hFG
  have hGc : (∫ r in S, G r) = c+b*(∫ r in S, H r) := by
    have hh : (∫ r in S, c+b*H r) =
        (∫ _ in S, c)+(∫ r in S, b*H r) := integral_add hci hbi
    change (∫ r in S, c+b*H r) = _
    rw [hh]
    have hmass : (∫ _ in S, c) = c := by
      simp [S,integral_const,measureReal_def,Measure.restrict_apply,Real.volume_Ioc]
    rw [hmass]
    have hscale : (∫ r in S, b*H r) = b*(∫ r in S, H r) :=
      integral_const_mul b H
    rw [hscale]
  have hFb : |∫ r in S, F r| ≤ 66*K^4*tau^2 := by
    calc
      _ ≤ ∫ r in S, ‖F r‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm F
      _ ≤ ∫ r in S, G r := integral_mono_ae hFi.norm hGi hFG
      _ = c+b*(∫ r in S, H r) := hGc
      _ ≤ c+b*(K*tau) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hwb (by unfold b; positivity))
      _ = _ := by unfold c b; ring
  obtain ⟨hJi,hJb⟩ := r56_cubic_center_integral tau K ht hK p z mp mz hp hzre
  have hsum : (fun r => r54MixedDensity tau (p r) (z r)-
      r61LinearDensity tau (q r) (w r) (e r)) = fun r => F r+J r := by
    funext r
    unfold F J
    ring
  rw [hsum]
  have hadd : (∫ r in S, F r+J r) = (∫ r in S, F r)+(∫ r in S, J r) :=
    integral_add hFi hJi
  refine ⟨hFi.add hJi,?_⟩
  change |∫ r in S, F r+J r| ≤ _
  rw [hadd]
  calc
    _ ≤ |∫ r in S, F r| +|∫ r in S, J r| := abs_add_le _ _
    _ ≤ 66*K^4*tau^2+16*K^4*tau^2 := add_le_add hFb hJb
    _ = _ := by ring

#print axioms r61_mixed_initial_integral
end HBL.V7.Item50
end


/-! R62: close the entire physical mixed-center integral using the
actual compensated tail, rather than a separate asymptotic expansion
at spatial infinity. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50

theorem r62_mixed_initial_halfline (tau B m₀ : ℝ)
    (ht : 0 < tau) (ht1 : tau ≤ 1)
    (p q : ℝ → ℝ) (z w e : ℝ → ℂ)
    (mp : Measurable p) (mz : Measurable z)
    (hlocal : IntegrableOn (fun r => r54MixedDensity tau (p r) (z r)-
      r61LinearDensity tau (q r) (w r) (e r)) (Ioc (0:ℝ) 1))
    (hbound : |∫ r in Ioc (0:ℝ) 1, r54MixedDensity tau (p r) (z r)-
      r61LinearDensity tau (q r) (w r) (e r)| ≤ B*tau^2)
    (hlin : IntegrableOn (fun r => r61LinearDensity tau (q r) (w r) (e r))
      (Ioc (0:ℝ) 1))
    (hphase : (∫ r in Ioc (0:ℝ) 1, r61LinearDensity tau (q r) (w r) (e r)) = m₀)
    (hpt : ∀ r > 1, |p r| ≤ 1/r)
    (hzt : ∀ r > 1, ‖z r‖ ≤ tau/r) :
    IntegrableOn (fun r => r54MixedDensity tau (p r) (z r)) (Ioi (0:ℝ)) ∧
    |(∫ r in Ioi (0:ℝ), r54MixedDensity tau (p r) (z r))-m₀| ≤
      (B+17/3)*tau^2 := by
  let F : ℝ → ℝ := fun r => r54MixedDensity tau (p r) (z r)
  let Q : ℝ → ℝ := fun r => r61LinearDensity tau (q r) (w r) (e r)
  let G : ℝ → ℝ := fun r => 17*tau^4*r^(-4:ℝ)
  have hGi : IntegrableOn G (Ioi (1:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) (by norm_num : (0:ℝ)<1)).const_mul _
  have hFm : Measurable F := by unfold F r54MixedDensity; fun_prop
  have hFG : ∀ᵐ r ∂volume.restrict (Ioi (1:ℝ)), ‖F r‖ ≤ G r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hA : |tau*p r| ≤ tau/r := by
      rw [abs_mul,abs_of_nonneg ht.le]
      exact (mul_le_mul_of_nonneg_left (hpt r hr) ht.le).trans_eq (by ring)
    have hB : ‖((tau*p r:ℝ):ℂ)+z r‖ ≤ 2*(tau/r) := by
      calc
        _ ≤ ‖((tau*p r:ℝ):ℂ)‖+‖z r‖ := norm_add_le _ _
        _ ≤ tau/r+tau/r := by
          rw [Complex.norm_real,Real.norm_eq_abs]
          exact add_le_add hA (hzt r hr)
        _ = _ := by ring
    rw [Real.norm_eq_abs]
    unfold F r54MixedDensity G
    calc
      _ ≤ |‖((tau*p r:ℝ):ℂ)+z r‖^4| +|(tau*p r)^4| := by
        simpa only [sub_eq_add_neg,abs_neg] using
          (abs_add_le (‖((tau*p r:ℝ):ℂ)+z r‖^4) (-((tau*p r)^4)))
      _ ≤ (2*(tau/r))^4+(tau/r)^4 := by
        rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 4),abs_pow]
        exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hB 4)
          (pow_le_pow_left₀ (abs_nonneg _) hA 4)
      _ = _ := by
        rw [Real.rpow_neg hr0.le,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        ring
  have htail : IntegrableOn F (Ioi (1:ℝ)) :=
    hGi.mono' hFm.aestronglyMeasurable.restrict hFG
  have hGint : (∫ r in Ioi (1:ℝ), G r) = (17/3)*tau^4 := by
    unfold G
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (a := -4) (by norm_num) (by norm_num)]
    norm_num; ring
  have htailb : |∫ r in Ioi (1:ℝ), F r| ≤ (17/3)*tau^2 := by
    have ht2 : tau^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ ht.le ht1 2
    have ht4 : tau^4 ≤ tau^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left ht2 (sq_nonneg tau)]
    calc
      _ ≤ ∫ r in Ioi (1:ℝ), ‖F r‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm F
      _ ≤ ∫ r in Ioi (1:ℝ), G r := integral_mono_ae htail.norm hGi hFG
      _ = (17/3)*tau^4 := hGint
      _ ≤ _ := mul_le_mul_of_nonneg_left ht4 (by norm_num)
  have hsub : IntegrableOn (fun r => F r-Q r) (Ioc (0:ℝ) 1) := hlocal
  have hQi : IntegrableOn Q (Ioc (0:ℝ) 1) := hlin
  have hFi : IntegrableOn F (Ioc (0:ℝ) 1) := by
    have h := hsub.add hQi
    change IntegrableOn (fun r => (F r-Q r)+Q r) (Ioc (0:ℝ) 1) at h
    simpa only [sub_add_cancel] using h
  have hlocb : |(∫ r in Ioc (0:ℝ) 1, F r)-m₀| ≤ B*tau^2 := by
    have he : (∫ r in Ioc (0:ℝ) 1, F r-Q r) =
        (∫ r in Ioc (0:ℝ) 1, F r)-(∫ r in Ioc (0:ℝ) 1, Q r) :=
      integral_sub hFi hQi
    have hb : |∫ r in Ioc (0:ℝ) 1, F r-Q r| ≤ B*tau^2 := hbound
    have hq : (∫ r in Ioc (0:ℝ) 1, Q r) = m₀ := hphase
    rwa [he,hq] at hb
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext r
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      by_cases hr : r ≤ 1
      · exact Or.inl ⟨h,hr⟩
      · exact Or.inr (lt_of_not_ge hr)
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := by
    refine Set.disjoint_left.mpr ?_
    intro r hr hr'
    exact (not_lt_of_ge hr.2) hr'
  have hall : IntegrableOn F (Ioi (0:ℝ)) := hu ▸ hFi.union htail
  have hint := setIntegral_union hd measurableSet_Ioi hFi htail
  rw [hu] at hint
  refine ⟨hall,?_⟩
  change |(∫ r in Ioi (0:ℝ), F r)-m₀| ≤ _
  rw [hint,show (∫ r in Ioc (0:ℝ) 1, F r)+(∫ r in Ioi (1:ℝ), F r)-m₀ =
      ((∫ r in Ioc (0:ℝ) 1, F r)-m₀)+(∫ r in Ioi (1:ℝ), F r) by ring]
  calc
    _ ≤ |(∫ r in Ioc (0:ℝ) 1, F r)-m₀| +|∫ r in Ioi (1:ℝ), F r| := abs_add_le _ _
    _ ≤ B*tau^2+(17/3)*tau^2 := add_le_add hlocb htailb
    _ = _ := by ring

#print axioms r62_mixed_initial_halfline
end HBL.V7.Item50
end


/-! R63: assemble the concrete spatial envelopes into the original
three-step center calibration. No integral estimate for the center
map, its initial value, or its Lipschitz constant is an input. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def r63PureConstant (K Z r₀ : ℝ) : ℝ :=
  let b := 4*K*Z^2
  36*b^2*(Real.pi/2)+96*b^3+64*b^4+4*K/r₀+
    2*Z*((8*K+6*K^2)*(Real.pi/2))

set_option maxHeartbeats 1000000 in
theorem r63_calibration_from_profiles (tau C K Z r₀ m m₀ : ℝ)
    (A A₂ chi theta : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (q : ℝ → ℝ)
    (zeta w e : ℝ → ℂ)
    (ht : 0 < tau) (ht1 : tau ≤ 1) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hZ : 1 ≤ Z) (hZm : |m| +1 ≤ Z) (hr₀ : 0 < r₀)
    (ha : C*tau^2 ≤ 1/2) (hk : C*tau ≤ 1/2)
    (hCS : |4*Real.pi*hartreeKappa| *r63PureConstant K Z r₀*Z ≤ C/2)
    (hCL : |4*Real.pi*hartreeKappa| *r63PureConstant K Z r₀ ≤ C/2)
    (hCM : |4*Real.pi*hartreeKappa| *(82*K^4+17/3) ≤ C/2)
    (hCD : |4*Real.pi*hartreeKappa| *(40*K^4) ≤ C/2)
    (mA : Measurable A) (mA₂ : Measurable A₂) (mc : Measurable chi)
    (mt : Measurable theta) (mp : ∀ x, Measurable (p x))
    (mq : Measurable q) (mz : Measurable zeta) (mw : Measurable w)
    (me : Measurable e)
    (hA : ∀ r > 0, |A r| ≤ K)
    (hA₂ : ∀ r > 0, |A₂ r| ≤ K*(1+r))
    (hc : ∀ r > 0, 0 ≤ chi r ∧ chi r ≤ 1)
    (hth : ∀ r > 0, 0 ≤ theta r ∧ theta r ≤ 1)
    (hc1 : ∀ r ∈ Ioc (0:ℝ) (r₀/tau^2), chi r=1)
    (hout : ∀ r > (tau^2)⁻¹, chi r=0 ∧ theta r=0)
    (hb : ∀ x, |x-m| ≤ 1 → ∀ r, tau^2*p x (tau^2*r) =
      bubble r+r56G (tau^2) x A chi r+r56H (tau^2) x A₂ theta r)
    (hp : ∀ r ∈ Ioc (0:ℝ) 1, |p m r| ≤ K/(r+tau^2))
    (hz : ∀ r ∈ Ioc (0:ℝ) 1, ‖zeta r‖ ≤ K*r)
    (hzre : ∀ r ∈ Ioc (0:ℝ) 1, |(zeta r).re| ≤ 2*K*r^2)
    (hw : ∀ r ∈ Ioc (0:ℝ) 1, ‖w r‖ ≤ K*r)
    (he : ∀ r ∈ Ioc (0:ℝ) 1, ‖e r‖ ≤ K)
    (hrem : ∀ r ∈ Ioc (0:ℝ) 1, ‖zeta r-w r-(tau:ℂ)*e r‖ ≤ K*tau^2)
    (hwi : IntegrableOn (fun r => r^3*|p m r-q r|) (Ioc (0:ℝ) 1))
    (hwb : (∫ r in Ioc (0:ℝ) 1, r^3*|p m r-q r|) ≤ K*tau)
    (hlin : IntegrableOn (fun r => r61LinearDensity tau (q r) (w r) (e r))
      (Ioc (0:ℝ) 1))
    (hphase : (∫ r in Ioc (0:ℝ) 1, r61LinearDensity tau (q r) (w r) (e r)) = m₀)
    (hm : m=(4*Real.pi*hartreeKappa)*m₀)
    (hpt : ∀ r > 1, |p m r| ≤ 1/r)
    (hzt : ∀ r > 1, ‖zeta r‖ ≤ tau/r)
    (hpall : ∀ x, |x-m| ≤ 1 → ∀ r ∈ Ioc (0:ℝ) 1, r*|p x r| ≤ K)
    (hpd : ∀ x y, |x-m| ≤ 1 → |y-m| ≤ 1 → ∀ r ∈ Ioc (0:ℝ) 1,
      |p x r-p y r| ≤ K*|x-y|)
    (hpo : ∀ x y, |x-m| ≤ 1 → |y-m| ≤ 1 → ∀ r > 1, p x r=p y r) :
    let V := r58ActualAnsatz tau p zeta
    let z := r53Three (r53CenterMap (tau^2) A A₂ V) m
    |z-m| ≤ 2*C*tau^2 ∧
      Integrable (fun x : Item14.X =>
        physicalHartreeKernel x*r53CenterDensity (tau^2) A A₂ V z ‖x‖) ∧
      |hartreeKappa*(∫ x : Item14.X,
        physicalHartreeKernel x*r53CenterDensity (tau^2) A A₂ V z ‖x‖)
        -tau^2*z| ≤ C^4*tau^7 := by
  let L := tau^2
  let c := 4*Real.pi*hartreeKappa
  let P := r63PureConstant K Z r₀
  let S (x : ℝ) := r56PureDensity L x A A₂ chi theta
  let M (x : ℝ) (r : ℝ) := r54MixedDensity tau (p x r) (zeta r)
  have hL : 0 < L := sq_pos_of_pos ht
  have hL1 : L ≤ 1 := by
    unfold L
    simpa only [one_pow] using pow_le_pow_left₀ ht.le ht1 2
  have hxZ (x : ℝ) (hx : |x-m| ≤ 1) : |x| ≤ Z := by
    calc
      _ = |(x-m)+m| := by rw [sub_add_cancel]
      _ ≤ |x-m| +|m| := abs_add_le _ _
      _ ≤ Z := by linarith
  have hmZ : |m| ≤ Z := hxZ m (by simp)
  have hPd (x y : ℝ) (hx : |x| ≤ Z) (hy : |y| ≤ Z) :
      IntegrableOn (fun r => S x r-S y r) (Ioi (0:ℝ)) ∧
      |∫ r in Ioi (0:ℝ), S x r-S y r| ≤ P*L^2*|x-y| :=
    r59_pure_scaled_difference L K Z r₀ x y hL hL1 hK hZ hr₀ hx hy
      A A₂ chi theta mA mA₂ mc mt hA hA₂ hc hth hc1 hout
  have hzero (r : ℝ) : S 0 r=0 := by
    unfold S r56PureDensity r56G r56H
    ring
  have hSi (x : ℝ) (hx : |x-m| ≤ 1) : IntegrableOn (S x) (Ioi (0:ℝ)) := by
    have h := (hPd x 0 (hxZ x hx) (by simpa only [abs_zero] using (show 0 ≤ Z by linarith))).1
    simpa only [hzero,sub_zero] using h
  have hSinit : |r58PureIntegral tau A A₂ chi theta m| ≤ (C/2)*tau^2 := by
    have h := (hPd m 0 hmZ (by simpa only [abs_zero] using (show 0 ≤ Z by linarith))).2
    simp only [hzero,sub_zero] at h
    change |(c/L)*(∫ r in Ioi (0:ℝ), S m r)| ≤ (C/2)*L
    rw [abs_mul,abs_div,abs_of_nonneg hL.le]
    calc
      _ ≤ (|c|/L)*(P*L^2*|m|) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (|c| *P*L)*|m| := by field_simp [hL.ne']
      _ ≤ (|c| *P*L)*Z := mul_le_mul_of_nonneg_left hmZ (by unfold P r63PureConstant; positivity)
      _ = (|c| *P*Z)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCS hL.le
  have hSlip (x y : ℝ) (hx : |x-m| ≤ 1) (hy : |y-m| ≤ 1) :
      |r58PureIntegral tau A A₂ chi theta x-r58PureIntegral tau A A₂ chi theta y|
        ≤ (C/2)*tau^2*|x-y| := by
    have h := (hPd x y (hxZ x hx) (hxZ y hy)).2
    have heq : (∫ r in Ioi (0:ℝ), S x r-S y r) =
        (∫ r in Ioi (0:ℝ), S x r)-(∫ r in Ioi (0:ℝ), S y r) :=
      integral_sub (hSi x hx) (hSi y hy)
    change |(c/L)*(∫ r in Ioi (0:ℝ), S x r)-
      (c/L)*(∫ r in Ioi (0:ℝ), S y r)| ≤ (C/2)*L*|x-y|
    rw [← mul_sub,← heq,abs_mul,abs_div,abs_of_nonneg hL.le]
    calc
      _ ≤ (|c|/L)*(P*L^2*|x-y|) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (|c| *P)*L*|x-y| := by field_simp [hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hL.le) (abs_nonneg _)
  obtain ⟨hi,hbi⟩ := r61_mixed_initial_integral tau K ht ht1 hK (p m) q zeta w e
    (mp m) mq mz mw me hp hz hzre hw he hrem hwi hwb
  obtain ⟨hMi₀,hMb₀⟩ := r62_mixed_initial_halfline tau (82*K^4) m₀ ht ht1
    (p m) q zeta w e (mp m) mz hi hbi hlin hphase hpt hzt
  have hMd (x y : ℝ) (hx : |x-m| ≤ 1) (hy : |y-m| ≤ 1) :
      IntegrableOn (fun r => M x r-M y r) (Ioi (0:ℝ)) ∧
      |∫ r in Ioi (0:ℝ), M x r-M y r| ≤ 40*tau*K^4*|x-y| :=
    r54_mixed_center_integral tau K |x-y| (p x) (p y) zeta ht.le ht1 hK
      (mp x) (mp y) mz
      (fun r hr => ⟨hpall x hx r hr,hpall y hy r hr,hz r hr,
        (Complex.abs_re_le_norm _).trans (hz r hr),hzre r hr,hpd x y hx hy r hr⟩)
      (hpo x y hx hy)
  have hMi (x : ℝ) (hx : |x-m| ≤ 1) : IntegrableOn (M x) (Ioi (0:ℝ)) := by
    have hh := (hMd x m hx (by simp)).1.add hMi₀
    change IntegrableOn (fun r => (M x r-M m r)+M m r) (Ioi (0:ℝ)) at hh
    simpa only [sub_add_cancel] using hh
  have hMinit : |r58MixedIntegral tau p zeta m-m| ≤ (C/2)*tau^2 := by
    change |c*(∫ r in Ioi (0:ℝ), M m r)-m| ≤ _
    have hmc : m=c*m₀ := hm
    have hh : c*(∫ r in Ioi (0:ℝ), M m r)-m =
        c*((∫ r in Ioi (0:ℝ), M m r)-m₀) := by
      linarith only [hmc]
    rw [hh,abs_mul]
    calc
      _ ≤ |c| *((82*K^4+17/3)*tau^2) := mul_le_mul_of_nonneg_left hMb₀ (abs_nonneg _)
      _ = (|c| *(82*K^4+17/3))*tau^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCM (sq_nonneg _)
  have hMlip (x y : ℝ) (hx : |x-m| ≤ 1) (hy : |y-m| ≤ 1) :
      |r58MixedIntegral tau p zeta x-r58MixedIntegral tau p zeta y|
        ≤ (C/2)*tau*|x-y| := by
    have heq : (∫ r in Ioi (0:ℝ), M x r-M y r) =
        (∫ r in Ioi (0:ℝ), M x r)-(∫ r in Ioi (0:ℝ), M y r) :=
      integral_sub (hMi x hx) (hMi y hy)
    change |c*(∫ r in Ioi (0:ℝ), M x r)-c*(∫ r in Ioi (0:ℝ), M y r)| ≤ _
    rw [← mul_sub,← heq,abs_mul]
    calc
      _ ≤ |c| *(40*tau*K^4*|x-y|) :=
        mul_le_mul_of_nonneg_left (hMd x y hx hy).2 (abs_nonneg _)
      _ = (|c| *(40*K^4))*tau*|x-y| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD ht.le) (abs_nonneg _)
  exact r58_calibration_from_integrals tau C m A A₂ chi theta p zeta
    ht ht1 hC ha hk hb hSi hMi hSinit hMinit hSlip hMlip

#print axioms r63_calibration_from_profiles
end HBL.V7.Item50
end


/-! R64: actual inner residual integration. The centered-potential
error from R37 has scaled gradient envelope tau/r²+tau²/r in the
inner shells. Integrate that envelope in the physical Cartesian
measure, rather than adding another shell summation hypothesis. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50

theorem r64_inner_residual_gradient_integral {E : Type*} [NormedAddCommGroup E]
    (tau K D : ℝ) (_ht : 0 ≤ tau) (_hK : 0 ≤ K) (hD : 1 ≤ D)
    (hscale : tau^2*D ≤ 1)
    (f : Item14.X → E) (hf : AEStronglyMeasurable f volume)
    (hsmall : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ K*tau)
    (hmid : ∀ x, 1 < ‖x‖ → ‖x‖ ≤ D →
      ‖f x‖ ≤ K*(tau/‖x‖^2+tau^2/‖x‖))
    (hout : ∀ x, D < ‖x‖ → f x=0) :
    Integrable (fun x => ‖f x‖^2) ∧
    (∫ x, ‖f x‖^2) ≤ 24*Real.pi*K^2*tau^2 := by
  let N : Item14.X → ℝ := fun x => nearKernelRadial 1 ‖x‖
  let F : Item14.X → ℝ := fun x => farKernelSquareRadial 1 ‖x‖
  let T : Item14.X → ℝ := fun x => nearKernelRadial D ‖x‖
  let a := 2*K^2*tau^2
  let b := 2*K^2*tau^4
  let G : Item14.X → ℝ := fun x => a*(N x+F x)+b*T x
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hn : Integrable N := near_kernel_integrable 1 one_pos
  have hfar : Integrable F := far_kernel_square_integrable 1 one_pos
  have hT : Integrable T := near_kernel_integrable D hD0
  have hG : Integrable G := ((hn.add hfar).const_mul a).add (hT.const_mul b)
  have hmajor : ∀ᵐ x ∂volume, ‖f x‖^2 ≤ G x := by
    filter_upwards [Measure.ae_ne (volume : Measure Item14.X) 0] with x hx
    let r := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    have hTn : 0 ≤ T x := by
      unfold T nearKernelRadial
      split_ifs <;> positivity
    have hbn : 0 ≤ b*T x := mul_nonneg (by unfold b; positivity) hTn
    by_cases hs : r ≤ 1
    · have hr2 : r^2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hr.le hs 2
      have hi : 1 ≤ (r^2)⁻¹ := by
        simpa only [one_div,inv_one] using one_div_le_one_div_of_le (sq_pos_of_pos hr) hr2
      have hh : ‖f x‖^2 ≤ (K*tau)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hsmall x hs) 2
      unfold G N F nearKernelRadial farKernelSquareRadial
      change ‖f x‖^2 ≤ a*((if r ≤ 1 then (r^2)⁻¹ else 0)+
        (if 1 < r then (r^4)⁻¹ else 0))+b*T x
      rw [ite_eq_left hs,ite_eq_right (not_lt_of_ge hs),add_zero]
      calc
        _ ≤ (K*tau)^2 := hh
        _ ≤ a := by unfold a; nlinarith [sq_nonneg (K*tau)]
        _ = a*1 := by ring
        _ ≤ a*(r^2)⁻¹ := mul_le_mul_of_nonneg_left hi (by unfold a; positivity)
        _ ≤ _ := le_add_of_nonneg_right hbn
    · have hs' : 1 < r := lt_of_not_ge hs
      by_cases hd : r ≤ D
      · have hh : ‖f x‖^2 ≤ (K*(tau/r^2+tau^2/r))^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hmid x hs' hd) 2
        have hab : (K*(tau/r^2+tau^2/r))^2 ≤
            2*(K*(tau/r^2))^2+2*(K*(tau^2/r))^2 := by
          nlinarith only [sq_nonneg (K*(tau/r^2)-K*(tau^2/r))]
        unfold G N F T nearKernelRadial farKernelSquareRadial
        change ‖f x‖^2 ≤ a*((if r ≤ 1 then (r^2)⁻¹ else 0)+
          (if 1 < r then (r^4)⁻¹ else 0))+b*(if r ≤ D then (r^2)⁻¹ else 0)
        rw [ite_eq_right hs,ite_eq_left hs',zero_add,ite_eq_left hd]
        calc
          _ ≤ _ := hh.trans hab
          _ = _ := by
            unfold a b
            simp only [mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide,div_eq_mul_inv]
            ring
      · have he : f x=0 := hout x (lt_of_not_ge hd)
        unfold G N F T nearKernelRadial farKernelSquareRadial
        change ‖f x‖^2 ≤ a*((if r ≤ 1 then (r^2)⁻¹ else 0)+
          (if 1 < r then (r^4)⁻¹ else 0))+b*(if r ≤ D then (r^2)⁻¹ else 0)
        rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ite_eq_right hs,ite_eq_left hs',ite_eq_right hd]
        unfold a b
        positivity
  have hfi : Integrable (fun x => ‖f x‖^2) := by
    apply hG.mono' (hf.norm.pow 2)
    filter_upwards [hmajor] with x hx
    change ‖‖f x‖^2‖ ≤ G x
    rw [Real.norm_of_nonneg (sq_nonneg ‖f x‖)]
    exact hx
  have hGi : (∫ x, G x) = 24*Real.pi*K^2*tau^2-
      8*Real.pi*K^2*tau^2*(1-tau^2*D) := by
    have he : (∫ x, G x) =
        (∫ x, a*(N x+F x))+(∫ x, b*T x) :=
      integral_add ((hn.add hfar).const_mul a) (hT.const_mul b)
    rw [he]
    have heN : (∫ x, N x+F x)=(∫ x, N x)+(∫ x, F x) := integral_add hn hfar
    have h1 : (∫ x, a*(N x+F x))=a*(∫ x, N x+F x) := integral_const_mul _ _
    have h2 : (∫ x, b*T x)=b*(∫ x, T x) := integral_const_mul _ _
    rw [h1,h2,heN]
    unfold N F T a b
    rw [near_kernel_mass 1 one_pos,far_kernel_square_mass 1 one_pos,near_kernel_mass D hD0]
    ring
  refine ⟨hfi,?_⟩
  calc
    _ ≤ ∫ x, G x := integral_mono_ae hfi hG hmajor
    _ = _ := hGi
    _ ≤ _ := sub_le_self _ (by
      apply mul_nonneg
      · positivity
      · exact sub_nonneg.mpr hscale)

#print axioms r64_inner_residual_gradient_integral
end HBL.V7.Item50
end


/-! R65: integrate the actual centered inverse-square far kernel.
The even pair is retained before integration, so the estimate also
works for bounded radial densities whose separate center and
off-center integrals need not converge. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50
open HBL.Modulation.Monopole

def r65CenteredFarRow (A : ℝ) (f : ℝ → ℝ) (x y : Item14.X) : ℝ :=
  if A ≤ ‖y‖ then
    (((‖x-y‖^2)⁻¹+(‖x+y‖^2)⁻¹)/2-(‖y‖^2)⁻¹)*f ‖y‖
  else 0

theorem r65_centered_far_integral (A : ℝ) (hA : 0 < A)
    (f : ℝ → ℝ) (hf : Measurable f) (x : Item14.X)
    (hx : 2*‖x‖ ≤ A)
    (hi : IntegrableOn (fun r => |f r| / r^2) (Ici A)) :
    Integrable (r65CenteredFarRow A f x) ∧
    |∫ y, r65CenteredFarRow A f x y| ≤
      24*Real.pi*‖x‖^2*(∫ r in Ici A, |f r| / r^2) := by
  let n : ℝ → ℝ := (Ici A).indicator (fun r => |f r| / r^2)
  have hn : IntegrableOn n (Ioi (0:ℝ)) :=
    (hi.integrable_indicator measurableSet_Ici).integrableOn
  let G : Item14.X → ℝ := fun y =>
    6*‖x‖^2*(physicalHartreeKernel y*n ‖y‖)
  obtain ⟨hrow, _⟩ := r53_origin_density n hn
  have hG : Integrable G := hrow.const_mul _
  have hF : Measurable (r65CenteredFarRow A f x) := by
    unfold r65CenteredFarRow
    have hs : MeasurableSet {y : Item14.X | A ≤ ‖y‖} :=
      measurableSet_le measurable_const continuous_norm.measurable
    exact Measurable.ite hs (by fun_prop) measurable_const
  have hmajor (y : Item14.X) : ‖r65CenteredFarRow A f x y‖ ≤ G y := by
    by_cases h : A ≤ ‖y‖
    · have hy0 : 0 < ‖y‖ := hA.trans_le h
      have hy : y ≠ 0 := norm_pos_iff.mp hy0
      have hk := centered_physical_kernel x y hy (hx.trans h)
      unfold r65CenteredFarRow G n
      rw [ite_eq_left h,indicator_of_mem (show ‖y‖ ∈ Ici A from h),Real.norm_eq_abs,abs_mul]
      calc
        _ ≤ (6*‖x‖^2/‖y‖^4)*|f ‖y‖| :=
          mul_le_mul_of_nonneg_right hk (abs_nonneg _)
        _ = _ := by
          unfold physicalHartreeKernel
          rw [show ‖y‖^4=(‖y‖^2)^2 by ring]
          field_simp [hy0.ne']
    · unfold r65CenteredFarRow G n
      rw [ite_eq_right h,indicator_of_notMem (show ‖y‖ ∉ Ici A from h)]
      simp
  have hni : (∫ r in Ioi (0:ℝ), n r) = ∫ r in Ici A, |f r| / r^2 := by
    unfold n
    rw [setIntegral_indicator measurableSet_Ici]
    have he : Ioi (0:ℝ) ∩ Ici A = Ici A := by
      ext r
      exact ⟨fun h => h.2,fun h => ⟨hA.trans_le h,h⟩⟩
    rw [he]
  have hR : (∫ y : Item14.X, physicalHartreeKernel y*n ‖y‖) =
      4*Real.pi*(∫ r in Ioi (0:ℝ), n r) := by
    let N : ℝ → ℝ := fun r => (r^2)⁻¹*n r
    have he : (fun r : ℝ => r^2*N r) =ᵐ[volume.restrict (Ioi (0:ℝ))] n := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      have hp : 0 < r := hr
      unfold N
      rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'),one_mul]
    change (∫ y : Item14.X, N ‖y‖) = _
    rw [physicalRadial3_integral N,integral_congr_ae he]
  have hGi : (∫ y, G y) = 24*Real.pi*‖x‖^2*(∫ r in Ici A, |f r| / r^2) := by
    unfold G
    rw [integral_const_mul,hR,hni]
    ring
  have hFi : Integrable (r65CenteredFarRow A f x) :=
    hG.mono' hF.aestronglyMeasurable (Eventually.of_forall hmajor)
  refine ⟨hFi,?_⟩
  calc
    _ ≤ ∫ y, G y := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_of_norm_le hG (Eventually.of_forall hmajor)
    _ = _ := hGi

#print axioms r65_centered_far_integral
end HBL.V7.Item50
end


/-! R66: close the weighted far-tail budget of R37 directly.
The inner logarithmic integral is replaced by
tau²/r <= tau/r² + tau³, so no dyadic summation or logarithmic
asymptotic is needed for this part of the actual residual. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50

set_option maxHeartbeats 1000000 in
theorem r66_density_weighted_tail (tau K D U B : ℝ)
    (ht : 0 < tau) (hK : 0 ≤ K) (hD : 1 ≤ D) (hDU : D ≤ U)
    (hDinv : D⁻¹ ≤ 2*tau) (hU : tau^2*U ≤ B) (hB : 0 ≤ B)
    (f : ℝ → ℝ) (hf : Measurable f)
    (hinner : ∀ r > 1, r ≤ D → |f r| ≤ K*tau^2*(1+r))
    (hmiddle : ∀ r > D, r ≤ U → |f r| ≤ K*(1+tau^3*r^2+tau^5*r^3))
    (htail : ∀ r > U, |f r| ≤ K) :
    IntegrableOn (fun r => |f r| / r^2) (Ioi (1:ℝ)) ∧
    (∫ r in Ioi (1:ℝ), |f r| / r^2) ≤
      K*(4+B*(3+B))*tau := by
  let P : ℝ → ℝ := fun r => r^(-2:ℝ)
  let Q : ℝ → ℝ := (Ioi D).indicator P
  let J : ℝ → ℝ := (Ioc (1:ℝ) U).indicator (fun _ => (1:ℝ))
  let a := 2*K*tau
  let b := K*(3+B)*tau^3
  let G : ℝ → ℝ := fun r => a*P r+K*Q r+b*J r
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hU1 : 1 ≤ U := hD.trans hDU
  have hPi : IntegrableOn P (Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) one_pos
  have hQi : IntegrableOn Q (Ioi (1:ℝ)) :=
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hD0).integrable_indicator
      measurableSet_Ioi).integrableOn
  have hJi : IntegrableOn J (Ioi (1:ℝ)) :=
    ((integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 1 U)).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hGi : IntegrableOn G (Ioi (1:ℝ)) :=
    ((hPi.const_mul a).add (hQi.const_mul K)).add (hJi.const_mul b)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hmajor : ∀ᵐ r ∂volume.restrict (Ioi (1:ℝ)), ‖|f r| / r^2‖ ≤ G r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    have hr1 : 1 < r := hr
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hr2 : 0 < r^2 := sq_pos_of_pos hr0
    have hP : P r = (r^2)⁻¹ := by
      unfold P
      rw [Real.rpow_neg hr0.le,Real.rpow_two]
    have hP0 : 0 ≤ P r := by rw [hP]; positivity
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hr2.le)]
    by_cases hd : r ≤ D
    · have hu : r ≤ U := hd.trans hDU
      have htr : tau*r ≤ 1+(tau*r)^2 := by
        nlinarith [sq_nonneg (tau*r-1/2)]
      have hraw : |f r| ≤ (2*K*tau)*(1+(tau*r)^2) := by
        calc
          _ ≤ K*tau^2*(1+r) := hinner r hr hd
          _ ≤ K*tau^2*(2*r) := mul_le_mul_of_nonneg_left (by linarith only [hr1]) (by positivity)
          _ = (2*K*tau)*(tau*r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htr ha
      have hinner' : |f r| / r^2 ≤ a*P r+2*K*tau^3 := by
        apply (div_le_iff₀ hr2).2
        rw [hP]
        calc
          _ ≤ (2*K*tau)*(1+(tau*r)^2) := hraw
          _ = _ := by
            rw [add_mul,mul_assoc a,inv_mul_cancel₀ hr2.ne',mul_one]
            unfold a
            ring
      have hb2 : 2*K*tau^3 ≤ b := by
        unfold b
        nlinarith [mul_nonneg (mul_nonneg hK (pow_nonneg ht.le 3))
          (show 0 ≤ 1+B by positivity)]
      unfold G Q J
      rw [indicator_of_notMem (show r ∉ Ioi D from not_lt_of_ge hd),
        indicator_of_mem (show r ∈ Ioc (1:ℝ) U from ⟨hr,hu⟩),mul_zero,add_zero,mul_one]
      exact hinner'.trans (add_le_add le_rfl hb2)
    · have hd' : D < r := lt_of_not_ge hd
      by_cases hu : r ≤ U
      · have hru : tau^2*r ≤ B :=
          (mul_le_mul_of_nonneg_left hu (sq_nonneg tau)).trans hU
        have hmid : |f r| / r^2 ≤ K*P r+K*(1+B)*tau^3 := by
          apply (div_le_iff₀ hr2).2
          rw [hP,add_mul,mul_assoc K,inv_mul_cancel₀ hr2.ne',mul_one]
          have hh := mul_le_mul_of_nonneg_left hru (show 0 ≤ K*tau^3*r^2 by positivity)
          nlinarith only [hmiddle r hd' hu,hh]
        have hb2 : K*(1+B)*tau^3 ≤ b := by
          unfold b
          nlinarith [mul_nonneg hK (pow_nonneg ht.le 3)]
        unfold G Q J
        rw [indicator_of_mem (show r ∈ Ioi D from hd'),
          indicator_of_mem (show r ∈ Ioc (1:ℝ) U from ⟨hr,hu⟩),mul_one]
        exact hmid.trans ((add_le_add le_rfl hb2).trans
          (by linarith only [mul_nonneg ha hP0]))
      · have hu' : U < r := lt_of_not_ge hu
        have htail' : |f r| / r^2 ≤ K*P r := by
          rw [hP,← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (htail r hu') hr2.le
        unfold G Q J
        rw [indicator_of_mem (show r ∈ Ioi D from hd'),
          indicator_of_notMem (show r ∉ Ioc (1:ℝ) U from fun h => hu h.2),mul_zero,add_zero]
        exact htail'.trans (le_add_of_nonneg_left (mul_nonneg ha hP0))
  have hfi : IntegrableOn (fun r => |f r| / r^2) (Ioi (1:ℝ)) := by
    have hm : Measurable (fun r => |f r| / r^2) := by fun_prop
    exact hGi.mono' hm.aestronglyMeasurable.restrict hmajor
  have hPint : (∫ r in Ioi (1:ℝ), P r) = 1 := by
    unfold P
    rw [integral_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos]
    norm_num
  have hQint : (∫ r in Ioi (1:ℝ), Q r) = D⁻¹ := by
    unfold Q P
    rw [setIntegral_indicator measurableSet_Ioi]
    have hs : Ioi (1:ℝ) ∩ Ioi D=Ioi D := by
      ext r
      exact ⟨fun h => h.2,fun h => ⟨hD.trans_lt h,h⟩⟩
    rw [hs,integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hD0,
      show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg hD0.le,Real.rpow_one]
    ring
  have hJint : (∫ r in Ioi (1:ℝ), J r) = U-1 := by
    unfold J
    rw [setIntegral_indicator measurableSet_Ioc,
      show Ioi (1:ℝ) ∩ Ioc 1 U=Ioc 1 U by ext r; simp only [mem_inter_iff,mem_Ioi,mem_Ioc]; tauto]
    simp [integral_const,measureReal_def,Measure.restrict_apply,Real.volume_Ioc,hU1]
  have hGint : (∫ r in Ioi (1:ℝ), G r)=a+K*D⁻¹+b*(U-1) := by
    have he : (∫ r in Ioi (1:ℝ), G r)=
        (∫ r in Ioi (1:ℝ), a*P r+K*Q r)+(∫ r in Ioi (1:ℝ), b*J r) :=
      integral_add ((hPi.const_mul a).add (hQi.const_mul K)) (hJi.const_mul b)
    have he2 : (∫ r in Ioi (1:ℝ), a*P r+K*Q r)=
        (∫ r in Ioi (1:ℝ), a*P r)+(∫ r in Ioi (1:ℝ), K*Q r) :=
      integral_add (hPi.const_mul a) (hQi.const_mul K)
    rw [he,he2,integral_const_mul,integral_const_mul,integral_const_mul,hPint,hQint,hJint,mul_one]
  have hlast : b*(U-1) ≤ K*(3+B)*B*tau := by
    calc
      _ ≤ b*U := mul_le_mul_of_nonneg_left (by linarith) hb
      _ = (K*(3+B)*tau)*(tau^2*U) := by unfold b; ring
      _ ≤ (K*(3+B)*tau)*B := mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by ring
  refine ⟨hfi,?_⟩
  calc
    _ ≤ ∫ r in Ioi (1:ℝ), G r := integral_mono_ae hfi hGi (by
      filter_upwards [hmajor] with r hr
      rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg r))] at hr
      exact hr)
    _ = a+K*D⁻¹+b*(U-1) := hGint
    _ ≤ a+K*(2*tau)+K*(3+B)*B*tau :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDinv hK)) hlast
    _ = _ := by unfold a; ring

#print axioms r66_density_weighted_tail
end HBL.V7.Item50
end


/-! R67: use the three actual R37 density regions in the Cartesian
centered far convolution. No separate weighted tail integral bound
or integrability is assumed. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item50

theorem r67_centered_far_from_density (tau K D U B A : ℝ)
    (ht : 0 < tau) (hK : 0 ≤ K) (hD : 1 ≤ D) (hDU : D ≤ U)
    (hDinv : D⁻¹ ≤ 2*tau) (hU : tau^2*U ≤ B) (hB : 0 ≤ B)
    (hA : 1 < A) (f : ℝ → ℝ) (hf : Measurable f) (x : Item14.X)
    (hx : 2*‖x‖ ≤ A)
    (hinner : ∀ r > 1, r ≤ D → |f r| ≤ K*tau^2*(1+r))
    (hmiddle : ∀ r > D, r ≤ U → |f r| ≤ K*(1+tau^3*r^2+tau^5*r^3))
    (htail : ∀ r > U, |f r| ≤ K) :
    Integrable (r65CenteredFarRow A f x) ∧
    |∫ y, r65CenteredFarRow A f x y| ≤
      24*Real.pi*‖x‖^2*(K*(4+B*(3+B))*tau) := by
  obtain ⟨hi,hb⟩ := r66_density_weighted_tail tau K D U B ht hK hD hDU
    hDinv hU hB f hf hinner hmiddle htail
  have hsub : Ici A ⊆ Ioi (1:ℝ) := fun _ hr => hA.trans_le hr
  have hia := hi.mono_set hsub
  have hba : (∫ r in Ici A, |f r| / r^2) ≤
      ∫ r in Ioi (1:ℝ), |f r| / r^2 :=
    setIntegral_mono_set hi (Eventually.of_forall (fun r => div_nonneg (abs_nonneg _) (sq_nonneg r)))
      (Eventually.of_forall hsub)
  obtain ⟨hrow,hrowb⟩ := r65_centered_far_integral A (zero_lt_one.trans hA) f hf x hx hia
  exact ⟨hrow,hrowb.trans (mul_le_mul_of_nonneg_left (hba.trans hb) (by positivity))⟩

#print axioms r67_centered_far_from_density
end HBL.V7.Item50
end


/-! R68: reuse the original v7 differentiated angular remainder.
Integrate the actual separated radial row and its derivative with
the same R66 density tail, not an assumed differentiated potential. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item50
open HBL.V7.TwoRadius HBL.V7.Spherical

def r68Angular (t r : ℝ) : ℝ :=
  (2*Real.pi/t)*((Real.log (t+r)-Real.log (t-r))/r)-4*Real.pi/t^2

def r68AngularD (t r : ℝ) : ℝ :=
  (2*Real.pi/t)*((( (t+r)⁻¹+(t-r)⁻¹)*r-
    (Real.log (t+r)-Real.log (t-r)))/r^2)

theorem r68_angular_eq (t r : ℝ) (hr : 0 < r) (hrt : r < t) :
    r68Angular t r = angularRemainder 0 t r := by
  have ht : 0 < t := hr.trans hrt
  unfold r68Angular angularRemainder
  rw [explicit_angular_kernel t r ht hr hrt.ne',
    abs_of_pos (sub_pos.mpr hrt),
    Real.log_div (by positivity : t+r ≠ 0) (sub_ne_zero.mpr hrt.ne'),
    show HBL.V7.Multipole.partialSum 0 (r/t)=1 by
      simp [HBL.V7.Multipole.partialSum,HBL.V7.Multipole.coeff]]
  field_simp [ht.ne',hr.ne']

theorem r68_angular_hasDerivAt (t r : ℝ) (hr : 0 < r) (hrt : r < t) :
    HasDerivAt (r68Angular t) (r68AngularD t r) r := by
  have ht : 0 < t := hr.trans hrt
  have hp : HasDerivAt (fun s : ℝ => t+s) 1 r := by
    simpa using (hasDerivAt_id r).const_add t
  have hm : HasDerivAt (fun s : ℝ => t-s) (-1) r := by
    have hh := (hasDerivAt_const r t).sub (hasDerivAt_id r)
    change HasDerivAt (fun s : ℝ => t-s) (0-1) r at hh
    simpa only [zero_sub] using hh
  have hpl := (Real.hasDerivAt_log (by positivity : t+r ≠ 0)).comp r hp
  have hml := (Real.hasDerivAt_log (sub_ne_zero.mpr hrt.ne')).comp r hm
  have hd := ((hpl.sub hml).div (hasDerivAt_id r) hr.ne').const_mul (2*Real.pi/t)
  have h := hd.sub_const (4*Real.pi/t^2)
  change HasDerivAt (r68Angular t)
    ((2*Real.pi/t)*((((t+r)⁻¹*1-(t-r)⁻¹*(-1))*r-
      (Real.log (t+r)-Real.log (t-r))*1)/r^2)) r at h
  simpa only [r68AngularD,mul_one,mul_neg,sub_neg_eq_add] using h

theorem r68_angular_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ t r : ℝ, 0 < r → 2*r ≤ t →
      |r68Angular t r| ≤ C*r^2/t^4 ∧
      |r68AngularD t r| ≤ C*r/t^4 := by
  obtain ⟨C₀,hC₀,h₀⟩ := angular_Euler_remainder_bound 0 0 0 (1/2)
    (by norm_num) (by norm_num)
  obtain ⟨C₁,hC₁,h₁⟩ := angular_Euler_remainder_bound 0 0 1 (1/2)
    (by norm_num) (by norm_num)
  refine ⟨max C₀ C₁,hC₀.trans_le (le_max_left _ _),?_⟩
  intro t r hr htr
  have hrt : r < t := by linarith
  have ht : 0 < t := hr.trans hrt
  have hratio : r/t ≤ 1/2 := (div_le_iff₀ ht).2 (by linarith)
  have hval := h₀ t r hr hrt hratio
  change |angularRemainder 0 t r| ≤ C₀*(t⁻¹)^2*(r/t)^2 at hval
  have he : (fun s => r68Angular t s) =ᶠ[𝓝 r] (fun s => angularRemainder 0 t s) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show r ∈ Ioo 0 t from ⟨hr,hrt⟩)] with s hs
    exact r68_angular_eq t s hs.1 hs.2
  have hder := h₁ t r hr hrt hratio
  change |r*deriv (fun s => angularRemainder 0 t s) r| ≤ C₁*(t⁻¹)^2*(r/t)^2 at hder
  rw [← he.deriv_eq,(r68_angular_hasDerivAt t r hr hrt).deriv,abs_mul,abs_of_pos hr] at hder
  constructor
  · rw [r68_angular_eq t r hr hrt]
    calc
      _ ≤ C₀*(t⁻¹)^2*(r/t)^2 := hval
      _ = C₀*r^2/t^4 := by field_simp [ht.ne']
      _ ≤ max C₀ C₁*r^2/t^4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (by positivity)
  · have heq : C₁*(t⁻¹)^2*(r/t)^2 = r*(C₁*r/t^4) := by field_simp [ht.ne']
    rw [heq] at hder
    calc
      _ ≤ C₁*r/t^4 := (le_of_mul_le_mul_left hder hr)
      _ ≤ max C₀ C₁*r/t^4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
          (by positivity)

def r68FarRadial (A : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in Ici A, t^2*f t*r68Angular t r

set_option maxHeartbeats 1000000 in
theorem r68_far_radial_derivative :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ) (f : ℝ → ℝ), Measurable f →
      IntegrableOn (fun t => |f t| / t^2) (Ici A) →
      ∀ r : ℝ, 0 < r → 2*r < A →
      ∃ d : ℝ, HasDerivAt (r68FarRadial A f) d r ∧
        |d| ≤ C*r*(∫ t in Ici A, |f t| / t^2) := by
  obtain ⟨C,hC,hrow⟩ := r68_angular_bounds
  refine ⟨C,hC,?_⟩
  intro A f hf hi r hr hrA
  let μ := volume.restrict (Ici A)
  let S := Ioo (0:ℝ) (A/2)
  let F (s t : ℝ) := t^2*f t*r68Angular t s
  let F' (s t : ℝ) := t^2*f t*r68AngularD t s
  let G (t : ℝ) := |f t| / t^2
  have hA : 0 < A := by linarith
  have hrS : r ∈ S := ⟨hr,by linarith⟩
  have hS : S ∈ 𝓝 r := isOpen_Ioo.mem_nhds hrS
  have hFm (s : ℝ) : Measurable (F s) := by
    unfold F r68Angular
    fun_prop
  have hF'm (s : ℝ) : Measurable (F' s) := by
    unfold F' r68AngularD
    fun_prop
  have hG : Integrable G μ := hi
  have hpoint (s t : ℝ) (hs : s ∈ S) (ht : t ∈ Ici A) :
      ‖F s t‖ ≤ (C*s^2)*G t ∧ ‖F' s t‖ ≤ (C*s)*G t := by
    have ht0 : 0 < t := hA.trans_le ht
    have hst : 2*s ≤ t := by
      have hs' : s < A/2 := hs.2
      have ht' : A ≤ t := ht
      linarith
    obtain ⟨h₀,h₁⟩ := hrow t s hs.1 hst
    constructor
    · unfold F
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
      calc
        _ ≤ t^2*|f t| *(C*s^2/t^4) := mul_le_mul_of_nonneg_left h₀ (by positivity)
        _ = _ := by unfold G; field_simp [ht0.ne']
    · unfold F'
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
      calc
        _ ≤ t^2*|f t| *(C*s/t^4) := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = _ := by unfold G; field_simp [ht0.ne']
  have hFi : Integrable (F r) μ :=
    (hG.const_mul (C*r^2)).mono' (hFm r).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
      exact (hpoint r t hrS ht).1)
  have hbd : ∀ᵐ t ∂μ, ∀ s ∈ S, ‖F' s t‖ ≤ (C*(A/2))*G t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    intro s hs
    exact (hpoint s t hs ht).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs.2.le hC.le) (by unfold G; positivity))
  have hdiff : ∀ᵐ t ∂μ, ∀ s ∈ S, HasDerivAt (fun v => F v t) (F' s t) s := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    intro s hs
    have hst : s < t := by
      have h1 : s < A/2 := hs.2
      have h2 : A ≤ t := ht
      linarith
    exact (r68_angular_hasDerivAt t s hs.1 hst).const_mul (t^2*f t)
  obtain ⟨hdi,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) hS
    (Eventually.of_forall (fun s => (hFm s).aestronglyMeasurable)) hFi
    (hF'm r).aestronglyMeasurable hbd (hG.const_mul (C*(A/2))) hdiff
  refine ⟨∫ t, F' r t ∂μ,hd,?_⟩
  calc
    _ ≤ ∫ t, ‖F' r t‖ ∂μ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ t, (C*r)*G t ∂μ := integral_mono_ae hdi.norm (hG.const_mul _)
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
        exact (hpoint r t hrS ht).2)
    _ = _ := integral_const_mul _ _

#print axioms r68_angular_eq
#print axioms r68_angular_hasDerivAt
#print axioms r68_angular_bounds
#print axioms r68_far_radial_derivative
end HBL.V7.Item50
end


/-! R69: identify the actual Cartesian centered integral with the
differentiated radial integral. The common even kernel is integrated
before any subtraction of potentially infinite integrals. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace HBL.V7.Item50
open HBL.V7.Spherical HBL.V7.TwoRadius HBL.V7.Angular

private theorem r69_angle_reflect (r t : ℝ) :
    angularIntegral axis r (-t) = angularIntegral axis r t := by
  let F : ℝ → ℝ := fun u => (denominator r t u)⁻¹
  have hm : Measurable F := by unfold F denominator; fun_prop
  have hn : Measurable (fun u : ℝ => -u) := measurable_id.neg
  have he (ω : S2) : pointKernel axis r (-t) ω = F (-coord ω) := by
    rw [pointKernel_axis]
    unfold F denominator
    congr 1
    ring
  have hmap : coordMeasure.map (fun u : ℝ => -u) = coordMeasure := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hn hs,coordMeasure_reflection s hs]
  unfold angularIntegral
  simp_rw [he,show ∀ ω : S2, pointKernel axis r t ω=F (coord ω) from pointKernel_axis r t]
  have h1 := integral_map_of_stronglyMeasurable (μ := surface)
    coord_measurable (hm.comp hn).stronglyMeasurable
  have h2 := integral_map_of_stronglyMeasurable (μ := surface)
    coord_measurable hm.stronglyMeasurable
  have h3 := integral_map_of_stronglyMeasurable (μ := coordMeasure)
    hn hm.stronglyMeasurable
  change (∫ u, F (-u) ∂coordMeasure) = _ at h1
  change (∫ u, F u ∂coordMeasure) = _ at h2
  rw [hmap] at h3
  exact h1.symm.trans (h3.symm.trans h2)

private theorem r69_angle_comm (r t : ℝ) :
    angularIntegral axis r t = angularIntegral axis t r := by
  unfold angularIntegral
  apply integral_congr_ae
  filter_upwards with ω
  rw [pointKernel_axis,pointKernel_axis]
  unfold denominator
  congr 1
  ring

private theorem r69_angle_integrable (r t u : ℝ) (hr : 0 < r) (hrt : r < t)
    (hu : |u|=t) : Integrable (pointKernel axis r u) surface := by
  have hn (ω : S2) : ‖r • axis-u • (ω : E3)‖ ≠ 0 := by
    intro hz
    have he := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp hz))
    simp only [norm_smul,axis_norm,norm_sphere_point,Real.norm_eq_abs,
      abs_of_pos hr,hu,mul_one] at he
    exact hrt.ne he
  have hc : Continuous (fun ω : S2 => ‖r • axis-u • (ω : E3)‖) := by fun_prop
  have hk : Continuous (pointKernel axis r u) := (hc.inv₀ hn).pow 2
  exact integrableOn_univ.mp (hk.continuousOn.integrableOn_compact isCompact_univ)

set_option maxHeartbeats 1000000 in
theorem r69_cartesian_radial (A : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hi : IntegrableOn (fun t => |f t| / t^2) (Ici A))
    (x : Item14.X) (hx : x ≠ 0) (hsep : 2*‖x‖ < A) :
    (∫ y, r65CenteredFarRow A f x y) = r68FarRadial A f ‖x‖ := by
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hA : 0 < A := by linarith
  let z : Item14.X := r • axis
  have hz : ‖z‖=r := by simp [z,norm_smul,axis_norm,abs_of_pos hr]
  let F := r65CenteredFarRow A f z
  have hFi : Integrable F := (r65_centered_far_integral A hA f hf z
    (by rw [hz]; exact hsep.le) hi).1
  let R : Item14.X ≃ₗᵢ[ℝ] Item14.X := (Submodule.span ℝ {x-z})ᗮ.reflection
  have hRx : R x=z := Submodule.reflection_sub (by rw [hz])
  have hRrow : (fun y : Item14.X => F (R y))=r65CenteredFarRow A f x := by
    funext y
    unfold F r65CenteredFarRow
    rw [R.norm_map,← hRx,← map_sub,← map_add,R.norm_map,R.norm_map]
  have hRint : (∫ y, r65CenteredFarRow A f x y) = ∫ y, F y := by
    rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding F,hRrow]
  let Ray := Ioi (0:ℝ)
  let G : S2 × Ray → ℝ := fun p => F ((p.2:ℝ) • (p.1:E3))
  let H := homeomorphUnitSphereProd Item14.X
  have hdim : Module.finrank ℝ Item14.X-1=2 := by simp [Item14.X]
  have hH : MeasurePreserving H ((volume : Measure Item14.X).comap Subtype.val)
      (surface.prod (Measure.volumeIoiPow 2)) := by
    simpa only [H,surface,hdim] using
      (volume : Measure Item14.X).measurePreserving_homeomorphUnitSphereProd
  have hcomp : (fun u : ({0}ᶜ : Set Item14.X) => G (H u)) =
      (fun u : ({0}ᶜ : Set Item14.X) => F (u:Item14.X)) := by
    funext u
    change F ((H.symm (H u) : ({0}ᶜ : Set Item14.X)):Item14.X)=F (u:Item14.X)
    rw [H.symm_apply_apply]
  have hFsub : Integrable (fun u : ({0}ᶜ : Set Item14.X) => F (u:Item14.X))
      ((volume : Measure Item14.X).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:Item14.X)).compl).mp hFi.integrableOn
  have hGi : Integrable G (surface.prod (Measure.volumeIoiPow 2)) :=
    (hH.integrable_comp_emb H.measurableEmbedding).mp (by
      change Integrable (fun u => G (H u)) _
      rw [hcomp]
      exact hFsub)
  have hpolar : (∫ y, F y)=∫ p, G p ∂surface.prod (Measure.volumeIoiPow 2) := by
    calc
      _ = ∫ u : ({0}ᶜ : Set Item14.X), F (u:Item14.X) ∂(volume : Measure Item14.X).comap Subtype.val := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl F,restrict_compl_singleton]
      _ = _ := by rw [← hH.integral_comp H.measurableEmbedding G,hcomp]
  let L : ℝ → ℝ := (Ici A).indicator (fun t => f t*r68Angular t r)
  have hav (t : Ray) : (∫ ω : S2, G (ω,t) ∂surface) = L t := by
    have ht : 0 < (t:ℝ) := t.property
    by_cases htA : A ≤ (t:ℝ)
    · have hrt : r < (t:ℝ) := by linarith
      have hp := r69_angle_integrable r (t:ℝ) (t:ℝ) hr hrt (abs_of_pos ht)
      have hm := r69_angle_integrable r (t:ℝ) (-(t:ℝ)) hr hrt (by rw [abs_neg,abs_of_pos ht])
      have hrow (ω : S2) : G (ω,t)=
          ((pointKernel axis r t ω+pointKernel axis r (-t) ω)/2-((t:ℝ)^2)⁻¹)*f t := by
        unfold G F r65CenteredFarRow z pointKernel
        rw [norm_smul,norm_sphere_point,Real.norm_eq_abs,abs_of_pos ht,mul_one,
          ite_eq_left htA,neg_smul,sub_neg_eq_add,inv_pow,inv_pow]
      simp_rw [hrow]
      rw [integral_mul_const]
      have hs : Integrable (fun ω : S2 => (pointKernel axis r t ω+pointKernel axis r (-t) ω)/2) surface :=
        (hp.add hm).div_const 2
      rw [integral_sub hs (integrable_const _),integral_div,integral_add hp hm,
        integral_const,surface_mass,smul_eq_mul]
      change ((angularIntegral axis r t+angularIntegral axis r (-t))/2-
        4*Real.pi*((t:ℝ)^2)⁻¹)*f t=L t
      rw [r69_angle_reflect,r69_angle_comm r t]
      unfold L
      rw [indicator_of_mem (show (t:ℝ) ∈ Ici A from htA)]
      rw [r68_angular_eq (t:ℝ) r hr hrt]
      unfold angularRemainder
      rw [show HBL.V7.Multipole.partialSum 0 (r/(t:ℝ))=1 by
        simp [HBL.V7.Multipole.partialSum,HBL.V7.Multipole.coeff],
        mul_one,inv_pow]
      ring
    · have hrow (ω : S2) : G (ω,t)=0 := by
        unfold G F r65CenteredFarRow
        rw [norm_smul,norm_sphere_point,Real.norm_eq_abs,abs_of_pos ht,mul_one,ite_eq_right htA]
      simp_rw [hrow]
      unfold L
      rw [indicator_of_notMem (show (t:ℝ) ∉ Ici A from htA)]
      simp
  rw [hRint,hpolar,integral_prod_symm G hGi]
  simp_rw [hav]
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun t => Real.toNNReal (t^2) • L t)]
  · have hrow : (fun t : ℝ => Real.toNNReal (t^2) • L t) =
        (Ici A).indicator (fun t => t^2*f t*r68Angular t r) := by
      funext t
      unfold L
      rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg t),smul_eq_mul]
      by_cases ht : t ∈ Ici A
      · rw [indicator_of_mem ht,indicator_of_mem ht]
        ring
      · rw [indicator_of_notMem ht,indicator_of_notMem ht,mul_zero]
    rw [hrow,setIntegral_indicator measurableSet_Ici,
      show Ioi (0:ℝ) ∩ Ici A=Ici A by
        ext t; exact ⟨fun h => h.2,fun h => ⟨hA.trans_le h,h⟩⟩]
    rfl
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

#print axioms r69_cartesian_radial
end HBL.V7.Item50
end


/-! R70: use the actual three-dimensional centered potential in the
residual derivative. The radial reduction is a proved identity; no
bound on the differentiated Cartesian potential is an input. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item50

def r70FarPotential (A : ℝ) (f : ℝ → ℝ) (x : Item14.X) : ℝ :=
  ∫ y, r65CenteredFarRow A f x y

theorem r70_cartesian_far_derivative :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ) (f : ℝ → ℝ), Measurable f →
      IntegrableOn (fun t => |f t| / t^2) (Ici A) →
      ∀ x : Item14.X, x ≠ 0 → 2*‖x‖ < A →
      DifferentiableAt ℝ (r70FarPotential A f) x ∧
      ‖fderiv ℝ (r70FarPotential A f) x‖ ≤
        C*‖x‖*(∫ t in Ici A, |f t| / t^2) := by
  obtain ⟨C,hC,h⟩ := r68_far_radial_derivative
  refine ⟨C,hC,?_⟩
  intro A f hf hi x hx hsep
  obtain ⟨d,hd,hb⟩ := h A f hf hi ‖x‖ (norm_pos_iff.mpr hx) hsep
  have hn : DifferentiableAt ℝ (fun y : Item14.X => ‖y‖) x :=
    (differentiableAt_id : DifferentiableAt ℝ (fun y : Item14.X => y) x).norm ℝ hx
  have hcomp := hd.hasFDerivAt.comp x hn.hasFDerivAt
  have hopen : IsOpen {y : Item14.X | y ≠ 0 ∧ 2*‖y‖ < A} := by
    have h1 : IsOpen {y : Item14.X | y ≠ 0} := isOpen_ne
    have h2 : IsOpen {y : Item14.X | 2*‖y‖ < A} :=
      isOpen_lt (continuous_const.mul continuous_norm) continuous_const
    exact h1.inter h2
  have he : (fun y : Item14.X => r68FarRadial A f ‖y‖) =ᶠ[𝓝 x] r70FarPotential A f := by
    filter_upwards [hopen.mem_nhds (show x ≠ 0 ∧ 2*‖x‖ < A from ⟨hx,hsep⟩)] with y hy
    exact (r69_cartesian_radial A f hf hi y hy.1 hy.2).symm
  have hder := hcomp.congr_of_eventuallyEq he.symm
  refine ⟨hder.differentiableAt,?_⟩
  rw [hder.fderiv]
  calc
    _ ≤ ‖ContinuousLinearMap.toSpanSingleton ℝ d‖ *
        ‖fderiv ℝ (fun y : Item14.X => ‖y‖) x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = |d| := by rw [ContinuousLinearMap.norm_toSpanSingleton,
        norm_fderiv_norm hn,Real.norm_eq_abs,mul_one]
    _ ≤ _ := hb

theorem r70_far_derivative_from_density :
    ∃ C : ℝ, 0 < C ∧ ∀ (tau K D U B A : ℝ)
      (_ht : 0 < tau) (_hK : 0 ≤ K) (_hD : 1 ≤ D) (_hDU : D ≤ U),
      D⁻¹ ≤ 2*tau → tau^2*U ≤ B → 0 ≤ B → 1 < A →
      ∀ (f : ℝ → ℝ), Measurable f →
      (∀ r > 1, r ≤ D → |f r| ≤ K*tau^2*(1+r)) →
      (∀ r > D, r ≤ U → |f r| ≤ K*(1+tau^3*r^2+tau^5*r^3)) →
      (∀ r > U, |f r| ≤ K) →
      ∀ x : Item14.X, x ≠ 0 → 2*‖x‖ < A →
      DifferentiableAt ℝ (r70FarPotential A f) x ∧
      ‖fderiv ℝ (r70FarPotential A f) x‖ ≤
        C*‖x‖*(K*(4+B*(3+B))*tau) := by
  obtain ⟨C,hC,h⟩ := r70_cartesian_far_derivative
  refine ⟨C,hC,?_⟩
  intro tau K D U B A ht hK hD hDU hDinv hU hB hA f hf hinner hmiddle htail x hx hsep
  obtain ⟨hi,hb⟩ := r66_density_weighted_tail tau K D U B ht hK hD hDU
    hDinv hU hB f hf hinner hmiddle htail
  have hsub : Ici A ⊆ Ioi (1:ℝ) := fun _ hr => hA.trans_le hr
  have hia := hi.mono_set hsub
  have hba : (∫ t in Ici A, |f t| / t^2) ≤ ∫ t in Ioi (1:ℝ), |f t| / t^2 :=
    setIntegral_mono_set hi (Eventually.of_forall (fun t => div_nonneg (abs_nonneg _) (sq_nonneg t)))
      (Eventually.of_forall hsub)
  obtain ⟨hd,hdB⟩ := h A f hf hia x hx hsep
  exact ⟨hd,hdB.trans (mul_le_mul_of_nonneg_left (hba.trans hb) (by positivity))⟩

#print axioms r70_cartesian_far_derivative
#print axioms r70_far_derivative_from_density
end HBL.V7.Item50
end


/-! R71: consume the actual far-potential derivative in the bubble
weighted nonlinear residual, not another independent kernel bound. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50

def r71BubbleCube (x : Item14.X) : ℝ :=
  (1+‖x‖^2)^(-(3/2):ℝ)

def r71WeightedFar (A : ℝ) (f : ℝ → ℝ) (x : Item14.X) : ℝ :=
  r71BubbleCube x*r70FarPotential A f x

theorem r71_weighted_far_gradient :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ) (f : ℝ → ℝ), Measurable f →
      IntegrableOn (fun t => |f t| / t^2) (Ici A) →
      ∀ x : Item14.X, x ≠ 0 → 2*‖x‖ < A →
      DifferentiableAt ℝ (r71WeightedFar A f) x ∧
      ‖fderiv ℝ (r71WeightedFar A f) x‖ ≤
        C*‖x‖*r71BubbleCube x*(∫ t in Ici A, |f t| / t^2) := by
  obtain ⟨C,hC,h⟩ := r70_cartesian_far_derivative
  refine ⟨C+72*Real.pi,by positivity,?_⟩
  intro A f hf hi x hx hsep
  obtain ⟨hJ,hJd⟩ := h A f hf hi x hx hsep
  let r := ‖x‖
  let b := 1+r^2
  let w := b^(-(3/2):ℝ)
  let q := b^(-(5/2):ℝ)
  let M := ∫ t in Ici A, |f t| / t^2
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hb : 0 < b := by unfold b; positivity
  have hw : 0 ≤ w := Real.rpow_nonneg hb.le _
  have hq : 0 ≤ q := Real.rpow_nonneg hb.le _
  have hM : 0 ≤ M := integral_nonneg fun t => div_nonneg (abs_nonneg _) (sq_nonneg t)
  have hA : 0 < A := by linarith
  have hJb : |r70FarPotential A f x| ≤ 24*Real.pi*r^2*M :=
    (r65_centered_far_integral A hA f hf x hsep.le hi).2
  have hbq : b*q=w := by
    unfold q w
    calc
      _ = b^(1:ℝ)*b^(-(5/2):ℝ) := by rw [Real.rpow_one]
      _ = b^((1:ℝ)+ -(5/2)) := (Real.rpow_add hb _ _).symm
      _ = _ := by norm_num
  have hrq : r^2*q ≤ w := by
    rw [← hbq]
    exact mul_le_mul_of_nonneg_right (by unfold b; linarith) hq
  have hbase : HasFDerivAt (fun y : Item14.X => 1+‖y‖^2)
      ((2:ℝ) • innerSL ℝ x) x :=
    by
      simpa only [two_nsmul,two_smul] using
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1:ℝ)
  have hW0 := hbase.rpow_const (p := -(3/2:ℝ)) (Or.inl hb.ne')
  have hW : HasFDerivAt r71BubbleCube ((-(3/2:ℝ)*q) • ((2:ℝ) • innerSL ℝ x)) x := by
    change HasFDerivAt r71BubbleCube
      ((-(3/2:ℝ)*b^(-(3/2:ℝ)-1)) • ((2:ℝ) • innerSL ℝ x)) x at hW0
    rw [show -(3/2:ℝ)-1= -(5/2:ℝ) by norm_num] at hW0
    exact hW0
  have hWd : ‖fderiv ℝ r71BubbleCube x‖ = 3*r*q := by
    rw [hW.fderiv,norm_smul,norm_smul,innerSL_apply_norm,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg hq,abs_of_neg (by norm_num : -(3/2:ℝ)<0),
      abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    ring
  have hP : DifferentiableAt ℝ (r71WeightedFar A f) x :=
    hW.differentiableAt.mul hJ
  refine ⟨hP,?_⟩
  unfold r71WeightedFar
  rw [fderiv_fun_mul hW.differentiableAt hJ]
  calc
    _ ≤ ‖r71BubbleCube x • fderiv ℝ (r70FarPotential A f) x‖+
        ‖r70FarPotential A f x • fderiv ℝ r71BubbleCube x‖ := norm_add_le _ _
    _ = w*‖fderiv ℝ (r70FarPotential A f) x‖+
        |r70FarPotential A f x| *(3*r*q) := by
      rw [norm_smul,norm_smul,hWd,Real.norm_eq_abs,Real.norm_eq_abs]
      change |w| * _ + _ = _
      rw [abs_of_nonneg hw]
    _ ≤ w*(C*r*M)+(24*Real.pi*r^2*M)*(3*r*q) :=
      add_le_add (mul_le_mul_of_nonneg_left hJd hw)
        (mul_le_mul_of_nonneg_right hJb (by positivity))
    _ = (C*r*M)*w+(72*Real.pi*r*M)*(r^2*q) := by ring
    _ ≤ (C*r*M)*w+(72*Real.pi*r*M)*w :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hrq (by positivity))
    _ = _ := by change _ = (C+72*Real.pi)*r*w*M; ring

#print axioms r71_weighted_far_gradient
end HBL.V7.Item50
end


/-! R72: consume the weighted gradient in the actual Cartesian L²
residual norm, uniformly in the separation radius. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

theorem r72_bubble_cube_moment (x : Item14.X) :
    ‖x‖^2*(r71BubbleCube x)^2=virialMoment x := by
  let b : ℝ := 1+‖x‖^2
  have hb : 0 < b := by unfold b; positivity
  unfold virialMoment virialGround
  have he : (r71BubbleCube x)^2=b^(-3:ℝ) := by
    change (b^(-(3/2):ℝ))^2=_
    rw [← Real.rpow_mul_natCast hb.le (-(3/2):ℝ) 2]
    norm_num
  rw [he,show bubble ‖x‖^6=(bubble ‖x‖^2)^3 by ring,bubble_sq]
  change ‖x‖^2*b^(-3:ℝ)=‖x‖^2*(b⁻¹)^3
  rw [Real.rpow_neg hb.le,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,inv_pow]

def r72FarDomain (A : ℝ) : Set Item14.X :=
  {x | x ≠ 0 ∧ 2*‖x‖ < A}

theorem r72_far_residual_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ) (f : ℝ → ℝ), Measurable f →
      IntegrableOn (fun t => |f t| / t^2) (Ici A) →
      IntegrableOn (fun x => ‖fderiv ℝ (r71WeightedFar A f) x‖^2) (r72FarDomain A) ∧
      (∫ x in r72FarDomain A, ‖fderiv ℝ (r71WeightedFar A f) x‖^2) ≤
        (C*(∫ t in Ici A, |f t| / t^2))^2*(∫ x, virialMoment x) := by
  obtain ⟨C,hC,h⟩ := r71_weighted_far_gradient
  refine ⟨C,hC,?_⟩
  intro A f hf hi
  let M := ∫ t in Ici A, |f t| / t^2
  let S := r72FarDomain A
  let F : Item14.X → ℝ := fun x => ‖fderiv ℝ (r71WeightedFar A f) x‖^2
  let G : Item14.X → ℝ := fun x => (C*M)^2*virialMoment x
  have hS : MeasurableSet S := by
    apply IsOpen.measurableSet
    exact (isOpen_ne : IsOpen {x : Item14.X | x ≠ 0}).inter
      (isOpen_lt (continuous_const.mul continuous_norm) continuous_const)
  have hGi : Integrable G := virialMoment_integrable.const_mul _
  have hFm : Measurable F :=
    (measurable_fderiv ℝ (r71WeightedFar A f)).norm.pow_const 2
  have hmajor : ∀ᵐ x ∂volume.restrict S, F x ≤ G x := by
    filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
    have hpt := (h A f hf hi x hx.1 hx.2).2
    calc
      F x ≤ (C*‖x‖*r71BubbleCube x*M)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hpt 2
      _ = (C*M)^2*(‖x‖^2*(r71BubbleCube x)^2) := by ring
      _ = G x := by rw [r72_bubble_cube_moment]
  have hFi : IntegrableOn F S :=
    hGi.integrableOn.mono' hFm.aestronglyMeasurable.restrict (by
      filter_upwards [hmajor] with x hx
      rw [Real.norm_of_nonneg (show 0 ≤ F x by unfold F; positivity)]
      exact hx)
  refine ⟨hFi,?_⟩
  calc
    _ ≤ ∫ x in S, G x := integral_mono_ae hFi hGi.integrableOn hmajor
    _ ≤ ∫ x, G x := setIntegral_le_integral hGi
      (Eventually.of_forall fun x => by unfold G virialMoment; positivity)
    _ = _ := integral_const_mul _ _

#print axioms r72_far_residual_L2
end HBL.V7.Item50
end


/-! R73: the other half of the R37 potential derivative.
Transfer the spatial derivative to the actual compact density after
translation. Together with R70 and R72 this removes the singular
kernel from the differentiation of adjacent source shells. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation.Monopole

def r73NearPotential (R : ℝ) (g : Item14.X → ℝ) (x : Item14.X) : ℝ :=
  ∫ y : Item14.X, nearKernelRadial R ‖y‖*g (y+x)

/-- The translated, integrable near kernel is held fixed. Both
derivative existence and its operator norm follow from the actual
kernel mass, without any derivative bound on the potential. -/
theorem r73_near_potential_derivative (R M B : ℝ) (hR : 0 < R)
    (_hM : 0 ≤ M) (_hB : 0 ≤ B)
    (g : Item14.X → ℝ) (hg : ContDiff ℝ 1 g)
    (hv : ∀ y, |g y| ≤ B)
    (hd : ∀ y, ‖fderiv ℝ g y‖ ≤ M) (x : Item14.X) :
    DifferentiableAt ℝ (r73NearPotential R g) x ∧
      ‖fderiv ℝ (r73NearPotential R g) x‖ ≤ 4*Real.pi*R*M := by
  let k : Item14.X → ℝ := fun y => nearKernelRadial R ‖y‖
  let F (v y : Item14.X) := k y*g (y+v)
  let F' (v y : Item14.X) : Item14.X →L[ℝ] ℝ := k y • fderiv ℝ g (y+v)
  have hk : Integrable k := near_kernel_integrable R hR
  have hkn (y : Item14.X) : 0 ≤ k y := by
    unfold k nearKernelRadial
    split_ifs <;> positivity
  have hkm : Measurable k := by
    unfold k nearKernelRadial
    exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      (by fun_prop) measurable_const
  have hFm (v : Item14.X) : AEStronglyMeasurable (F v) volume := by
    unfold F
    exact (hkm.mul (hg.continuous.measurable.comp (measurable_id.add measurable_const))).aestronglyMeasurable
  have hF'm (v : Item14.X) : AEStronglyMeasurable (F' v) volume := by
    unfold F'
    exact (hkm.smul ((measurable_fderiv ℝ g).comp
      (measurable_id.add measurable_const))).aestronglyMeasurable
  have hFi : Integrable (F x) := by
    apply (hk.mul_const B).mono' (hFm x)
    filter_upwards with y
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hkn y)]
    exact mul_le_mul_of_nonneg_left (hv (y+x)) (hkn y)
  have hder (v y : Item14.X) : HasFDerivAt (fun z => F z y) (F' v y) v := by
    have hdiff := (hg.differentiable (by norm_num) (y+v)).hasFDerivAt
    have hadd : HasFDerivAt (fun z : Item14.X => y+z)
        (ContinuousLinearMap.id ℝ Item14.X) v :=
      (hasFDerivAt_id v).const_add y
    have hc := (hdiff.comp v hadd).const_mul (k y)
    rw [ContinuousLinearMap.comp_id] at hc
    change HasFDerivAt (fun z => F z y) (F' v y) v at hc
    exact hc
  have hbound (v y : Item14.X) : ‖F' v y‖ ≤ M*k y := by
    unfold F'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hkn y),mul_comm M]
    exact mul_le_mul_of_nonneg_left (hd (y+v)) (hkn y)
  have hMi : Integrable (fun y => M*k y) := hk.const_mul _
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := F') (s := (univ : Set Item14.X)) univ_mem
    (Eventually.of_forall hFm) hFi (hF'm x)
    (Eventually.of_forall fun y v _ => hbound v y) hMi
    (Eventually.of_forall fun y v _ => hder v y)
  have he : HasFDerivAt (r73NearPotential R g) (∫ y, F' x y) x := hD
  refine ⟨he.differentiableAt,?_⟩
  rw [he.fderiv]
  calc
    _ ≤ ∫ y, M*k y := norm_integral_le_of_norm_le hMi (Eventually.of_forall (hbound x))
    _ = M*(4*Real.pi*R) := by
      rw [integral_const_mul]
      exact congrArg (M*·) (near_kernel_mass R hR)
    _ = _ := by ring

/-- The fixed translated cutoff is the actual Cartesian potential
where the source and observation balls fit inside its radius. -/
theorem r73_near_actual (R U : ℝ) (g : Item14.X → ℝ) (x : Item14.X)
    (hsupp : ∀ y, U < ‖y‖ → g y=0) (hR : ‖x‖+U ≤ R) :
    r73NearPotential R g x =
      ∫ y : Item14.X, physicalHartreeKernel (y-x)*g y := by
  let F : Item14.X → ℝ := fun y => physicalHartreeKernel (y-x)*g y
  have hrow (y : Item14.X) : nearKernelRadial R ‖y‖*g (y+x)=F (y+x) := by
    unfold F physicalHartreeKernel
    rw [add_sub_cancel_right]
    by_cases h : ‖y‖ ≤ R
    · rw [nearKernelRadial,ite_eq_left h]
    · have hy : U < ‖y+x‖ := by
        have ht := norm_sub_le (y+x) x
        rw [add_sub_cancel_right] at ht
        have hgt : R < ‖y‖ := lt_of_not_ge h
        linarith
      rw [hsupp _ hy,mul_zero,mul_zero]
  unfold r73NearPotential
  simp_rw [hrow]
  exact integral_add_right_eq_self F x

#print axioms r73_near_potential_derivative
#print axioms r73_near_actual
end HBL.V7.Item50
end


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation.Monopole

def r73CenteredPotential (A : ℝ) (g : Item14.X → ℝ) (f : ℝ → ℝ)
    (x : Item14.X) : ℝ :=
  (∫ y : Item14.X, physicalHartreeKernel (y-x)*g y)-
    (∫ y : Item14.X, physicalHartreeKernel y*g y)+r70FarPotential A f x

/-- The actual centered near and far contributions can now be
differentiated together, with a fixed source decomposition. The
remaining application is to instantiate the spatial cutoff densities
of the explicit approximate orbit. -/
theorem r73_near_far_gradient :
    ∃ C : ℝ, 0 < C ∧ ∀ (A R U M B : ℝ), 0 < R → 0 ≤ M → 0 ≤ B →
      ∀ (g : Item14.X → ℝ), ContDiff ℝ 1 g →
      (∀ y, |g y| ≤ B) → (∀ y, ‖fderiv ℝ g y‖ ≤ M) →
      (∀ y, U < ‖y‖ → g y=0) →
      ∀ (f : ℝ → ℝ), Measurable f →
      IntegrableOn (fun t => |f t| / t^2) (Ici A) →
      ∀ x : Item14.X, x ≠ 0 → 2*‖x‖ < A → ‖x‖+U < R →
      DifferentiableAt ℝ (r73CenteredPotential A g f) x ∧
      ‖fderiv ℝ (r73CenteredPotential A g f) x‖ ≤
        4*Real.pi*R*M+C*‖x‖*(∫ t in Ici A, |f t| / t^2) := by
  obtain ⟨C,hC,hfar⟩ := r70_cartesian_far_derivative
  refine ⟨C,hC,?_⟩
  intro A R U M B hR hM hB g hg hv hd hs f hf hi x hx hxA hxR
  let J : Item14.X → ℝ := fun v =>
    ∫ y : Item14.X, physicalHartreeKernel (y-v)*g y
  have hopen : IsOpen {v : Item14.X | ‖v‖+U < R} :=
    isOpen_lt (continuous_norm.add continuous_const) continuous_const
  have he : r73NearPotential R g =ᶠ[𝓝 x] J := by
    filter_upwards [hopen.mem_nhds (show ‖x‖+U < R from hxR)] with v hv'
    exact r73_near_actual R U g v hs (show ‖v‖+U ≤ R from hv'.le)
  obtain ⟨hn,hnb⟩ := r73_near_potential_derivative R M B hR hM hB g hg hv hd x
  have hJn := hn.hasFDerivAt.congr_of_eventuallyEq he.symm
  have hJnb : ‖fderiv ℝ J x‖ ≤ 4*Real.pi*R*M := by
    rw [hJn.fderiv]
    exact hnb
  obtain ⟨hF,hFb⟩ := hfar A f hf hi x hx hxA
  have hJc := hJn.differentiableAt.hasFDerivAt.sub_const
    (∫ y : Item14.X, physicalHartreeKernel y*g y)
  have hE : HasFDerivAt (r73CenteredPotential A g f)
      (fderiv ℝ J x+fderiv ℝ (r70FarPotential A f) x) x :=
    hJc.fun_add hF.hasFDerivAt
  refine ⟨hE.differentiableAt,?_⟩
  rw [hE.fderiv]
  exact (norm_add_le _ _).trans (add_le_add hJnb hFb)

#print axioms r73_near_far_gradient
end HBL.V7.Item50
end


/-! R74: reverse the dependency from the actual existence theorem.
The concrete H² free flow is realized by Bessel-weighted Fourier L²
coordinates. Unlike LinearData this construction requires no given
propagator. Nonlinear local existence and the uniform terminal
energy argument are separate remaining steps. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
open FourierTransform
namespace HBL.V7.Item50

def r74Frequency (x : Item14.X) : ℝ :=
  4*Real.pi^2*‖x‖^2

def r74Phase (t : ℝ) (x : Item14.X) : ℂ :=
  Complex.exp (((-t*r74Frequency x:ℝ):ℂ)*Complex.I)

theorem r74_phase_norm (t : ℝ) (x : Item14.X) : ‖r74Phase t x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem r74_phase_add (s t : ℝ) (x : Item14.X) :
    r74Phase (s+t) x=r74Phase s x*r74Phase t x := by
  unfold r74Phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem r74_phase_zero (x : Item14.X) : r74Phase 0 x=1 := by
  simp [r74Phase]

theorem r74_phase_continuous (t : ℝ) : Continuous (r74Phase t) := by
  unfold r74Phase r74Frequency
  fun_prop

theorem r74_phase_time_continuous (x : Item14.X) :
    Continuous (fun t => r74Phase t x) := by
  unfold r74Phase
  fun_prop

theorem r74_phase_mem (t : ℝ) (v : H2) :
    MemLp (fun x => r74Phase t x*v x) 2 (volume : Measure Item14.X) := by
  apply (Lp.memLp v).of_le_mul (c := 1)
    ((r74_phase_continuous t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
  filter_upwards with x
  change ‖r74Phase t x*v x‖ ≤ 1*‖v x‖
  rw [norm_mul,r74_phase_norm]

/-- A free Schrödinger evolution in weighted Fourier L² coordinates.
The weight commutes with the phase, so the same group acts on both
unweighted L² and Bessel coordinates of H². -/
def r74Free (t : ℝ) (v : H2) : H2 :=
  (r74_phase_mem t v).toLp _

theorem r74_free_ae (t : ℝ) (v : H2) :
    ∀ᵐ x ∂(volume : Measure Item14.X), r74Free t v x=r74Phase t x*v x :=
  (r74_phase_mem t v).coeFn_toLp

theorem r74_free_zero (v : H2) : r74Free 0 v=v := by
  apply Lp.ext
  filter_upwards [r74_free_ae 0 v] with x hx
  rw [hx,r74_phase_zero,one_mul]

theorem r74_free_add_time (s t : ℝ) (v : H2) :
    r74Free (s+t) v=r74Free s (r74Free t v) := by
  apply Lp.ext
  filter_upwards [r74_free_ae (s+t) v,r74_free_ae s (r74Free t v),
    r74_free_ae t v] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,r74_phase_add,mul_assoc]

theorem r74_free_linear_add (t : ℝ) (v w : H2) :
    r74Free t (v+w)=r74Free t v+r74Free t w := by
  apply Lp.ext
  filter_upwards [r74_free_ae t (v+w),r74_free_ae t v,r74_free_ae t w,
    Lp.coeFn_add v w,Lp.coeFn_add (r74Free t v) (r74Free t w)]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₅,h₄,Pi.add_apply,Pi.add_apply,h₂,h₃,mul_add]

theorem r74_free_linear_smul (t : ℝ) (c : ℂ) (v : H2) :
    r74Free t (c • v)=c • r74Free t v := by
  apply Lp.ext
  filter_upwards [r74_free_ae t (c • v),r74_free_ae t v,
    Lp.coeFn_smul c v,Lp.coeFn_smul c (r74Free t v)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h₂]
  ring

theorem r74_free_norm (t : ℝ) (v : H2) : ‖r74Free t v‖=‖v‖ := by
  have he : (∫ x : Item14.X, ‖r74Free t v x‖^2)=∫ x : Item14.X, ‖v x‖^2 := by
    apply integral_congr_ae
    filter_upwards [r74_free_ae t v] with x hx
    rw [hx,norm_mul,r74_phase_norm,one_mul]
  rw [lap_square,lap_square] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def r74FreeLinear (t : ℝ) : H2 →L[ℂ] H2 :=
  LinearMap.mkContinuous
    { toFun := r74Free t
      map_add' := r74_free_linear_add t
      map_smul' := r74_free_linear_smul t }
    1 (fun v => by change ‖r74Free t v‖ ≤ 1*‖v‖; rw [r74_free_norm,one_mul])

theorem r74_free_isometry (t : ℝ) (v w : H2) :
    ‖r74Free t v-r74Free t w‖=‖v-w‖ := by
  have h : r74FreeLinear t (v-w)=r74FreeLinear t v-r74FreeLinear t w :=
    map_sub _ _ _
  change r74Free t (v-w)=r74Free t v-r74Free t w at h
  rw [← h,r74_free_norm]

theorem r74_free_continuous (v : H2) : Continuous (fun t => r74Free t v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let F (s : ℝ) (x : Item14.X) := ‖(r74Phase s x-r74Phase t x)*v x‖^2
  have hvi : Integrable (fun x : Item14.X => ‖v x‖^2) := by
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hb : Integrable (fun x : Item14.X => 4*‖v x‖^2) := hvi.const_mul _
  have hm (s : ℝ) : AEStronglyMeasurable (F s) volume := by
    unfold F
    exact ((((r74_phase_continuous s).sub (r74_phase_continuous t)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v)).norm.pow 2)
  have hbound (s : ℝ) (x : Item14.X) : ‖F s x‖ ≤ 4*‖v x‖^2 := by
    have he := norm_sub_le (r74Phase s x) (r74Phase t x)
    rw [r74_phase_norm,r74_phase_norm] at he
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul]
    calc
      _ ≤ ((1+1)*‖v x‖)^2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right he (norm_nonneg _)) 2
      _ = _ := by ring
  have hlim (x : Item14.X) : Tendsto (fun s => F s x) (𝓝 t) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => r74Phase s x) t :=
      (r74_phase_time_continuous x).continuousAt
    have h := (((hc.sub_const (r74Phase t x)).mul_const (v x)).norm).pow 2
    have hh : ContinuousAt (fun s => F s x) t := h
    have hz : F t x = 0 := by simp [F]
    simpa only [hz] using hh.tendsto
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure Item14.X)) (F := F) (f := fun _ => (0:ℝ))
    (fun x => 4*‖v x‖^2) (Eventually.of_forall hm)
    (Eventually.of_forall fun s => Eventually.of_forall (hbound s)) hb
    (Eventually.of_forall hlim)
  have hsq (s : ℝ) : ‖r74Free s v-r74Free t v‖^2=∫ x, F s x := by
    rw [← lap_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (r74Free s v) (r74Free t v),r74_free_ae s v,
      r74_free_ae t v] with x h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
    unfold F
    rw [sub_mul]
  have ht : Tendsto (fun s => ‖r74Free s v-r74Free t v‖^2) (𝓝 t) (𝓝 0) := by
    simp only [integral_zero] at hi
    simpa only [hsq] using hi
  have hroot : Tendsto (fun s => Real.sqrt (‖r74Free s v-r74Free t v‖^2))
      (𝓝 t) (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using hroot

/-- The physical state is defined by the actual inverse Fourier
isometry, followed by the Bessel inverse on tempered distributions. -/
def r74PhysicalH2 (t : ℝ) (v : H2) : 𝓢'(Item14.X, ℂ) :=
  TemperedDistribution.besselPotential Item14.X ℂ (-2)
    ((Lp.fourierTransformₗᵢ Item14.X ℂ).symm (r74Free t v) : H2)

theorem r74_physical_H2 (t : ℝ) (v : H2) :
    TemperedDistribution.MemSobolev 2 2 (r74PhysicalH2 t v) := by
  unfold r74PhysicalH2
  rw [TemperedDistribution.memSobolev_besselPotential_iff,
    show (-2:ℝ)+2=0 by norm_num,TemperedDistribution.memSobolev_zero_iff]
  exact ⟨(Lp.fourierTransformₗᵢ Item14.X ℂ).symm (r74Free t v),rfl⟩

#print axioms r74_free_add_time
#print axioms r74_free_isometry
#print axioms r74_free_continuous
#print axioms r74_physical_H2
end HBL.V7.Item50
end


noncomputable section
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace HBL.V7.Item50
open TemperedDistribution FourierTransform

/-- The coordinate realization is onto the full H² Sobolev space,
not merely a special class of smooth Fourier profiles. -/
theorem r74_physical_zero_surjective (u : 𝓢'(Item14.X, ℂ))
    (hu : MemSobolev 2 2 u) : ∃ v : H2, r74PhysicalH2 0 v=u := by
  obtain ⟨a,ha⟩ := hu
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  refine ⟨F a,?_⟩
  unfold r74PhysicalH2
  rw [r74_free_zero]
  change besselPotential Item14.X ℂ (-2) (F.symm (F a) : H2)=u
  rw [F.symm_apply_apply]
  rw [← ha,besselPotential_besselPotential_apply,
    show (2:ℝ)+(-2)=0 by norm_num,besselPotential_zero]
  rfl

theorem r74_bessel_coordinate (t : ℝ) (v : H2) :
    besselPotential Item14.X ℂ 2 (r74PhysicalH2 t v) =
      ((Lp.fourierTransformₗᵢ Item14.X ℂ).symm (r74Free t v) : H2) := by
  unfold r74PhysicalH2
  rw [besselPotential_besselPotential_apply,show (-2:ℝ)+2=0 by norm_num,
    besselPotential_zero]
  rfl

/-- Strong continuity and isometry for the actual H² norm coordinate.
This is the free flow needed for the local nonlinear Duhamel problem,
not a substitute for the unstable-mode terminal evolution. -/
theorem r74_bessel_path (v : H2) :
    ∃ a : ℝ → H2, Continuous a ∧
      (∀ t, besselPotential Item14.X ℂ 2 (r74PhysicalH2 t v)=a t) ∧
      ∀ t, ‖a t‖=‖v‖ := by
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  refine ⟨fun t => F.symm (r74Free t v),F.symm.continuous.comp (r74_free_continuous v),
    (fun t => r74_bessel_coordinate t v),?_⟩
  intro t
  rw [F.symm.norm_map,r74_free_norm]

#print axioms r74_physical_zero_surjective
#print axioms r74_bessel_coordinate
#print axioms r74_bessel_path
end HBL.V7.Item50
end


/-! R75: construct the local nonlinear evolution in the interaction
picture of the concrete R74 free group. Only the H² nonlinearity
realization and its bounded-ball estimates remain as local inputs;
no propagator, local flow or existence of a solution is assumed. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HBL.V7.Item50

theorem r75_free_joint : Continuous (fun p : ℝ × H2 => r74Free p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h1 : Tendsto (fun q : ℝ × H2 => ‖q.2-p.2‖) (𝓝 p) (𝓝 0) := by
    have h := (continuous_snd.continuousAt (x := p)).sub_const p.2
    simpa only [sub_self,norm_zero] using h.norm
  have h2 : Tendsto (fun q : ℝ × H2 => ‖r74Free q.1 p.2-r74Free p.1 p.2‖)
      (𝓝 p) (𝓝 0) := by
    have h := ((r74_free_continuous p.2).comp continuous_fst).continuousAt (x := p)
    simpa only [Function.comp_apply,sub_self,norm_zero] using
      (h.sub_const (r74Free p.1 p.2)).norm
  have hlim := h1.add h2
  rw [add_zero] at hlim
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro q
  calc
    _ ≤ ‖r74Free q.1 q.2-r74Free q.1 p.2‖+
        ‖r74Free q.1 p.2-r74Free p.1 p.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [r74_free_isometry]

def r75Interaction (N : H2 → H2) (t : ℝ) (v : H2) : H2 :=
  r74Free (-t) (N (r74Free t v))

theorem r75_interaction_continuous (N : H2 → H2) (hN : Continuous N) :
    Continuous (fun p : ℝ × H2 => r75Interaction N p.1 p.2) := by
  unfold r75Interaction
  exact r75_free_joint.comp
    (continuous_fst.neg.prodMk (hN.comp r75_free_joint))

theorem r75_interaction_lip (N : H2 → H2) (R K : ℝ≥0)
    (hN : LipschitzOnWith K N (closedBall (0:H2) R)) (t : ℝ) :
    LipschitzOnWith K (r75Interaction N t) (closedBall (0:H2) R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  have hm (a : H2) (ha : a ∈ closedBall (0:H2) R) :
      r74Free t a ∈ closedBall (0:H2) R := by
    rw [mem_closedBall,dist_zero_right,r74_free_norm]
    simpa only [mem_closedBall,dist_zero_right] using ha
  have h := hN.dist_le_mul (r74Free t v) (hm v hv) (r74Free t w) (hm w hw)
  simp only [dist_eq_norm,r74_free_isometry] at h
  simpa only [r75Interaction,dist_eq_norm,r74_free_isometry] using h

theorem r75_interaction_norm (N : H2 → H2) (R L : ℝ≥0)
    (hN : ∀ v ∈ closedBall (0:H2) R, ‖N v‖ ≤ L) (t : ℝ)
    (v : H2) (hv : v ∈ closedBall (0:H2) R) :
    ‖r75Interaction N t v‖ ≤ L := by
  unfold r75Interaction
  rw [r74_free_norm]
  apply hN
  rw [mem_closedBall,dist_zero_right,r74_free_norm]
  simpa only [mem_closedBall,dist_zero_right] using hv

/-- Local interaction-picture flow, with continuous dependence on
all initial data in a smaller ball, on the same symmetric interval.
The only nonlinear inputs are the genuine H²-coordinate map and its
bounded-ball Lipschitz and size estimates. -/
theorem r75_local_flow (N : H2 → H2) (hN : Continuous N)
    (R r L K : ℝ≥0) (d : ℝ) (hd : 0 < d)
    (hsize : (L:ℝ)*d ≤ (R:ℝ)-(r:ℝ))
    (hLip : LipschitzOnWith K N (closedBall (0:H2) R))
    (hbd : ∀ v ∈ closedBall (0:H2) R, ‖N v‖ ≤ L) :
    ∃ a : H2 × ℝ → H2,
      ContinuousOn a (closedBall (0:H2) r ×ˢ Icc (-d) d) ∧
      (∀ v ∈ closedBall (0:H2) r, a (v,0)=v ∧
        ∀ t ∈ Icc (-d) d,
          HasDerivWithinAt (fun s => a (v,s))
            (r75Interaction N t (a (v,t))) (Icc (-d) d) t) := by
  let t₀ : Icc (-d) d := ⟨0,⟨by linarith,hd.le⟩⟩
  have hP : IsPicardLindelof (r75Interaction N) t₀ (0:H2) R r L K := by
    constructor
    · intro t _
      exact r75_interaction_lip N R K hLip t
    · intro v _
      exact ((r75_interaction_continuous N hN).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    · intro t _ v hv
      exact r75_interaction_norm N R L hbd t v hv
    · change (L:ℝ)*max (d-0) (0-(-d)) ≤ (R:ℝ)-(r:ℝ)
      simpa only [sub_zero,zero_sub,neg_neg,max_self] using hsize
  obtain ⟨a,ha,hac⟩ := hP.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  exact ⟨a,hac,ha⟩

private theorem r75_integral_of_within_deriv {b f : ℝ → H2} {d t : ℝ} (hd : 0 < d)
    (ht : t ∈ Icc (-d) d) (hb : ContinuousOn b (Icc (-d) d))
    (hderiv : ∀ s ∈ Icc (-d) d, HasDerivWithinAt b (f s) (Icc (-d) d) s)
    (hf : IntervalIntegrable f volume 0 t) :
    (∫ s in (0:ℝ)..t, f s) = b t-b 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith,hd.le⟩
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hb.mono (uIcc_subset_Icc h0 ht))
    (fun s hs => ?_) hf
  have hlo : -d < s := (le_min h0.1 ht.1).trans_lt hs.1
  have hhi : s < d := hs.2.trans_le (max_le h0.2 ht.2)
  exact ((hderiv s ⟨hlo.le,hhi.le⟩).hasDerivAt (Icc_mem_nhds hlo hhi)).hasDerivWithinAt

private theorem r75_free_interaction_integral (N : H2 → H2) (b : ℝ → H2) (t : ℝ)
    (hi : IntervalIntegrable (fun s => r75Interaction N s (b s)) volume 0 t) :
    r74Free t (∫ s in (0:ℝ)..t, r75Interaction N s (b s)) =
      ∫ s in (0:ℝ)..t, r74Free (t-s) (N (r74Free s (b s))) := by
  let L := r74FreeLinear t
  change L (∫ s in (0:ℝ)..t, r75Interaction N s (b s)) = _
  calc
    _ = ∫ s in (0:ℝ)..t, L (r75Interaction N s (b s)) :=
      (L.intervalIntegral_comp_comm hi).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s _
      change r74Free t (r74Free (-s) (N (r74Free s (b s)))) =
        r74Free (t-s) (N (r74Free s (b s)))
      rw [← r74_free_add_time,sub_eq_add_neg]

set_option maxHeartbeats 1000000 in
/-- Duhamel form of the same local interaction-picture solution.
No nonlinear mild solution is an input. -/
theorem r93_local_duhamel_family (N : H2 → H2) (hN : Continuous N)
    (R r L K : ℝ≥0) (d : ℝ) (hd : 0 < d)
    (hsize : (L:ℝ)*d ≤ (R:ℝ)-(r:ℝ))
    (hLip : LipschitzOnWith K N (closedBall (0:H2) R))
    (hbd : ∀ v ∈ closedBall (0:H2) R, ‖N v‖ ≤ L) :
    ∃ u : H2 × ℝ → H2,
      ContinuousOn u (closedBall (0:H2) r ×ˢ Icc (-d) d) ∧
      ∀ v ∈ closedBall (0:H2) r, u (v,0) = v ∧
        ∀ t ∈ Icc (-d) d,
          u (v,t) = r74Free t v + ∫ s in (0:ℝ)..t, r74Free (t-s) (N (u (v,s))) := by
  obtain ⟨a,hac,ha⟩ := r75_local_flow N hN R r L K d hd hsize hLip hbd
  let u : H2 × ℝ → H2 := fun p => r74Free p.2 (a p)
  let D := closedBall (0:H2) r ×ˢ Icc (-d) d
  have hp : ContinuousOn (fun p : H2 × ℝ => (p.2,a p)) D := continuous_snd.continuousOn.prodMk hac
  have hc : ContinuousOn u D :=
    r75_free_joint.comp_continuousOn (f := fun p : H2 × ℝ => (p.2,a p)) hp
  refine ⟨u,hc,?_⟩
  intro v hv
  let b : ℝ → H2 := fun s => a (v,s)
  let I : Set ℝ := Icc (-d) d
  have hpair : Continuous (fun s : ℝ => (v,s)) := continuous_const.prodMk continuous_id
  have hbc : ContinuousOn b I :=
    hac.comp hpair.continuousOn (fun _ hs => ⟨hv,hs⟩)
  have hb0 : b 0=v := (ha v hv).1
  have hderiv : ∀ s ∈ I, HasDerivWithinAt b (r75Interaction N s (b s)) I s := (ha v hv).2
  let timeState : ℝ → ℝ × H2 := fun s => (s,b s)
  have htime : ContinuousOn timeState I :=
    (continuous_id.continuousOn : ContinuousOn (id : ℝ → ℝ) I).prodMk hbc
  have hF := (r75_interaction_continuous N hN).comp_continuousOn (f := timeState) htime
  change ContinuousOn (fun s => r75Interaction N s (b s)) I at hF
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hd.le,hd.le⟩
  refine ⟨(r74_free_zero (b 0)).trans hb0,?_⟩
  intro t ht
  have hi : IntervalIntegrable (fun s => r75Interaction N s (b s)) volume 0 t :=
    (hF.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable
  have hint : (∫ s in (0:ℝ)..t, r75Interaction N s (b s)) = b t-b 0 :=
    r75_integral_of_within_deriv (b := b) (f := fun s => r75Interaction N s (b s))
      hd ht hbc hderiv hi
  have hb : b t=v+∫ s in (0:ℝ)..t, r75Interaction N s (b s) := by
    have hsub : b t-v = ∫ s in (0:ℝ)..t, r75Interaction N s (b s) := by
      rw [hint,hb0]
    exact (sub_eq_iff_eq_add.mp hsub).trans (add_comm _ _)
  calc
    r74Free t (b t) = r74Free t (v+∫ s in (0:ℝ)..t, r75Interaction N s (b s)) :=
      congrArg (r74Free t) hb
    _ = r74Free t v+r74Free t (∫ s in (0:ℝ)..t, r75Interaction N s (b s)) :=
      r74_free_linear_add t _ _
    _ = r74Free t v+∫ s in (0:ℝ)..t, r74Free (t-s) (N (r74Free s (b s))) :=
      congrArg (r74Free t v + ·) (r75_free_interaction_integral N b t hi)

#print axioms r93_local_duhamel_family

theorem r75_local_duhamel (N : H2 → H2) (hN : Continuous N)
    (R r L K : ℝ≥0) (d : ℝ) (hd : 0 < d)
    (hsize : (L:ℝ)*d ≤ (R:ℝ)-(r:ℝ))
    (hLip : LipschitzOnWith K N (closedBall (0:H2) R))
    (hbd : ∀ v ∈ closedBall (0:H2) R, ‖N v‖ ≤ L)
    (v : H2) (hv : v ∈ closedBall (0:H2) r) :
    ∃ u : ℝ → H2, ContinuousOn u (Icc (-d) d) ∧ u 0=v ∧
      ∀ t ∈ Icc (-d) d,
        u t=r74Free t v+∫ s in (0:ℝ)..t, r74Free (t-s) (N (u s)) := by
  obtain ⟨u,huc,hu⟩ := r93_local_duhamel_family N hN R r L K d hd hsize hLip hbd
  have hpair : Continuous (fun s : ℝ => (v,s)) := continuous_const.prodMk continuous_id
  have ht : ContinuousOn (fun t : ℝ => u (v,t)) (Icc (-d) d) :=
    huc.comp hpair.continuousOn (fun _ hs => ⟨hv,hs⟩)
  exact ⟨(fun t => u (v,t)),ht,(hu v hv).1,(hu v hv).2⟩

#print axioms r75_free_joint
#print axioms r75_interaction_lip
#print axioms r75_local_flow
#print axioms r75_local_duhamel
end HBL.V7.Item50
end


/-! Realize the R74 free orbit and its distributional Laplacian in
unweighted physical L². The Bessel weight here uses Mathlib's Fourier
normalization, while the Laplacian symbol uses the physical 4π² factor. -/
noncomputable section
open MeasureTheory Set Filter FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap Laplacian Topology
namespace HBL.V7.Item50

private def r76BesselWeight (x : Item14.X) : ℂ :=
  Complex.ofReal ((1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2))

private def r76LaplacianWeight (x : Item14.X) : ℂ :=
  Complex.ofReal (-r74Frequency x) * r76BesselWeight x

private theorem r76_besselWeight_growth : r76BesselWeight.HasTemperateGrowth := by
  unfold r76BesselWeight
  fun_prop

private theorem r76_laplacianWeight_growth : r76LaplacianWeight.HasTemperateGrowth := by
  unfold r76LaplacianWeight r74Frequency r76BesselWeight
  fun_prop

private theorem r76_besselWeight_norm (x : Item14.X) :
    ‖r76BesselWeight x‖ = (1 + ‖x‖ ^ 2)⁻¹ := by
  have hx : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  rw [r76BesselWeight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx _), show (-2 : ℝ) / 2 = -1 by norm_num,
    Real.rpow_neg hx, Real.rpow_one]

private theorem r76_besselWeight_top :
    MemLp r76BesselWeight ∞ (volume : Measure Item14.X) := by
  refine memLp_top_of_bound r76_besselWeight_growth.1.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x => ?_)
  rw [r76_besselWeight_norm, inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem r76_laplacianWeight_norm_le (x : Item14.X) :
    ‖r76LaplacianWeight x‖ ≤ 4 * Real.pi ^ 2 := by
  have hfreq : 0 ≤ r74Frequency x := by unfold r74Frequency; positivity
  rw [r76LaplacianWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hfreq, r76_besselWeight_norm, r74Frequency, mul_assoc, ← div_eq_mul_inv]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one))

private theorem r76_laplacianWeight_top :
    MemLp r76LaplacianWeight ∞ (volume : Measure Item14.X) :=
  memLp_top_of_bound r76_laplacianWeight_growth.1.continuous.aestronglyMeasurable
    (4 * Real.pi ^ 2) (Eventually.of_forall r76_laplacianWeight_norm_le)

private def r76WeightedInverse {g : Item14.X → ℂ}
    (hg : MemLp g ∞ (volume : Measure Item14.X)) (v : H2) : H2 :=
  𝓕⁻ ((hg.toLp g) • v : H2)

private theorem r76_weightedInverse_toDistr {g : Item14.X → ℂ}
    (hGrowth : g.HasTemperateGrowth) (hg : MemLp g ∞ (volume : Measure Item14.X))
    (v : H2) :
    (r76WeightedInverse hg v : 𝓢'(Item14.X, ℂ)) = 𝓕⁻ (smulLeftCLM ℂ g (v : 𝓢'(Item14.X, ℂ))) := by
  rw [r76WeightedInverse, ← Lp.fourierInv_toTemperedDistribution_eq,
    Lp.toTemperedDistribution_smul_eq hGrowth hg v]

/-- The physical L² representative associated with a Fourier Bessel coordinate. -/
def r76PhysicalL2 (v : H2) : H2 := r76WeightedInverse r76_besselWeight_top v

/-- The physical L² representative of the distributional Laplacian. -/
def r76LaplacianL2 (v : H2) : H2 := r76WeightedInverse r76_laplacianWeight_top v

theorem r76_physicalL2_toDistr (t : ℝ) (v : H2) :
    (r76PhysicalL2 (r74Free t v) : 𝓢'(Item14.X, ℂ)) = r74PhysicalH2 t v := by
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  rw [r76PhysicalL2, r76_weightedInverse_toDistr r76_besselWeight_growth,
    r74PhysicalH2, besselPotential, fourierMultiplierCLM_apply,
    Lp.fourier_toTemperedDistribution_eq]
  change _ = 𝓕⁻ (smulLeftCLM ℂ r76BesselWeight (F (F.symm (r74Free t v)) : H2))
  rw [F.apply_symm_apply]

theorem r76_laplacianL2_toDistr (t : ℝ) (v : H2) :
    (r76LaplacianL2 (r74Free t v) : 𝓢'(Item14.X, ℂ)) = Δ (r74PhysicalH2 t v) := by
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  rw [r76LaplacianL2, r76_weightedInverse_toDistr r76_laplacianWeight_growth,
    r74PhysicalH2, besselPotential]
  change _ = Δ (fourierMultiplierCLM ℂ r76BesselWeight (F.symm (r74Free t v) : H2))
  have hNorm : (fun x : Item14.X => Complex.ofReal (‖x‖ ^ 2)).HasTemperateGrowth := by
    fun_prop
  rw [laplacian_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_fourierMultiplierCLM_apply r76_besselWeight_growth hNorm,
    ← Complex.coe_smul (-(2 * Real.pi) ^ 2), ← smul_apply,
    ← fourierMultiplierCLM_smul (r76_besselWeight_growth.mul hNorm)]
  have hsymbol :
      (Complex.ofReal (-(2 * Real.pi) ^ 2)) •
        (r76BesselWeight * fun x : Item14.X => Complex.ofReal (‖x‖ ^ 2)) =
        r76LaplacianWeight := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, r76LaplacianWeight, r74Frequency,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [hsymbol, fourierMultiplierCLM_apply, Lp.fourier_toTemperedDistribution_eq]
  change _ = 𝓕⁻ (smulLeftCLM ℂ r76LaplacianWeight (F (F.symm (r74Free t v)) : H2))
  rw [F.apply_symm_apply]

private theorem r76_phase_deriv (x : Item14.X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => r74Phase s x)
      (r74Phase t x * (Complex.ofReal (-r74Frequency x) * Complex.I)) t := by
  have hlin := (hasDerivAt_id t).const_mul (-r74Frequency x)
  have he : (fun s : ℝ => -r74Frequency x * id s) = (fun s => -s * r74Frequency x) := by
    funext s
    change -r74Frequency x * s = -s * r74Frequency x
    ring
  rw [he,mul_one] at hlin
  have h := (hlin.ofReal_comp.mul_const Complex.I).cexp
  simpa only [r74Phase] using h

private theorem r76_phase_increment (x : Item14.X) (t h : ℝ) :
    ‖r74Phase (t + h) x - r74Phase t x‖ ≤ |h| * r74Frequency x := by
  have hfreq : 0 ≤ r74Frequency x := by unfold r74Frequency; positivity
  rw [r74_phase_add, show r74Phase t x * r74Phase h x - r74Phase t x =
    r74Phase t x * (r74Phase h x - 1) by ring, norm_mul, r74_phase_norm, one_mul]
  unfold r74Phase
  rw [mul_comm _ Complex.I]
  simpa only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hfreq] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -h * r74Frequency x))

private def r76WeightedFree (t : ℝ) (v : H2) : H2 :=
  (r76_besselWeight_top.toLp r76BesselWeight) • r74Free t v

private def r76WeightedDerivative (t : ℝ) (v : H2) : H2 :=
  Complex.I • ((r76_laplacianWeight_top.toLp r76LaplacianWeight) • r74Free t v : H2)

private theorem r76_weightedFree_ae (t : ℝ) (v : H2) :
    ∀ᵐ x ∂(volume : Measure Item14.X),
      r76WeightedFree t v x = r76BesselWeight x * (r74Phase t x * v x) := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (r76_besselWeight_top.toLp r76BesselWeight)
    (r74Free t v), r76_besselWeight_top.coeFn_toLp, r74_free_ae t v] with x h₁ h₂ h₃
  rw [r76WeightedFree, h₁, Pi.smul_apply', smul_eq_mul, h₂, h₃]

private theorem r76_weightedDerivative_ae (t : ℝ) (v : H2) :
    ∀ᵐ x ∂(volume : Measure Item14.X),
      r76WeightedDerivative t v x =
        Complex.I * (r76LaplacianWeight x * (r74Phase t x * v x)) := by
  let w : Lp ℂ ∞ (volume : Measure Item14.X) := r76_laplacianWeight_top.toLp r76LaplacianWeight
  filter_upwards [Lp.coeFn_smul Complex.I (w • r74Free t v : H2),
    Lp.coeFn_lpSMul (r := 2) w (r74Free t v),
    r76_laplacianWeight_top.coeFn_toLp, r74_free_ae t v] with x h₁ h₂ h₃ h₄
  change (Complex.I • (w • r74Free t v : H2)) x = _
  rw [h₁, Pi.smul_apply, h₂, Pi.smul_apply']
  simp only [smul_eq_mul]
  change _ * ((r76_laplacianWeight_top.toLp r76LaplacianWeight) x * r74Free t v x) = _
  rw [h₃, h₄]

set_option maxHeartbeats 1500000 in
private theorem r76_weightedFree_hasDerivAt (t : ℝ) (v : H2) :
    HasDerivAt (fun s : ℝ => r76WeightedFree s v) (r76WeightedDerivative t v) t := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let C : ℝ := 4 * Real.pi ^ 2
  let J (h : ℝ) (x : Item14.X) : ℂ := h⁻¹ • (r74Phase (t+h) x - r74Phase t x)
  let D (x : Item14.X) : ℂ := Complex.I * (r76LaplacianWeight x * (r74Phase t x * v x))
  let E (h : ℝ) (x : Item14.X) : ℝ := ‖r76BesselWeight x * (J h x * v x) - D x‖ ^ 2
  have hJ (h : ℝ) (x : Item14.X) : ‖J h x‖ ≤ r74Frequency x := by
    have hfreq : 0 ≤ r74Frequency x := by unfold r74Frequency; positivity
    by_cases hh : h = 0
    · simp only [J, hh, inv_zero, zero_smul, norm_zero]
      exact hfreq
    change ‖h⁻¹ • (r74Phase (t+h) x - r74Phase t x)‖ ≤ r74Frequency x
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    calc
      _ ≤ |h|⁻¹ * (|h| * r74Frequency x) :=
        mul_le_mul_of_nonneg_left (r76_phase_increment x t h) (by positivity)
      _ = r74Frequency x := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  have hW (x : Item14.X) : ‖r76BesselWeight x‖ * r74Frequency x = ‖r76LaplacianWeight x‖ := by
    have hfreq : 0 ≤ r74Frequency x := by unfold r74Frequency; positivity
    rw [r76LaplacianWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hfreq, mul_comm]
  have hD (x : Item14.X) : ‖D x‖ ≤ C * ‖v x‖ := by
    change ‖Complex.I * (r76LaplacianWeight x * (r74Phase t x * v x))‖ ≤ C * ‖v x‖
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, r74_phase_norm, one_mul]
    exact mul_le_mul_of_nonneg_right (r76_laplacianWeight_norm_le x) (norm_nonneg _)
  have hbound (h : ℝ) (x : Item14.X) : ‖E h x‖ ≤ (2 * C) ^ 2 * ‖v x‖ ^ 2 := by
    have hf : ‖r76BesselWeight x * (J h x * v x)‖ ≤ C * ‖v x‖ := by
      rw [norm_mul, norm_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ ‖r76BesselWeight x‖ * r74Frequency x :=
          mul_le_mul_of_nonneg_left (hJ h x) (norm_nonneg _)
        _ = ‖r76LaplacianWeight x‖ := hW x
        _ ≤ C := r76_laplacianWeight_norm_le x
    change ‖‖r76BesselWeight x * (J h x * v x) - D x‖ ^ 2‖ ≤ (2 * C) ^ 2 * ‖v x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_sub_le _ _).trans ((add_le_add hf (hD x)).trans_eq (by ring))
  have hm (h : ℝ) : AEStronglyMeasurable (E h) (volume : Measure Item14.X) := by
    have hJc : Continuous (J h) := by
      change Continuous ((h⁻¹ : ℝ) • (r74Phase (t+h) - r74Phase t))
      exact ((r74_phase_continuous (t+h)).sub (r74_phase_continuous t)).const_smul h⁻¹
    have hv := Lp.aestronglyMeasurable v
    have hw : AEStronglyMeasurable r76BesselWeight (volume : Measure Item14.X) :=
      r76_besselWeight_growth.1.continuous.aestronglyMeasurable
    have hl : AEStronglyMeasurable r76LaplacianWeight (volume : Measure Item14.X) :=
      r76_laplacianWeight_growth.1.continuous.aestronglyMeasurable
    have hp : AEStronglyMeasurable (r74Phase t) (volume : Measure Item14.X) :=
      (r74_phase_continuous t).aestronglyMeasurable
    exact ((hw.mul (hJc.aestronglyMeasurable.mul hv)).sub
      ((hl.mul (hp.mul hv)).const_mul Complex.I)).norm.pow 2
  have hpoint (x : Item14.X) : Tendsto (fun h => E h x) (𝓝[≠] 0) (𝓝 0) := by
    have hj := (r76_phase_deriv x t).tendsto_slope_zero
    change Tendsto (fun h => J h x) _ _ at hj
    have h' := ((hj.mul_const (v x)).const_mul (r76BesselWeight x)).sub_const (D x)
    have hz : r76BesselWeight x *
        ((r74Phase t x * (Complex.ofReal (-r74Frequency x) * Complex.I)) * v x) - D x = 0 := by
      unfold D r76LaplacianWeight
      ring
    rw [hz] at h'
    simpa only [E, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using h'.norm.pow 2
  have hvi : Integrable (fun x : Item14.X => ‖v x‖ ^ 2) := (Lp.memLp v).norm.integrable_sq
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure Item14.X)) (F := E) (f := fun _ => (0:ℝ))
    (fun x => (2 * C) ^ 2 * ‖v x‖ ^ 2) (Eventually.of_forall hm)
    (Eventually.of_forall fun h => Eventually.of_forall (hbound h))
    (hvi.const_mul _) (Eventually.of_forall hpoint)
  have he (h : ℝ) : ‖h⁻¹ • (r76WeightedFree (t+h) v - r76WeightedFree t v) -
        r76WeightedDerivative t v‖ ^ 2 = ∫ x, E h x := by
    rw [← lap_square]
    apply integral_congr_ae
    let a := r76WeightedFree (t+h) v
    let b := r76WeightedFree t v
    let d := r76WeightedDerivative t v
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (a-b)) d, Lp.coeFn_smul h⁻¹ (a-b),
      Lp.coeFn_sub a b, r76_weightedFree_ae (t+h) v, r76_weightedFree_ae t v,
      r76_weightedDerivative_ae t v] with x h₁ h₂ h₃ h₄ h₅ h₆
    change ‖(h⁻¹ • (a-b) - d) x‖ ^ 2 = E h x
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply]
    change ‖h⁻¹ • (r76WeightedFree (t+h) v x - r76WeightedFree t v x) -
      r76WeightedDerivative t v x‖ ^ 2 = _
    rw [h₄, h₅, h₆]
    unfold E J D
    congr 2
    simp only [Complex.real_smul]
    ring
  simp only [integral_zero] at hi
  have hsq : Tendsto (fun h : ℝ => ‖h⁻¹ • (r76WeightedFree (t+h) v - r76WeightedFree t v) -
      r76WeightedDerivative t v‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by simpa only [he] using hi
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)] using hroot

/-- The strong time derivative of the actual free orbit in physical L². -/
theorem r76_free_hasDerivAt (t : ℝ) (v : H2) :
    HasDerivAt (fun s : ℝ => r76PhysicalL2 (r74Free s v))
      (Complex.I • r76LaplacianL2 (r74Free t v)) t := by
  let F := (fourierInvCLM ℂ H2).restrictScalars ℝ
  have hd := F.hasFDerivAt.comp_hasDerivAt t (r76_weightedFree_hasDerivAt t v)
  change HasDerivAt (fun s : ℝ => r76PhysicalL2 (r74Free s v))
    (𝓕⁻ (r76WeightedDerivative t v)) t at hd
  rw [r76WeightedDerivative, fourierInv_smul] at hd
  exact hd

#print axioms r76_physicalL2_toDistr
#print axioms r76_laplacianL2_toDistr
#print axioms r76_free_hasDerivAt
end HBL.V7.Item50
end


/-! Use the inverse Fourier transform on L¹ to obtain the bounded
continuous representative of the same physical H² state. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap BoundedContinuousFunction InnerProductSpace
namespace HBL.V7.Item50

private theorem r77_besselWeight_two :
    MemLp r76BesselWeight 2 (volume : Measure Item14.X) := by
  apply (memLp_two_iff_integrable_sq_norm
    r76_besselWeight_growth.1.continuous.aestronglyMeasurable).mpr
  have hd : (Module.finrank ℝ Item14.X : ℝ) < (4 : ℝ) := by
    norm_num [Item14.X, finrank_euclideanSpace_fin]
  apply (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Item14.X)) hd).congr
  filter_upwards with x
  rw [show (-4 : ℝ) / 2 = -2 by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_two, r76_besselWeight_norm, inv_pow]

private abbrev R77FrequencyL1 := Lp ℂ 1 (volume : Measure Item14.X)

private def r77FrequencyL1 : H2 →L[ℂ] R77FrequencyL1 :=
  (ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure Item14.X) 2 2 1
    (r77_besselWeight_two.toLp r76BesselWeight)

private theorem r77_frequencyL1_toDistr (v : H2) :
    (r77FrequencyL1 v : 𝓢'(Item14.X, ℂ)) = smulLeftCLM ℂ r76BesselWeight v := by
  let w := r77_besselWeight_two.toLp r76BesselWeight
  have hw : r77FrequencyL1 v = (w • v : R77FrequencyL1) := by
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 1) w v,
      Lp.coeFn_lpSMul (r := 1) w v] with x hx hy
    change ((ContinuousLinearMap.lsmul ℂ ℂ).holder 1 w v) x = _
    rw [hx,hy]
    rfl
  rw [hw]
  exact Lp.toTemperedDistribution_smul_eq r76_besselWeight_growth r77_besselWeight_two v

/-- The bounded continuous physical representative, as a continuous linear map of Fourier
Bessel coordinates. -/
def r77PhysicalContinuous : H2 →L[ℂ] Item14.X →ᵇ ℂ :=
  (Real.Lp.fourierTransformInvCLM Item14.X ℂ).comp r77FrequencyL1

private theorem r77_inverse_fourier_test (f : R77FrequencyL1) (φ : 𝓢(Item14.X, ℂ)) :
    (∫ x, φ x • Real.Lp.fourierTransformInv f x) = (𝓕⁻ (f : 𝓢'(Item14.X, ℂ))) φ := by
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure Item14.X)) (ν := (volume : Measure Item14.X))
    (L := -innerₗ Item14.X) Real.continuous_fourierChar
    (by
      change Continuous (fun p : Item14.X × Item14.X => -inner ℝ p.1 p.2)
      exact continuous_inner.neg) (φ.integrable (μ := (volume : Measure Item14.X)))
    (L1.integrable_coeFn f)
  have hflip : (-innerₗ Item14.X).flip = -innerₗ Item14.X := by
    ext x y
    simp [real_inner_comm]
  rw [hflip] at hs
  change (∫ x, (𝓕⁻ (φ : Item14.X → ℂ)) x • f x) =
    ∫ x, φ x • (𝓕⁻ (f : Item14.X → ℂ)) x at hs
  rw [TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply (μ := (volume : Measure Item14.X)) f (𝓕⁻ φ)]
  simpa only [Real.Lp.fourierTransformInv_apply, SchwartzMap.fourierInv_coe] using hs.symm

theorem r77_physicalContinuous_ae (v : H2) :
    (r77PhysicalContinuous v : Item14.X → ℂ) =ᵐ[volume] (r76PhysicalL2 v : Item14.X → ℂ) := by
  refine ae_eq_of_integral_contDiff_smul_eq
    (r77PhysicalContinuous v).continuous.locallyIntegrable
    ((Lp.memLp (r76PhysicalL2 v)).locallyIntegrable (by norm_num)) ?_
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg' : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg
  let φ := hgc'.toSchwartzMap hg'
  have hdist : (𝓕⁻ (r77FrequencyL1 v : 𝓢'(Item14.X, ℂ))) =
      (r76PhysicalL2 v : 𝓢'(Item14.X, ℂ)) := by
    rw [r77_frequencyL1_toDistr, r76PhysicalL2,
      r76_weightedInverse_toDistr r76_besselWeight_growth]
  change (∫ x, φ x • r77PhysicalContinuous v x) = ∫ x, φ x • r76PhysicalL2 v x
  simp only [r77PhysicalContinuous, ContinuousLinearMap.comp_apply,
    Real.Lp.fourierTransformInvCLM_apply]
  rw [r77_inverse_fourier_test, hdist, Lp.toTemperedDistribution_apply]

/-- Uniform pointwise estimate in the Fourier Bessel norm. -/
theorem r77_physicalContinuous_bound (v : H2) (x : Item14.X) :
    ‖r77PhysicalContinuous v x‖ ≤ ‖r77PhysicalContinuous‖ * ‖v‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm (r77PhysicalContinuous v) x).trans
    (r77PhysicalContinuous.le_opNorm v)

#print axioms r77_physicalContinuous_ae
#print axioms r77_physicalContinuous_bound
end HBL.V7.Item50
end

/-! Represent the physical nonlinearity in L² using the same Cartesian integral
as the v7 equation. Closure in H² requires estimates on two spatial derivatives. -/
noncomputable section
open MeasureTheory Filter
open scoped BoundedContinuousFunction
namespace HBL.V7.Item50
open HBL.Modulation.AffineTail (hartreeKappa)

private theorem r78_hartree_formula (f : Item14.Field) (x : Item14.X) :
    HBL.RegularRadiation.hartreeNonlinearity hartreeKappa f x = Item14.hartree f x := by
  have hi : HBL.RegularRadiation.potential (HBL.RegularRadiation.quarticDensity f) x =
      Complex.ofReal (∫ y : Item14.X, Item14.densityRow f x y) := by
    rw [HBL.RegularRadiation.potential, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with y
    simp only [HBL.RegularRadiation.quarticDensity, HBL.RegularRadiation.kernel,
      Item14.densityRow, HBL.Modulation.Monopole.physicalHartreeKernel, ← Complex.ofReal_mul,
      norm_sub_rev]
  simp only [HBL.RegularRadiation.hartreeNonlinearity, hi, Item14.hartree,
    Complex.ofReal_mul, mul_assoc]

private theorem r78_hartree_memLp (v : H2) :
    MemLp (Item14.hartree (r77PhysicalContinuous v)) 2 (volume : Measure Item14.X) := by
  let f : Item14.Field := r77PhysicalContinuous v
  let R := max (‖r77PhysicalContinuous‖ * ‖v‖) ‖r76PhysicalL2 v‖
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_right _ _)
  have hf : MemLp f 2 := MemLp.ae_eq (r77_physicalContinuous_ae v).symm (Lp.memLp (r76PhysicalL2 v))
  have hb : ∀ᵐ x, ‖f x‖ ≤ R :=
    Eventually.of_forall fun x => (r77_physicalContinuous_bound v x).trans (le_max_left _ _)
  have hn : (∫ x : Item14.X, ‖f x‖ ^ 2) ≤ R ^ 2 := by
    calc
      _ = ∫ x : Item14.X, ‖r76PhysicalL2 v x‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [r77_physicalContinuous_ae v] with x hx
        change ‖r77PhysicalContinuous v x‖ ^ 2 = _
        rw [hx]
      _ = ‖r76PhysicalL2 v‖ ^ 2 := lap_square _
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  exact MemLp.ae_eq (Eventually.of_forall (r78_hartree_formula f))
    (HBL.RegularRadiation.hartree_L2_bound hartreeKappa f hf R hR hb hn).1

/-- The genuine Cartesian Hartree nonlinearity evaluated on the physical H² state. -/
def r78HartreeL2 (v : H2) : H2 := (r78_hartree_memLp v).toLp _

theorem r78_hartreeL2_ae (v : H2) :
    (r78HartreeL2 v : Item14.X → ℂ) =ᵐ[volume] Item14.hartree (r77PhysicalContinuous v) :=
  (r78_hartree_memLp v).coeFn_toLp

/-- A smooth square-integrable part of the physical inverse-square kernel. -/
def r78SmoothKernel (x : Item14.X) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

/-- The complementary part, integrable both at the origin and at infinity. -/
def r78IntegrableKernel (x : Item14.X) : ℝ :=
  HBL.Modulation.Monopole.physicalHartreeKernel x - r78SmoothKernel x

theorem r78_kernel_split (x : Item14.X) :
    r78IntegrableKernel x + r78SmoothKernel x =
      HBL.Modulation.Monopole.physicalHartreeKernel x := by
  unfold r78IntegrableKernel
  exact sub_add_cancel _ _

theorem r78_smoothKernel_memLp : MemLp r78SmoothKernel 2 (volume : Measure Item14.X) := by
  exact MemLp.ae_eq (Eventually.of_forall r76_besselWeight_norm) r77_besselWeight_two.norm

theorem r78_integrableKernel_integrable :
    Integrable r78IntegrableKernel (volume : Measure Item14.X) := by
  have hm : Measurable r78IntegrableKernel := by
    unfold r78IntegrableKernel r78SmoothKernel HBL.Modulation.Monopole.physicalHartreeKernel
    fun_prop
  refine ((near_kernel_integrable 1 one_pos).add (far_kernel_square_integrable 1 one_pos)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [(volume : Measure Item14.X).ae_ne (0 : Item14.X)] with x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he : r78IntegrableKernel x = (‖x‖ ^ 2 * (1 + ‖x‖ ^ 2))⁻¹ := by
    unfold r78IntegrableKernel r78SmoothKernel HBL.Modulation.Monopole.physicalHartreeKernel
    have h₂ : ‖x‖ ^ 2 ≠ 0 := by positivity
    have h₁ : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    field_simp [h₂,h₁]
    ring
  change ‖r78IntegrableKernel x‖ ≤ nearKernelRadial 1 ‖x‖ + farKernelSquareRadial 1 ‖x‖
  rw [he, Real.norm_of_nonneg (by positivity)]
  by_cases h : ‖x‖ ≤ 1
  · rw [nearKernelRadial, ite_eq_left h, farKernelSquareRadial, ite_eq_right (not_lt.mpr h), add_zero]
    exact inv_anti₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  · rw [nearKernelRadial, ite_eq_right h, farKernelSquareRadial, ite_eq_left (lt_of_not_ge h), zero_add]
    apply inv_anti₀ (by positivity)
    calc
      ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

#print axioms r78_hartreeL2_ae
#print axioms r78_kernel_split
#print axioms r78_smoothKernel_memLp
#print axioms r78_integrableKernel_integrable
end HBL.V7.Item50
end

/-! The L¹–L² convolution bound used by the Fourier H² product and by the
physical kernel split. Weighted Cauchy–Schwarz and Tonelli yield the estimate
without differentiating the inverse-square singularity. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HBL.V7.Item50

private def r79Convolution {𝕜 : Type*} [RCLike 𝕜] (f g : Item14.X → 𝕜) (x : Item14.X) : 𝕜 :=
  ∫ y : Item14.X, f y * g (x-y)

private theorem r79_sqrt_product (a b : ℝ≥0∞) :
    a ^ (1/2 : ℝ) * (a * b ^ (2:ℕ)) ^ (1/2 : ℝ) = a * b := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    ← ENNReal.rpow_natCast b 2, ← ENNReal.rpow_mul]
  norm_num

private theorem r79_sqrt_square (a : ℝ≥0∞) : (a ^ (1/2 : ℝ)) ^ (2 : ℕ) = a := by
  rw [← ENNReal.rpow_mul_natCast]
  norm_num

set_option maxHeartbeats 1500000 in
theorem r79_convolution_memLp_two {𝕜 : Type*} [RCLike 𝕜] (f g : Item14.X → 𝕜)
    (hf : MemLp f 1 (volume : Measure Item14.X))
    (hg : MemLp g 2 (volume : Measure Item14.X)) :
    MemLp (r79Convolution f g) 2 (volume : Measure Item14.X) := by
  let μ : Measure Item14.X := volume
  let A := ∫⁻ y, ‖f y‖ₑ ∂μ
  let B := ∫⁻ x, ‖g x‖ₑ ^ (2:ℕ) ∂μ
  let C (x : Item14.X) := ∫⁻ y, ‖f y‖ₑ * ‖g (x-y)‖ₑ ^ (2:ℕ) ∂μ
  have ha : A < ∞ := (memLp_one_iff_integrable.mp hf).hasFiniteIntegral
  have hb : B < ∞ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      hg.aestronglyMeasurable).mp hg.eLpNorm_lt_top
    simpa only [B, ENNReal.toReal_ofNat, ENNReal.rpow_two] using h
  have hF : AEMeasurable (fun y => ‖f y‖ₑ) μ := hf.aestronglyMeasurable.enorm
  have hG : AEMeasurable (fun x => ‖g x‖ₑ ^ (2:ℕ)) μ :=
    hg.aestronglyMeasurable.enorm.pow_const _
  have hM : AEMeasurable (fun p : Item14.X × Item14.X => ‖f p.2‖ₑ * ‖g (p.1-p.2)‖ₑ ^ (2:ℕ))
      (μ.prod μ) := by
    have ht : AEStronglyMeasurable (fun p : Item14.X × Item14.X => g (p.1-p.2)) (μ.prod μ) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant μ μ)
    exact (hf.aestronglyMeasurable.comp_snd.enorm).mul
      (ht.enorm.pow_const _)
  have hC : (∫⁻ x, C x ∂μ) = A * B := by
    have hrow (y : Item14.X) :
        (∫⁻ x, ‖f y‖ₑ * ‖g (x-y)‖ₑ ^ (2:ℕ) ∂μ) = ‖f y‖ₑ * B := by
      have ht : AEMeasurable (fun x => ‖g (x-y)‖ₑ ^ (2:ℕ)) μ :=
        hG.comp_quasiMeasurePreserving (measurePreserving_sub_right μ y).quasiMeasurePreserving
      rw [lintegral_const_mul'' _ ht,
        lintegral_sub_right_eq_self (μ := μ) (fun x : Item14.X => ‖g x‖ₑ ^ (2:ℕ)) y]
    change (∫⁻ x, ∫⁻ y, ‖f y‖ₑ * ‖g (x-y)‖ₑ ^ (2:ℕ) ∂μ ∂μ) = _
    rw [lintegral_lintegral_swap hM]
    simp_rw [hrow]
    rw [lintegral_mul_const'' _ hF]
  have hpoint (x : Item14.X) : ‖r79Convolution f g x‖ₑ ^ (2:ℕ) ≤ A * C x := by
    have hGx : AEMeasurable (fun y => ‖g (x-y)‖ₑ ^ (2:ℕ)) μ :=
      hG.comp_quasiMeasurePreserving (μ.measurePreserving_sub_left x).quasiMeasurePreserving
    have hcs := ENNReal.lintegral_mul_norm_pow_le (p := (1/2 : ℝ)) (q := (1/2 : ℝ))
      hF (hF.mul hGx) (by norm_num) (by norm_num) (by norm_num)
    simp only [Pi.mul_apply,r79_sqrt_product] at hcs
    have hconv : ‖r79Convolution f g x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * ‖g (x-y)‖ₑ ∂μ := by
      simpa only [r79Convolution, enorm_mul] using
        (enorm_integral_le_lintegral_enorm (μ := μ) (fun y => f y * g (x-y)))
    calc
      _ ≤ (A ^ (1/2 : ℝ) * C x ^ (1/2 : ℝ)) ^ (2:ℕ) :=
        pow_le_pow_left' (hconv.trans hcs) 2
      _ = _ := by rw [mul_pow, r79_sqrt_square, r79_sqrt_square]
  have hFin : (∫⁻ x, ‖r79Convolution f g x‖ₑ ^ (2:ℕ) ∂μ) < ∞ := by
    apply (lintegral_mono hpoint).trans_lt
    rw [lintegral_const_mul'' _ hM.lintegral_prod_right',hC]
    finiteness
  have hm : AEStronglyMeasurable (r79Convolution f g) μ := by
    have h := hf.aestronglyMeasurable.convolution (L := ContinuousLinearMap.mul 𝕜 𝕜)
      hg.aestronglyMeasurable
    exact h
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hm).mpr
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hFin

#print axioms r79_convolution_memLp_two
end HBL.V7.Item50
end

/-! Pointwise multiplication in H² from Fourier convolution. The same inverse
Fourier representative used by the physical equation realizes the product. -/
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped ENNReal BoundedContinuousFunction
namespace HBL.V7.Item50

private def r80Bracket (x : Item14.X) : ℝ := 1 + ‖x‖ ^ 2

private def r80Weighted (f : Item14.X → ℂ) (x : Item14.X) : ℂ :=
  Complex.ofReal (r80Bracket x) * f x

private theorem r80_bracket_pos (x : Item14.X) : 0 < r80Bracket x := by
  unfold r80Bracket
  positivity

private theorem r80_bracket_le (x y : Item14.X) :
    r80Bracket x ≤ 2 * (r80Bracket y + r80Bracket (x-y)) := by
  have hn : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
    calc
      ‖x‖ = ‖y + (x-y)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  unfold r80Bracket
  nlinarith [sq_nonneg (‖y‖ - ‖x-y‖)]

private theorem r80_weight_cancel (x : Item14.X) :
    Complex.ofReal (r80Bracket x) * r76BesselWeight x = 1 := by
  have hp := r80_bracket_pos x
  change Complex.ofReal (r80Bracket x) * Complex.ofReal ((r80Bracket x) ^ ((-2:ℝ)/2)) = 1
  rw [show (-2:ℝ)/2 = -1 by norm_num, Real.rpow_neg hp.le, Real.rpow_one,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne', Complex.ofReal_one]

private theorem r80_frequency_ae (v : H2) :
    (r77FrequencyL1 v : Item14.X → ℂ) =ᵐ[volume] (fun x => r76BesselWeight x * v x) := by
  let w := r77_besselWeight_two.toLp r76BesselWeight
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 1) w v,
    r77_besselWeight_two.coeFn_toLp] with x hx hw
  change ((ContinuousLinearMap.lsmul ℂ ℂ).holder 1 w v) x = _
  rw [hx]
  change (r77_besselWeight_two.toLp r76BesselWeight) x * v x = _
  rw [hw]

private theorem r80_frequency_memLp (v : H2) :
    MemLp (r77FrequencyL1 v : Item14.X → ℂ) 2 (volume : Measure Item14.X) := by
  apply (Lp.memLp v).of_le_mul (c := 1) (Lp.aestronglyMeasurable (r77FrequencyL1 v))
  filter_upwards [r80_frequency_ae v] with x hx
  rw [hx, norm_mul, r76_besselWeight_norm]
  exact mul_le_mul_of_nonneg_right ((inv_le_one₀ (r80_bracket_pos x)).2
    (le_add_of_nonneg_right (sq_nonneg _))) (norm_nonneg _)

private theorem r80_weightedFrequency_memLp (v : H2) :
    MemLp (r80Weighted (r77FrequencyL1 v)) 2 (volume : Measure Item14.X) := by
  refine MemLp.ae_eq ?_ (Lp.memLp v)
  filter_upwards [r80_frequency_ae v] with x hx
  rw [r80Weighted, hx, ← mul_assoc, r80_weight_cancel, one_mul]

private theorem r80_convolution_comm (f g : Item14.X → ℝ) :
    r79Convolution f g = r79Convolution g f := by
  have h := convolution_flip (f := g) (g := f) (L := ContinuousLinearMap.mul ℝ ℝ)
    (μ := (volume : Measure Item14.X))
  rw [ContinuousLinearMap.flip_mul] at h
  exact h

private theorem r80_row_integrable {𝕜 : Type*} [RCLike 𝕜] {f g : Item14.X → 𝕜}
    (hf : MemLp f 2 (volume : Measure Item14.X)) (hg : MemLp g 2 (volume : Measure Item14.X))
    (x : Item14.X) : Integrable (fun y => f y * g (x-y)) :=
  (ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul 𝕜 𝕜) hf hg) x

set_option maxHeartbeats 2000000 in
private theorem r80_weightedConvolution_memLp (v w : H2) :
    MemLp (r80Weighted (r79Convolution (r77FrequencyL1 v) (r77FrequencyL1 w))) 2
      (volume : Measure Item14.X) := by
  let f : Item14.X → ℂ := r77FrequencyL1 v
  let g : Item14.X → ℂ := r77FrequencyL1 w
  let F : Item14.X → ℝ := fun x => ‖r80Weighted f x‖
  let G : Item14.X → ℝ := fun x => ‖r80Weighted g x‖
  let a : Item14.X → ℝ := fun x => ‖f x‖
  let b : Item14.X → ℝ := fun x => ‖g x‖
  have hf : MemLp f 2 := r80_frequency_memLp v
  have hg : MemLp g 2 := r80_frequency_memLp w
  have hF : MemLp F 2 := (r80_weightedFrequency_memLp v).norm
  have hG : MemLp G 2 := (r80_weightedFrequency_memLp w).norm
  have ha : MemLp a 1 := (Lp.memLp (r77FrequencyL1 v)).norm
  have hb : MemLp b 1 := (Lp.memLp (r77FrequencyL1 w)).norm
  have hleft : MemLp (r79Convolution F b) 2 := by
    rw [r80_convolution_comm F b]
    exact r79_convolution_memLp_two b F hb hF
  have hright : MemLp (r79Convolution a G) 2 := r79_convolution_memLp_two a G ha hG
  have hwc : Continuous (fun x => Complex.ofReal (r80Bracket x)) := by
    unfold r80Bracket
    fun_prop
  have hm := (r79_convolution_memLp_two f g (Lp.memLp (r77FrequencyL1 v)) hg).aestronglyMeasurable
  apply (hleft.add hright).of_le_mul (c := 2) (hwc.aestronglyMeasurable.mul hm)
  filter_upwards with x
  have hrow : Integrable (fun y => a y * b (x-y)) := r80_row_integrable hf.norm hg.norm x
  have hrow₁ : Integrable (fun y => F y * b (x-y)) := r80_row_integrable hF hg.norm x
  have hrow₂ : Integrable (fun y => a y * G (x-y)) := r80_row_integrable hf.norm hG x
  have hpoint (y : Item14.X) : r80Bracket x * (a y * b (x-y)) ≤
      2 * (F y * b (x-y) + a y * G (x-y)) := by
    have hn := mul_le_mul_of_nonneg_right (r80_bracket_le x y)
      (mul_nonneg (norm_nonneg (f y)) (norm_nonneg (g (x-y))))
    change _ ≤ 2 * (‖r80Weighted f y‖ * b (x-y) + a y * ‖r80Weighted g (x-y)‖)
    simp only [r80Weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (r80_bracket_pos _), a, b]
    convert hn using 1
    ring
  change ‖r80Weighted (r79Convolution f g) x‖ ≤
    2 * ‖r79Convolution F b x + r79Convolution a G x‖
  calc
    _ ≤ r80Bracket x * ∫ y, a y * b (x-y) := by
      rw [r80Weighted, norm_mul, Complex.norm_real, Real.norm_of_nonneg (r80_bracket_pos x).le]
      apply mul_le_mul_of_nonneg_left _ (r80_bracket_pos x).le
      simpa only [r79Convolution, norm_mul, a, b] using
        (norm_integral_le_integral_norm (fun y => f y * g (x-y)))
    _ ≤ 2 * (r79Convolution F b x + r79Convolution a G x) := by
      unfold r79Convolution
      rw [← integral_add hrow₁ hrow₂, ← integral_const_mul, ← integral_const_mul]
      exact integral_mono (hrow.const_mul _) ((hrow₁.add hrow₂).const_mul _) hpoint
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

private def r80Product (v w : H2) : H2 := (r80_weightedConvolution_memLp v w).toLp _

theorem r80_product_realizes (v w : H2) (x : Item14.X) :
    r77PhysicalContinuous (r80Product v w) x = r77PhysicalContinuous v x * r77PhysicalContinuous w x := by
  let f : Item14.X → ℂ := r77FrequencyL1 v
  let g : Item14.X → ℂ := r77FrequencyL1 w
  let c : Item14.X → ℂ := r79Convolution f g
  have hc : (r77FrequencyL1 (r80Product v w) : Item14.X → ℂ) =ᵐ[volume] c := by
    filter_upwards [r80_frequency_ae (r80Product v w),
      (r80_weightedConvolution_memLp v w).coeFn_toLp] with y hy hxy
    rw [hy]
    change r76BesselWeight y * ((r80_weightedConvolution_memLp v w).toLp _) y = _
    rw [hxy]
    change r76BesselWeight y * (Complex.ofReal (r80Bracket y) * c y) = c y
    rw [← mul_assoc, mul_comm (r76BesselWeight y), r80_weight_cancel, one_mul]
  simp only [r77PhysicalContinuous, ContinuousLinearMap.comp_apply, Real.Lp.fourierTransformInvCLM_apply,
    Real.Lp.fourierTransformInv_apply]
  rw [Real.fourierInv_congr_ae hc x]
  simp only [Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq (L1.integrable_coeFn (r77FrequencyL1 v))
    (L1.integrable_coeFn (r77FrequencyL1 w)) (-x)

private theorem r80_physical_injective : Function.Injective r77PhysicalContinuous := by
  intro v w h
  have hp : r76PhysicalL2 v = r76PhysicalL2 w := by
    apply Lp.ext
    have hw := r77_physicalContinuous_ae w
    rw [← h] at hw
    exact (r77_physicalContinuous_ae v).symm.trans hw
  let m := r76_besselWeight_top.toLp r76BesselWeight
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  change F.symm (m • v) = F.symm (m • w) at hp
  have hmul : (m • v : H2) = m • w := F.symm.injective hp
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m v, Lp.coeFn_lpSMul (r := 2) m w,
    r76_besselWeight_top.coeFn_toLp] with x hv hw hx
  have hval := congrArg (fun u : H2 => u x) hmul
  rw [hv,hw] at hval
  simp only [Pi.smul_apply',smul_eq_mul] at hval
  change (r76_besselWeight_top.toLp r76BesselWeight) x * v x =
    (r76_besselWeight_top.toLp r76BesselWeight) x * w x at hval
  rw [hx] at hval
  have hne : r76BesselWeight x ≠ 0 := by
    intro hz
    have hc := r80_weight_cancel x
    rw [hz, mul_zero] at hc
    exact zero_ne_one hc
  exact mul_left_cancel₀ hne hval

/-- The H² product realized as a bounded bilinear map. -/
theorem r80_product_bilinear :
    ∃ P : H2 →L[ℝ] H2 →L[ℝ] H2,
      ∀ v w x, r77PhysicalContinuous (P v w) x = r77PhysicalContinuous v x * r77PhysicalContinuous w x := by
  let e (x : Item14.X) : H2 →L[ℝ] ℂ :=
    ((BoundedContinuousFunction.evalCLM ℂ x).comp r77PhysicalContinuous).restrictScalars ℝ
  have hsep (v w : H2) (h : ∀ x, e x v = e x w) : v = w := by
    apply r80_physical_injective
    exact BoundedContinuousFunction.ext h
  obtain ⟨P,hP⟩ := Item41.lift_bilinear e hsep r80Product
    (fun v x => ⟨((ContinuousLinearMap.mul ℝ ℂ) (e x v)).comp (e x),
      fun w => r80_product_realizes v w x⟩)
    (fun w x => ⟨((ContinuousLinearMap.mul ℝ ℂ).flip (e x w)).comp (e x),
      fun v => r80_product_realizes v w x⟩)
  exact ⟨P,fun v w x => (congrArg (fun a => r77PhysicalContinuous a x) (hP v w)).trans
    (r80_product_realizes v w x)⟩

#print axioms r80_product_realizes
#print axioms r80_product_bilinear
end HBL.V7.Item50
end

/-! The H² graph characterization at the actual Fourier normalization.
It allows a physical second-derivative estimate to be used directly in the
same Fourier Bessel coordinates as the local flow. -/
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap Laplacian
namespace HBL.V7.Item50

theorem r81_bessel_two_graph (u : 𝓢'(Item14.X, ℂ)) :
    besselPotential Item14.X ℂ 2 u = u - (4*Real.pi^2 : ℝ)⁻¹ • Δ u := by
  let g : Item14.X → ℂ := fun x => Complex.ofReal (‖x‖ ^ 2)
  have hg : g.HasTemperateGrowth := by unfold g; fun_prop
  have h1 : (fun _ : Item14.X => (1 : ℂ)).HasTemperateGrowth := by fun_prop
  have hs : (fun x : Item14.X => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ ((2:ℝ)/2))) =
      (fun _ : Item14.X => (1 : ℂ)) + g := by
    funext x
    simp [g]
  have hb : besselPotential Item14.X ℂ 2 u = u + fourierMultiplierCLM ℂ g u := by
    rw [besselPotential, hs, fourierMultiplierCLM_apply, smulLeftCLM_add h1 hg,
      add_apply, fourierInv_add, smulLeftCLM_const, one_smul, fourierInv_fourier_eq,
      fourierMultiplierCLM_apply]
  have hc : (4*Real.pi^2 : ℝ)⁻¹ * (2*Real.pi)^2 = 1 := by
    field_simp [Real.pi_ne_zero]; ring
  have hΔ : (4*Real.pi^2 : ℝ)⁻¹ • Δ u = -fourierMultiplierCLM ℂ g u := by
    rw [laplacian_eq_fourierMultiplierCLM, smul_smul, mul_neg, hc, neg_one_smul]
  rw [hb, hΔ, sub_neg_eq_add]

theorem r81_memSobolev_of_laplacian (f g : H2)
    (hg : Δ (f : 𝓢'(Item14.X, ℂ)) = (g : 𝓢'(Item14.X, ℂ))) :
    MemSobolev 2 2 (f : 𝓢'(Item14.X, ℂ)) := by
  let L := Lp.toTemperedDistributionCLM ℂ (volume : Measure Item14.X) 2
  refine ⟨f - (4*Real.pi^2 : ℝ)⁻¹ • g,?_⟩
  change besselPotential Item14.X ℂ 2 (f : 𝓢'(Item14.X, ℂ)) = L _
  rw [r81_bessel_two_graph, hg, map_sub, ContinuousLinearMap.map_smul_of_tower]
  rfl

#print axioms r81_bessel_two_graph
#print axioms r81_memSobolev_of_laplacian
end HBL.V7.Item50
end

/-! The smooth part of the inverse-square kernel belongs to physical H².
Directional derivatives are identified by integration by parts with Schwartz tests. -/
noncomputable section
open MeasureTheory Filter TemperedDistribution
open scoped ENNReal SchwartzMap LineDeriv Laplacian RealInnerProductSpace
namespace HBL.V7.Item50

private theorem r82_temperate_mul_test_integrable {f : Item14.X → ℂ}
    (hf : f.HasTemperateGrowth) (φ : 𝓢(Item14.X, ℂ)) :
    Integrable (fun x => f x * φ x) := by
  have hi : Integrable (fun x : Item14.X => SchwartzMap.smulLeftCLM ℂ f φ x)
      (volume : Measure Item14.X) := (SchwartzMap.smulLeftCLM ℂ f φ).integrable
  simpa only [SchwartzMap.smulLeftCLM_apply_apply hf, smul_eq_mul] using hi

private theorem r82_lineDeriv_toDistr {f df : Item14.X → ℂ} (d : Item14.X)
    (hf : f.HasTemperateGrowth) (hdf : df.HasTemperateGrowth)
    (hderiv : ∀ x, HasLineDerivAt ℝ f (df x) x d) :
    ∂_{d} (hf.toTemperedDistribution (volume : Measure Item14.X)) =
      hdf.toTemperedDistribution (volume : Measure Item14.X) := by
  ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg]
  change -(∫ x : Item14.X, (∂_{d} φ) x • f x) = ∫ x : Item14.X, φ x • df x
  simp only [smul_eq_mul]
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (v := d)
    (r82_temperate_mul_test_integrable hdf φ)
    (r82_temperate_mul_test_integrable hf (∂_{d} φ))
    (r82_temperate_mul_test_integrable hf φ)
    (fun x _ => hderiv x) (fun x _ => (SchwartzMap.hasFDerivAt φ x).hasLineDerivAt d)
  change (∫ x, f x * (∂_{d} φ) x) = -∫ x, df x * φ x at hi
  simpa only [neg_neg,mul_comm] using congrArg (fun z : ℂ => -z) hi

private theorem r82_toLp_toDistr {f : Item14.X → ℂ}
    (hf : f.HasTemperateGrowth) (hm : MemLp f 2 (volume : Measure Item14.X)) :
    ((hm.toLp f : H2) : 𝓢'(Item14.X, ℂ)) = hf.toTemperedDistribution volume := by
  ext φ
  rw [Lp.toTemperedDistribution_apply]
  change (∫ x : Item14.X, φ x • (hm.toLp f) x) = ∫ x : Item14.X, φ x • f x
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]

private def r82First (d x : Item14.X) : ℝ :=
  -2 * inner ℝ x d * r78SmoothKernel x ^ 2

private def r82Second (d x : Item14.X) : ℝ :=
  -2 * ‖d‖ ^ 2 * r78SmoothKernel x ^ 2 + 8 * (inner ℝ x d) ^ 2 * r78SmoothKernel x ^ 3

private theorem r82_smoothKernel_pos (x : Item14.X) : 0 < r78SmoothKernel x := by
  unfold r78SmoothKernel
  positivity

private theorem r82_smoothKernel_le_one (x : Item14.X) : r78SmoothKernel x ≤ 1 := by
  rw [r78SmoothKernel,inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem r82_smoothKernel_growth : r78SmoothKernel.HasTemperateGrowth := by
  have h : r78SmoothKernel = fun x : Item14.X => (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
    funext x
    rw [r78SmoothKernel, Real.rpow_neg (by positivity), Real.rpow_one]
  rw [h]
  fun_prop

private theorem r82_smoothKernel_deriv (x d : Item14.X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => r78SmoothKernel (x+s • d)) (r82First d (x+t • d)) t := by
  have hl : HasDerivAt (fun s : ℝ => x+s • d) d t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const d).const_add x
  have ha := hl.norm_sq.const_add (1:ℝ)
  have hp : (1 + ‖x+t • d‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have h := ha.inv hp
  convert h using 1
  · rfl
  · simp only [r82First,r78SmoothKernel,div_eq_mul_inv,inv_pow]; ring

private theorem r82_first_deriv (x d : Item14.X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => r82First d (x+s • d)) (r82Second d (x+t • d)) t := by
  have hl : HasDerivAt (fun s : ℝ => x+s • d) d t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const d).const_add x
  have hJ : HasDerivAt (fun s : ℝ => inner ℝ (x+s • d) d) (‖d‖ ^ 2) t := by
    simpa only [Function.comp_def,innerSL_apply_apply,real_inner_comm d,real_inner_self_eq_norm_sq]
      using (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hl
  have h := (hJ.const_mul (-2)).mul ((r82_smoothKernel_deriv x d t).pow 2)
  convert h using 1
  · rfl
  · unfold r82First r82Second
    simp only [Pi.pow_apply]
    ring

private theorem r82_smoothKernel_line (x d : Item14.X) :
    HasLineDerivAt ℝ (fun y => Complex.ofReal (r78SmoothKernel y))
      (Complex.ofReal (r82First d x)) x d := by
  change HasDerivAt (fun s : ℝ => Complex.ofReal (r78SmoothKernel (x+s • d))) _ 0
  simpa only [zero_smul,add_zero] using (r82_smoothKernel_deriv x d 0).ofReal_comp

private theorem r82_first_line (x d : Item14.X) :
    HasLineDerivAt ℝ (fun y => Complex.ofReal (r82First d y)) (Complex.ofReal (r82Second d x)) x d := by
  change HasDerivAt (fun s : ℝ => Complex.ofReal (r82First d (x+s • d))) _ 0
  simpa only [zero_smul,add_zero] using (r82_first_deriv x d 0).ofReal_comp

private theorem r82_smooth_growth :
    (fun x => Complex.ofReal (r78SmoothKernel x)).HasTemperateGrowth := by
  have h := r82_smoothKernel_growth
  fun_prop

private theorem r82_first_growth (d : Item14.X) :
    (fun x => Complex.ofReal (r82First d x)).HasTemperateGrowth := by
  have h := r82_smoothKernel_growth
  unfold r82First
  fun_prop

private theorem r82_second_growth (d : Item14.X) :
    (fun x => Complex.ofReal (r82Second d x)).HasTemperateGrowth := by
  have h := r82_smoothKernel_growth
  unfold r82Second
  fun_prop

private theorem r82_second_norm (d x : Item14.X) :
    ‖Complex.ofReal (r82Second d x)‖ ≤ (10 * ‖d‖ ^ 2) * r78SmoothKernel x := by
  let s := r78SmoothKernel x
  have hs : 0 ≤ s := (r82_smoothKernel_pos x).le
  have hsmall : s ≤ 1 := r82_smoothKernel_le_one x
  have hsq : s ^ 2 ≤ s := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hsmall)]
  have hr : ‖x‖ ^ 2 * s ≤ 1 := by
    rw [show s = (1 + ‖x‖ ^ 2)⁻¹ from rfl, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have hinner : (inner ℝ x d) ^ 2 ≤ ‖x‖ ^ 2 * ‖d‖ ^ 2 := by
    have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x d) 2
    simpa only [sq_abs,mul_pow] using hi
  have htail : (inner ℝ x d) ^ 2 * s ^ 3 ≤ ‖d‖ ^ 2 * s := by
    calc
      _ ≤ (‖x‖ ^ 2 * ‖d‖ ^ 2) * s ^ 3 := mul_le_mul_of_nonneg_right hinner (by positivity)
      _ = (‖x‖ ^ 2 * s) * (‖d‖ ^ 2 * s ^ 2) := by ring
      _ ≤ ‖d‖ ^ 2 * s ^ 2 := mul_le_of_le_one_left (by positivity) hr
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs]
  change |-2 * ‖d‖ ^ 2 * s ^ 2 + 8 * (inner ℝ x d) ^ 2 * s ^ 3| ≤ _
  calc
    _ ≤ |-2 * ‖d‖ ^ 2 * s ^ 2| + |8 * (inner ℝ x d) ^ 2 * s ^ 3| := abs_add_le _ _
    _ = 2 * ‖d‖ ^ 2 * s ^ 2 + 8 * ((inner ℝ x d) ^ 2 * s ^ 3) := by
      rw [show -2 * ‖d‖ ^ 2 * s ^ 2 = -(2 * ‖d‖ ^ 2 * s ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖d‖), htail]

private theorem r82_second_memLp (d : Item14.X) :
    MemLp (fun x => Complex.ofReal (r82Second d x)) 2 (volume : Measure Item14.X) := by
  apply r78_smoothKernel_memLp.of_le_mul (c := 10 * ‖d‖ ^ 2)
    (r82_second_growth d).1.continuous.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (r82_smoothKernel_pos x).le]
  exact r82_second_norm d x

theorem r82_smoothKernel_hasH2 :
    ∃ v : H2, ∀ x, r77PhysicalContinuous v x = Complex.ofReal (r78SmoothKernel x) := by
  let e := stdOrthonormalBasis ℝ Item14.X
  let f : Item14.X → ℂ := fun x => Complex.ofReal (r78SmoothKernel x)
  let g : Item14.X → ℂ := fun x => ∑ i, Complex.ofReal (r82Second (e i) x)
  have hf : MemLp f 2 := r78_smoothKernel_memLp.ofReal
  have hg : MemLp g 2 := memLp_finsetSum _ (fun i _ => r82_second_memLp (e i))
  let f₂ := hf.toLp f
  let g₂ := hg.toLp g
  have hΔ : Δ (f₂ : 𝓢'(Item14.X, ℂ)) = (g₂ : 𝓢'(Item14.X, ℂ)) := by
    rw [r82_toLp_toDistr r82_smooth_growth hf, laplacian_eq_sum e]
    have h (i : Fin (Module.finrank ℝ Item14.X)) :
        ∂_{e i} (∂_{e i} (r82_smooth_growth.toTemperedDistribution volume)) =
          (r82_second_growth (e i)).toTemperedDistribution volume := by
      rw [r82_lineDeriv_toDistr (e i) r82_smooth_growth (r82_first_growth (e i))
        (fun x => r82_smoothKernel_line x (e i)),
        r82_lineDeriv_toDistr (e i) (r82_first_growth (e i)) (r82_second_growth (e i))
        (fun x => r82_first_line x (e i))]
    simp_rw [h]
    ext φ
    rw [Lp.toTemperedDistribution_apply]
    simp only [sum_apply]
    change (∑ i, ∫ x : Item14.X, φ x • Complex.ofReal (r82Second (e i) x)) = _
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      change _ = φ x • (hg.toLp g) x
      rw [hx, Finset.smul_sum]
    · intro i _
      simpa only [smul_eq_mul,mul_comm] using
        (r82_temperate_mul_test_integrable (r82_second_growth (e i)) φ)
  obtain ⟨v,hv⟩ := r74_physical_zero_surjective (f₂ : 𝓢'(Item14.X, ℂ))
    (r81_memSobolev_of_laplacian f₂ g₂ hΔ)
  have hdist := (r76_physicalL2_toDistr 0 v).trans hv
  rw [r74_free_zero] at hdist
  have hLp : r76PhysicalL2 v = f₂ := by
    let L := Lp.toTemperedDistributionCLM ℂ (volume : Measure Item14.X) 2
    have hi : Function.Injective L := LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
    apply hi
    exact hdist
  have hfa : (r76PhysicalL2 v : Item14.X → ℂ) =ᵐ[volume] f := by
    rw [hLp]
    exact hf.coeFn_toLp
  have he := Measure.eq_of_ae_eq ((r77_physicalContinuous_ae v).trans hfa)
    (r77PhysicalContinuous v).continuous r82_smooth_growth.1.continuous
  exact ⟨v,congrFun he⟩

#print axioms r82_smoothKernel_hasH2
end HBL.V7.Item50
end

/-! Physical translation acts on the Fourier Bessel coordinate by multiplication
by its unit-modulus character. This gives a strongly continuous translation family
for constructing the Hartree potential as a Bochner integral in H². -/
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped ENNReal BoundedContinuousFunction Topology RealInnerProductSpace
namespace HBL.V7.Item50

private def r83ShiftPhase (y ξ : Item14.X) : ℂ :=
  Complex.exp (Complex.ofReal (-2 * Real.pi * inner ℝ ξ y) * Complex.I)

private theorem r83_shiftPhase_norm (y ξ : Item14.X) : ‖r83ShiftPhase y ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem r83_shiftPhase_continuous (y : Item14.X) : Continuous (r83ShiftPhase y) := by
  unfold r83ShiftPhase
  fun_prop

private theorem r83_shiftPhase_continuous_parameter (ξ : Item14.X) :
    Continuous (fun y => r83ShiftPhase y ξ) := by
  unfold r83ShiftPhase
  fun_prop

private theorem r83_translate_mem (y : Item14.X) (v : H2) :
    MemLp (fun ξ => r83ShiftPhase y ξ * v ξ) 2 (volume : Measure Item14.X) := by
  apply (Lp.memLp v).of_le_mul (c := 1)
    ((r83_shiftPhase_continuous y).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
  filter_upwards with ξ
  rw [Pi.mul_apply,norm_mul,r83_shiftPhase_norm]

def r83Translate (y : Item14.X) (v : H2) : H2 := (r83_translate_mem y v).toLp _

private theorem r83_translate_ae (y : Item14.X) (v : H2) :
    ∀ᵐ ξ ∂(volume : Measure Item14.X), r83Translate y v ξ = r83ShiftPhase y ξ * v ξ :=
  (r83_translate_mem y v).coeFn_toLp

theorem r83_translate_norm (y : Item14.X) (v : H2) : ‖r83Translate y v‖ = ‖v‖ := by
  have he : (∫ ξ : Item14.X, ‖r83Translate y v ξ‖ ^ 2) = ∫ ξ : Item14.X, ‖v ξ‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [r83_translate_ae y v] with ξ hξ
    rw [hξ,norm_mul,r83_shiftPhase_norm,one_mul]
  rw [lap_square,lap_square] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem r83_translate_continuous (v : H2) : Continuous (fun y => r83Translate y v) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let F (z : Item14.X) (ξ : Item14.X) := ‖(r83ShiftPhase z ξ - r83ShiftPhase y ξ) * v ξ‖ ^ 2
  have hvi : Integrable (fun ξ : Item14.X => ‖v ξ‖ ^ 2) := (Lp.memLp v).norm.integrable_sq
  have hm (z : Item14.X) : AEStronglyMeasurable (F z) (volume : Measure Item14.X) :=
    ((((r83_shiftPhase_continuous z).sub (r83_shiftPhase_continuous y)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v)).norm.pow 2)
  have hbound (z ξ : Item14.X) : ‖F z ξ‖ ≤ 4 * ‖v ξ‖ ^ 2 := by
    have he := norm_sub_le (r83ShiftPhase z ξ) (r83ShiftPhase y ξ)
    rw [r83_shiftPhase_norm,r83_shiftPhase_norm] at he
    change ‖‖(r83ShiftPhase z ξ - r83ShiftPhase y ξ) * v ξ‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul]
    calc
      _ ≤ ((1+1)*‖v ξ‖) ^ 2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right he (norm_nonneg _)) 2
      _ = _ := by ring
  have hlim (ξ : Item14.X) : Tendsto (fun z => F z ξ) (𝓝 y) (𝓝 0) := by
    have hc : ContinuousAt (fun z => r83ShiftPhase z ξ) y :=
      (r83_shiftPhase_continuous_parameter ξ).continuousAt
    have hf : ContinuousAt (fun z => F z ξ) y :=
      ((hc.sub_const (r83ShiftPhase y ξ)).mul_const (v ξ)).norm.pow 2
    have hz : F y ξ = 0 := by simp [F]
    simpa only [hz] using hf.tendsto
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure Item14.X)) (F := F) (f := fun _ => (0:ℝ))
    (fun ξ => 4*‖v ξ‖^2) (Eventually.of_forall hm)
    (Eventually.of_forall fun z => Eventually.of_forall (hbound z)) (hvi.const_mul _)
    (Eventually.of_forall hlim)
  have he (z : Item14.X) : ‖r83Translate z v-r83Translate y v‖ ^ 2 = ∫ ξ, F z ξ := by
    rw [← lap_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (r83Translate z v) (r83Translate y v),r83_translate_ae z v,
      r83_translate_ae y v] with ξ h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
    unfold F
    rw [sub_mul]
  have ht : Tendsto (fun z => ‖r83Translate z v-r83Translate y v‖ ^ 2) (𝓝 y) (𝓝 0) := by
    simpa only [integral_zero,he] using hi
  have hr : Tendsto (fun z => Real.sqrt (‖r83Translate z v-r83Translate y v‖ ^ 2))
      (𝓝 y) (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using hr

theorem r83_translate_realizes (y : Item14.X) (v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r83Translate y v) x = r77PhysicalContinuous v (x-y) := by
  let f : Item14.X → ℂ := r77FrequencyL1 v
  have h : (r77FrequencyL1 (r83Translate y v) : Item14.X → ℂ) =ᵐ[volume]
      (fun ξ => r83ShiftPhase y ξ * f ξ) := by
    filter_upwards [r80_frequency_ae (r83Translate y v), r83_translate_ae y v,
      r80_frequency_ae v] with ξ h₁ h₂ h₃
    change _ = r83ShiftPhase y ξ * r77FrequencyL1 v ξ
    rw [h₁,h₂,h₃]
    ring
  simp only [r77PhysicalContinuous, ContinuousLinearMap.comp_apply,
    Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply]
  rw [Real.fourierInv_congr_ae h x, Real.fourierInv_eq', Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [r83ShiftPhase,smul_eq_mul,← mul_assoc,← Complex.exp_add,inner_sub_right,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_ofNat]
  congr 1
  ring

#print axioms r83_translate_norm
#print axioms r83_translate_continuous
#print axioms r83_translate_realizes
end HBL.V7.Item50
end

/-! Convolution of an integrable scalar function with a physical H² state.
Construction in the complete Fourier Bessel coordinate preserves the pointwise
physical convolution and gives its operator norm bound. -/
noncomputable section
open MeasureTheory Filter
open scoped BoundedContinuousFunction ENNReal
namespace HBL.V7.Item50

private theorem r84_translate_add (y : Item14.X) (v w : H2) :
    r83Translate y (v+w) = r83Translate y v + r83Translate y w := by
  apply r80_physical_injective
  ext x
  simp only [r83_translate_realizes,map_add,BoundedContinuousFunction.add_apply]

private theorem r84_translate_smul (y : Item14.X) (c : ℂ) (v : H2) :
    r83Translate y (c • v) = c • r83Translate y v := by
  apply r80_physical_injective
  ext x
  simp only [r83_translate_realizes,map_smul,BoundedContinuousFunction.smul_apply]

private def r84Convolution (f : R77FrequencyL1) (v : H2) : H2 :=
  ∫ y : Item14.X, f y • r83Translate y v

private theorem r84_convolution_integrable (f : R77FrequencyL1) (v : H2) :
    Integrable (fun y : Item14.X => f y • r83Translate y v) := by
  refine ((L1.integrable_coeFn f).norm.mul_const ‖v‖).mono'
    ((Lp.aestronglyMeasurable f).smul (r83_translate_continuous v).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul, r83_translate_norm]

private theorem r84_convolution_add_left (f g : R77FrequencyL1) (v : H2) :
    r84Convolution (f+g) v = r84Convolution f v + r84Convolution g v := by
  unfold r84Convolution
  rw [← integral_add (r84_convolution_integrable f v) (r84_convolution_integrable g v)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy, Pi.add_apply, add_smul]

private theorem r84_convolution_smul_left (c : ℂ) (f : R77FrequencyL1) (v : H2) :
    r84Convolution (c • f) v = c • r84Convolution f v := by
  unfold r84Convolution
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with y hy
  rw [hy,Pi.smul_apply,smul_eq_mul,mul_smul]

private theorem r84_convolution_add_right (f : R77FrequencyL1) (v w : H2) :
    r84Convolution f (v+w) = r84Convolution f v + r84Convolution f w := by
  unfold r84Convolution
  simp only [r84_translate_add,smul_add]
  exact integral_add (r84_convolution_integrable f v) (r84_convolution_integrable f w)

private theorem r84_convolution_smul_right (c : ℂ) (f : R77FrequencyL1) (v : H2) :
    r84Convolution f (c • v) = c • r84Convolution f v := by
  unfold r84Convolution
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [r84_translate_smul,smul_comm]

private theorem r84_convolution_norm (f : R77FrequencyL1) (v : H2) :
    ‖r84Convolution f v‖ ≤ ‖f‖ * ‖v‖ := by
  unfold r84Convolution
  apply (norm_integral_le_integral_norm _).trans_eq
  simp_rw [norm_smul,r83_translate_norm,integral_mul_const,L1.norm_eq_integral_norm]

def r84ConvolutionCLM : R77FrequencyL1 →L[ℂ] H2 →L[ℂ] H2 :=
  LinearMap.mkContinuous₂
    (.mk₂ ℂ r84Convolution r84_convolution_add_left r84_convolution_smul_left
      r84_convolution_add_right r84_convolution_smul_right)
    1 (fun f v => by
      change ‖r84Convolution f v‖ ≤ 1 * ‖f‖ * ‖v‖
      rw [one_mul]
      exact r84_convolution_norm f v)

theorem r84_convolution_realizes (f : R77FrequencyL1) (v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r84ConvolutionCLM f v) x =
      ∫ y : Item14.X, f y * r77PhysicalContinuous v (x-y) := by
  let e := (BoundedContinuousFunction.evalCLM ℂ x).comp r77PhysicalContinuous
  change e (∫ y : Item14.X, f y • r83Translate y v) = _
  calc
    _ = ∫ y : Item14.X, e (f y • r83Translate y v) :=
      (e.integral_comp_comm (r84_convolution_integrable f v)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [e.map_smul]
      change f y * r77PhysicalContinuous (r83Translate y v) x = _
      rw [r83_translate_realizes]

#print axioms r84_convolution_realizes
end HBL.V7.Item50
end

/-! Complex conjugation of the physical H² representative corresponds to
conjugation and reflection of the Fourier Bessel coordinate. -/
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped ENNReal BoundedContinuousFunction RealInnerProductSpace
namespace HBL.V7.Item50

private theorem r85_conjugate_memLp (v : H2) :
    MemLp (fun ξ => starRingEnd ℂ (v (-ξ))) 2 (volume : Measure Item14.X) :=
  ((Lp.memLp v).comp_measurePreserving (Measure.measurePreserving_neg _)).star

private def r85Conjugate (v : H2) : H2 := (r85_conjugate_memLp v).toLp _

private theorem r85_conjugate_ae (v : H2) :
    ∀ᵐ ξ ∂(volume : Measure Item14.X), r85Conjugate v ξ = starRingEnd ℂ (v (-ξ)) :=
  (r85_conjugate_memLp v).coeFn_toLp

private theorem r85_conjugate_norm (v : H2) : ‖r85Conjugate v‖ = ‖v‖ := by
  have h : (∫ ξ : Item14.X, ‖r85Conjugate v ξ‖ ^ 2) = ∫ ξ : Item14.X, ‖v ξ‖ ^ 2 := by
    rw [← integral_neg_eq_self (fun ξ : Item14.X => ‖v ξ‖ ^ 2) volume]
    apply integral_congr_ae
    filter_upwards [r85_conjugate_ae v] with ξ hξ
    rw [hξ, Complex.norm_conj]
  rw [lap_square,lap_square] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem r85_conjugate_realizes (v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r85Conjugate v) x = starRingEnd ℂ (r77PhysicalContinuous v x) := by
  let f : Item14.X → ℂ := r77FrequencyL1 v
  have hneg := (Measure.measurePreserving_neg (volume : Measure Item14.X)).quasiMeasurePreserving
    |>.ae_eq_comp (r80_frequency_ae v)
  have h : (r77FrequencyL1 (r85Conjugate v) : Item14.X → ℂ) =ᵐ[volume]
      (fun ξ => starRingEnd ℂ (f (-ξ))) := by
    filter_upwards [r80_frequency_ae (r85Conjugate v),r85_conjugate_ae v,hneg] with ξ h₁ h₂ h₃
    change f (-ξ) = r76BesselWeight (-ξ) * v (-ξ) at h₃
    rw [h₁,h₂,h₃,map_mul]
    simp only [r76BesselWeight,norm_neg,Complex.conj_ofReal]
  simp only [r77PhysicalContinuous, ContinuousLinearMap.comp_apply,
    Real.Lp.fourierTransformInvCLM_apply,Real.Lp.fourierTransformInv_apply]
  rw [Real.fourierInv_congr_ae h x,Real.fourierInv_eq',Real.fourierInv_eq',← integral_conj]
  let g (ξ : Item14.X) :=
    Complex.exp (Complex.ofReal (2 * Real.pi * inner ℝ ξ x) * Complex.I) • starRingEnd ℂ (f (-ξ))
  change (∫ ξ, g ξ) = _
  rw [← integral_neg_eq_self g (volume : Measure Item14.X)]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [g,neg_neg,smul_eq_mul,map_mul,← Complex.exp_conj,Complex.conj_ofReal,
    Complex.conj_I,inner_neg_left,mul_neg,Complex.ofReal_neg,neg_mul]
  rfl

/-- Bounded real-linear complex conjugation on H². -/
def r85ConjugateCLM : H2 →L[ℝ] H2 :=
  LinearMap.mkContinuous
    { toFun := r85Conjugate
      map_add' := by
        intro v w
        apply r80_physical_injective
        ext x
        simp only [r85_conjugate_realizes,map_add,BoundedContinuousFunction.add_apply]
      map_smul' := by
        intro c v
        apply r80_physical_injective
        ext x
        rw [RingHom.id_apply,r85_conjugate_realizes,
          r77PhysicalContinuous.map_smul_of_tower, r77PhysicalContinuous.map_smul_of_tower]
        change starRingEnd ℂ ((c:ℂ) * r77PhysicalContinuous v x) =
          (c:ℂ) * r77PhysicalContinuous (r85Conjugate v) x
        rw [map_mul,Complex.conj_ofReal,r85_conjugate_realizes] }
    1 (fun v => by
      change ‖r85Conjugate v‖ ≤ 1 * ‖v‖
      rw [one_mul,r85_conjugate_norm])

theorem r85_conjugateCLM_realizes (v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r85ConjugateCLM v) x = starRingEnd ℂ (r77PhysicalContinuous v x) :=
  r85_conjugate_realizes v x

#print axioms r85_conjugateCLM_realizes
end HBL.V7.Item50
end

/-! The actual Hartree map in H² coordinates. The quartic density is used
both as an H² state and as an integrable physical function. The same two
kernel terms give the physical potential in the original Cartesian equation. -/
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped ENNReal BoundedContinuousFunction
namespace HBL.V7.Item50
open HBL.Modulation.AffineTail (hartreeKappa)

private def r86Product : H2 →L[ℝ] H2 →L[ℝ] H2 := Classical.choose r80_product_bilinear

private theorem r86_product_realizes (v w : H2) (x : Item14.X) :
    r77PhysicalContinuous (r86Product v w) x = r77PhysicalContinuous v x * r77PhysicalContinuous w x :=
  Classical.choose_spec r80_product_bilinear v w x

private def r86Square (v : H2) : H2 := r86Product v (r85ConjugateCLM v)

private def r86Density (v : H2) : H2 := r86Product (r86Square v) (r86Square v)

private def r86Cube (v : H2) : H2 := r86Product (r86Square v) v

private theorem r86_square_realizes (v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r86Square v) x = Complex.ofReal (‖r77PhysicalContinuous v x‖ ^ 2) := by
  rw [r86Square,r86_product_realizes,r85_conjugateCLM_realizes,Complex.mul_conj,← Complex.sq_norm]

private theorem r86_density_realizes (v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r86Density v) x =
      HBL.RegularRadiation.quarticDensity (r77PhysicalContinuous v) x := by
  simp only [r86Density,r86_product_realizes,r86_square_realizes,
    ← Complex.ofReal_mul,HBL.RegularRadiation.quarticDensity]
  congr 1
  ring

private theorem r86_cube_realizes (v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r86Cube v) x =
      Complex.ofReal (‖r77PhysicalContinuous v x‖ ^ 2) * r77PhysicalContinuous v x := by
  rw [r86Cube,r86_product_realizes,r86_square_realizes]

private def r86PhysicalL2CLM : H2 →L[ℂ] H2 :=
  (fourierInvCLM ℂ H2).comp
    ((ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure Item14.X) ∞ 2 2
      (r76_besselWeight_top.toLp r76BesselWeight))

private theorem r86_physicalL2CLM_eq (v : H2) : r86PhysicalL2CLM v = r76PhysicalL2 v := by
  unfold r86PhysicalL2CLM r76PhysicalL2 r76WeightedInverse
  let b := r76_besselWeight_top.toLp r76BesselWeight
  change 𝓕⁻ ((ContinuousLinearMap.lsmul ℂ ℂ).holder 2 b v) = 𝓕⁻ (b • v : H2)
  rfl

private def r86L1Product : H2 →L[ℂ] H2 →L[ℂ] R77FrequencyL1 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure Item14.X) 2 2 1

private def r86DensityL1 (v : H2) : R77FrequencyL1 :=
  r86L1Product (r86PhysicalL2CLM (r86Square v)) (r86PhysicalL2CLM (r86Square v))

private theorem r86_densityL1_realizes (v : H2) :
    (r86DensityL1 v : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous (r86Density v) := by
  let u := r86PhysicalL2CLM (r86Square v)
  have hu : (u : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous (r86Square v) := by
    simp only [u,r86_physicalL2CLM_eq]
    exact (r77_physicalContinuous_ae (r86Square v)).symm
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) u u,hu] with x h₁ h₂
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 1 u u) x = _
  rw [h₁]
  change u x * u x = _
  rw [h₂,r86Density,r86_product_realizes]

private def r86NearKernel : R77FrequencyL1 := r78_integrableKernel_integrable.ofReal.toL1 _

private theorem r86_nearKernel_ae :
    (r86NearKernel : Item14.X → ℂ) =ᵐ[volume] (fun x => Complex.ofReal (r78IntegrableKernel x)) :=
  r78_integrableKernel_integrable.ofReal.coeFn_toL1

private def r86SmoothKernel : H2 := Classical.choose r82_smoothKernel_hasH2

private theorem r86_smoothKernel_realizes (x : Item14.X) :
    r77PhysicalContinuous r86SmoothKernel x = Complex.ofReal (r78SmoothKernel x) :=
  Classical.choose_spec r82_smoothKernel_hasH2 x

private def r86Potential (v : H2) : H2 :=
  r84ConvolutionCLM r86NearKernel (r86Density v) + r84ConvolutionCLM (r86DensityL1 v) r86SmoothKernel

private theorem r86_row_integrable (f : R77FrequencyL1) (g : Item14.X →ᵇ ℂ) (x : Item14.X) :
    Integrable (fun y => f y * g (x-y)) := by
  have hg : Continuous (fun y : Item14.X => g (x-y)) := g.continuous.comp
    (continuous_const.sub continuous_id)
  refine ((L1.integrable_coeFn f).norm.mul_const ‖g‖).mono'
    ((Lp.aestronglyMeasurable f).mul hg.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm (x-y)) (norm_nonneg _)

set_option maxHeartbeats 1700000 in
private theorem r86_potential_realizes (v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r86Potential v) x = HBL.RegularRadiation.potential
      (HBL.RegularRadiation.quarticDensity (r77PhysicalContinuous v)) x := by
  let ρ := r77PhysicalContinuous (r86Density v)
  let K₁ : Item14.X → ℂ := fun y => Complex.ofReal (r78IntegrableKernel y)
  let K₂ : Item14.X → ℂ := fun y => Complex.ofReal (r78SmoothKernel y)
  have hnear : (∫ y : Item14.X, r86NearKernel y * ρ (x-y)) = ∫ y, K₁ (x-y) * ρ y := by
    calc
      _ = ∫ y, K₁ y * ρ (x-y) := by
        apply integral_congr_ae
        filter_upwards [r86_nearKernel_ae] with y hy
        rw [hy]
      _ = _ := by
        have h := integral_sub_left_eq_self (fun y => K₁ y * ρ (x-y))
          (volume : Measure Item14.X) x
        simpa only [sub_sub_cancel] using h.symm
  have hfar : (∫ y : Item14.X, r86DensityL1 v y * r77PhysicalContinuous r86SmoothKernel (x-y)) =
      ∫ y, K₂ (x-y) * ρ y := by
    apply integral_congr_ae
    filter_upwards [r86_densityL1_realizes v] with y hy
    rw [hy,r86_smoothKernel_realizes,mul_comm]
  have hn : Integrable (fun y => K₁ (x-y) * ρ y) := by
    let hsub := (volume : Measure Item14.X).measurePreserving_sub_left x
    have hi := hsub.integrable_comp_of_integrable (r86_row_integrable r86NearKernel ρ x)
    refine hi.congr ?_
    filter_upwards [hsub.quasiMeasurePreserving.ae_eq_comp r86_nearKernel_ae] with y hy
    change r86NearKernel (x-y) = K₁ (x-y) at hy
    change r86NearKernel (x-y) * ρ (x-(x-y)) = _
    rw [sub_sub_cancel,hy]
  have hf : Integrable (fun y => K₂ (x-y) * ρ y) := by
    refine (r86_row_integrable (r86DensityL1 v) (r77PhysicalContinuous r86SmoothKernel) x).congr ?_
    filter_upwards [r86_densityL1_realizes v] with y hy
    rw [hy,r86_smoothKernel_realizes,mul_comm]
  rw [r86Potential,map_add,BoundedContinuousFunction.add_apply,
    r84_convolution_realizes,r84_convolution_realizes,hnear,hfar,← integral_add hn hf]
  unfold HBL.RegularRadiation.potential
  apply integral_congr_ae
  filter_upwards with y
  change K₁ (x-y) * ρ y + K₂ (x-y) * ρ y = _
  rw [← add_mul, ← r86_density_realizes v y]
  unfold K₁ K₂ HBL.RegularRadiation.kernel
  rw [← Complex.ofReal_add,r78_kernel_split]
  rfl

/-- The genuine three-dimensional focusing Hartree nonlinearity in H². -/
def r86Hartree (v : H2) : H2 := hartreeKappa • r86Product (r86Potential v) (r86Cube v)

theorem r86_hartree_realizes (v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r86Hartree v) x = Item14.hartree (r77PhysicalContinuous v) x := by
  rw [r86Hartree,r77PhysicalContinuous.map_smul_of_tower,BoundedContinuousFunction.smul_apply,r86_product_realizes,
    r86_potential_realizes,r86_cube_realizes,← r78_hartree_formula]
  simp only [HBL.RegularRadiation.hartreeNonlinearity,Complex.real_smul]
  ring

#print axioms r86_hartree_realizes
end HBL.V7.Item50
end

/-! Bounded-ball estimates for the actual seventh-order Hartree map and its
specialization of the R75 local Duhamel flow. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HBL.V7.Item50
open HBL.Modulation.AffineTail (hartreeKappa)

private structure R87BallEstimates {E : Type*} [NormedAddCommGroup E] (f : H2 → E) where
  normBound : ℝ≥0 → ℝ≥0
  lipBound : ℝ≥0 → ℝ≥0
  norm_le : ∀ (r : ℝ≥0) (v : H2), v ∈ closedBall (0:H2) r → ‖f v‖ ≤ normBound r
  lipschitzOn : ∀ (r : ℝ≥0), LipschitzOnWith (lipBound r) f (closedBall (0:H2) r)

private def r87Id : R87BallEstimates (id : H2 → H2) where
  normBound := id
  lipBound := fun _ => 1
  norm_le := fun r v hv => by simpa only [id_eq,mem_closedBall,dist_zero_right] using hv
  lipschitzOn := fun _ => LipschitzOnWith.of_dist_le_mul fun x _ y _ => by simp

private def r87Linear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {f : H2 → E}
    (A : E →L[ℝ] F) (M : R87BallEstimates f) : R87BallEstimates (fun v => A (f v)) where
  normBound := fun r => ‖A‖₊ * M.normBound r
  lipBound := fun r => ‖A‖₊ * M.lipBound r
  norm_le := fun r v hv => by
    change ‖A (f v)‖ ≤ ‖A‖ * (M.normBound r : ℝ)
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (M.norm_le r v hv) (norm_nonneg _))
  lipschitzOn := fun r => LipschitzOnWith.of_dist_le_mul fun v hv w hw => by
    rw [dist_eq_norm,← map_sub]
    have h := (M.lipschitzOn r).dist_le_mul v hv w hw
    rw [dist_eq_norm] at h
    calc
      _ ≤ ‖A‖ * ‖f v-f w‖ := A.le_opNorm _
      _ ≤ ‖A‖ * ((M.lipBound r : ℝ) * dist v w) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by rw [NNReal.coe_mul,coe_nnnorm,mul_assoc]

private def r87Add {E : Type*} [NormedAddCommGroup E] {f g : H2 → E}
    (M : R87BallEstimates f) (N : R87BallEstimates g) : R87BallEstimates (fun v => f v+g v) where
  normBound := fun r => M.normBound r + N.normBound r
  lipBound := fun r => M.lipBound r + N.lipBound r
  norm_le := fun r v hv =>
    (norm_add_le _ _).trans (add_le_add (M.norm_le r v hv) (N.norm_le r v hv))
  lipschitzOn := fun r => LipschitzOnWith.of_dist_le_mul fun v hv w hw => by
    rw [dist_eq_norm,add_sub_add_comm]
    have h₁ := (M.lipschitzOn r).dist_le_mul v hv w hw
    have h₂ := (N.lipschitzOn r).dist_le_mul v hv w hw
    rw [dist_eq_norm] at h₁ h₂
    calc
      _ ≤ ‖f v-f w‖ + ‖g v-g w‖ := norm_add_le _ _
      _ ≤ (M.lipBound r : ℝ) * dist v w + (N.lipBound r : ℝ) * dist v w := add_le_add h₁ h₂
      _ = _ := by rw [NNReal.coe_add,add_mul]

private def r87Bilinear {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {f : H2 → E} {g : H2 → F} (B : E →L[ℝ] F →L[ℝ] G)
    (M : R87BallEstimates f) (N : R87BallEstimates g) : R87BallEstimates (fun v => B (f v) (g v)) where
  normBound := fun r => ‖B‖₊ * M.normBound r * N.normBound r
  lipBound := fun r => ‖B‖₊ * (M.lipBound r * N.normBound r + M.normBound r * N.lipBound r)
  norm_le := fun r v hv => by
    change ‖B (f v) (g v)‖ ≤ ‖B‖ * (M.normBound r : ℝ) * (N.normBound r : ℝ)
    exact (B.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (M.norm_le r v hv) (norm_nonneg B))
        (N.norm_le r v hv) (norm_nonneg _) (by positivity))
  lipschitzOn := fun r => LipschitzOnWith.of_dist_le_mul fun v hv w hw => by
    have he : B (f v) (g v) - B (f w) (g w) =
        B (f v-f w) (g v) + B (f w) (g v-g w) := by
      simp only [map_sub,sub_apply]
      abel
    rw [dist_eq_norm,he]
    have h₁ := (M.lipschitzOn r).dist_le_mul v hv w hw
    have h₂ := (N.lipschitzOn r).dist_le_mul v hv w hw
    rw [dist_eq_norm] at h₁ h₂
    have h₃ := M.norm_le r w hw
    have h₄ := N.norm_le r v hv
    calc
      _ ≤ ‖B (f v-f w) (g v)‖ + ‖B (f w) (g v-g w)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖f v-f w‖ * ‖g v‖ + ‖B‖ * ‖f w‖ * ‖g v-g w‖ :=
        add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
      _ ≤ ‖B‖ * ((M.lipBound r : ℝ) * dist v w) * N.normBound r +
          ‖B‖ * M.normBound r * ((N.lipBound r : ℝ) * dist v w) := by
        gcongr
      _ = _ := by push_cast; ring

private def r87HartreeRhs (v : H2) : H2 := Complex.I • r86Hartree v

private def r87_hartree_bounds : R87BallEstimates r87HartreeRhs := by
  let square := r87Bilinear r86Product r87Id (r87Linear r85ConjugateCLM r87Id)
  let density := r87Bilinear r86Product square square
  let cube := r87Bilinear r86Product square r87Id
  let physical := r87Linear (r86PhysicalL2CLM.restrictScalars ℝ) square
  let densityL1 := r87Bilinear (r86L1Product.bilinearRestrictScalars ℝ) physical physical
  let near := r87Linear ((r84ConvolutionCLM r86NearKernel).restrictScalars ℝ) density
  let farOperator := (ContinuousLinearMap.apply ℂ H2 r86SmoothKernel).comp r84ConvolutionCLM
  let far := r87Linear (farOperator.restrictScalars ℝ) densityL1
  let pot := r87Add near far
  let n := r87Bilinear r86Product pot cube
  exact r87Linear (Complex.I • (hartreeKappa • ContinuousLinearMap.id ℝ H2)) n

private theorem r87_hartree_continuous : Continuous r87HartreeRhs := by
  apply continuous_iff_continuousAt.mpr
  intro v
  let R : ℝ≥0 := ‖v‖₊ + 1
  have hv : v ∈ ball (0:H2) R := by
    rw [mem_ball,dist_zero_right]
    change ‖v‖ < ‖v‖ + 1
    linarith
  exact (r87_hartree_bounds.lipschitzOn R).continuousOn.continuousAt (closedBall_mem_nhds_of_mem hv)

/-- The original Hartree equation has a local mild solution from every H² datum,
using the actual Fourier free group and Cartesian nonlinearity in its Duhamel formula. -/
theorem r87_local_hartree (v : H2) :
    ∃ d : ℝ, 0 < d ∧ ∃ u : ℝ → H2,
      ContinuousOn u (Icc (-d) d) ∧ u 0 = v ∧ ∀ t ∈ Icc (-d) d,
        u t = r74Free t v + ∫ s in (0:ℝ)..t, r74Free (t-s) (Complex.I • r86Hartree (u s)) := by
  let r : ℝ≥0 := ‖v‖₊
  let R : ℝ≥0 := r+1
  let L := r87_hartree_bounds.normBound R
  let K := r87_hartree_bounds.lipBound R
  let d := ((L:ℝ)+1)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hsize : (L:ℝ)*d ≤ (R:ℝ)-(r:ℝ) := by
    have hR : (R:ℝ)-(r:ℝ) = 1 := by simp [R]
    rw [hR,show d = ((L:ℝ)+1)⁻¹ from rfl,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)
  have hv : v ∈ closedBall (0:H2) r := by simp [r,mem_closedBall,dist_zero_right]
  exact ⟨d,hd,r75_local_duhamel r87HartreeRhs r87_hartree_continuous R r L K d hd hsize
    (r87_hartree_bounds.lipschitzOn R) (r87_hartree_bounds.norm_le R) v hv⟩

#print axioms r87_local_hartree
end HBL.V7.Item50
end

/-! Differentiating the physical interaction-picture trajectory in L².
The derivative contains the distributional Laplacian and the same actual
Hartree nonlinearity that appears in the mild equation. -/
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped ENNReal Topology BoundedContinuousFunction
namespace HBL.V7.Item50

private theorem r88_free_path_deriv (b : ℝ → H2) (t : ℝ) (z : H2) (hb : HasDerivAt b z t) :
    HasDerivAt (fun s => r86PhysicalL2CLM (r74Free s (b s)))
      (Complex.I • r76LaplacianL2 (r74Free t (b t)) + r86PhysicalL2CLM (r74Free t z)) t := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hfree := (r76_free_hasDerivAt t (b t)).tendsto_slope_zero
  simp_rw [← r86_physicalL2CLM_eq] at hfree
  have htime : Tendsto (fun h : ℝ => t+h) (𝓝[≠] 0) (𝓝 t) := by
    have hh : Tendsto (id : ℝ → ℝ) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hconst : Tendsto (fun _ : ℝ => t) (𝓝[≠] 0) (𝓝 t) := tendsto_const_nhds
    simpa only [id_eq,add_zero] using hconst.add hh
  have hpair : Tendsto (fun h : ℝ => (t+h,h⁻¹ • (b (t+h)-b t))) (𝓝[≠] 0) (𝓝 (t,z)) :=
    htime.prodMk_nhds hb.tendsto_slope_zero
  have hstate := (r86PhysicalL2CLM.continuous.tendsto (r74Free t z)).comp
    ((r75_free_joint.tendsto (t,z)).comp hpair)
  have hlim := hfree.add hstate
  apply hlim.congr'
  filter_upwards with h
  let A := r86PhysicalL2CLM.restrictScalars ℝ
  let G := (r74FreeLinear (t+h)).restrictScalars ℝ
  change h⁻¹ • (A (G (b t))-A (r74Free t (b t))) + A (G (h⁻¹ • (b (t+h)-b t))) =
    h⁻¹ • (A (G (b (t+h)))-A (r74Free t (b t)))
  rw [G.map_smul,A.map_smul,G.map_sub,A.map_sub,← smul_add]
  congr 1
  rw [add_comm,sub_add_sub_cancel]

theorem r88_interaction_hartree_deriv (b : ℝ → H2) (t : ℝ)
    (hb : HasDerivAt b (r75Interaction r87HartreeRhs t (b t)) t) :
    HasDerivAt (fun s => r76PhysicalL2 (r74Free s (b s)))
      (Complex.I • (r76LaplacianL2 (r74Free t (b t)) +
        r76PhysicalL2 (r86Hartree (r74Free t (b t))))) t := by
  have h := r88_free_path_deriv b t (r75Interaction r87HartreeRhs t (b t)) hb
  have hid : r74Free t (r75Interaction r87HartreeRhs t (b t)) = r87HartreeRhs (r74Free t (b t)) := by
    rw [r75Interaction,← r74_free_add_time,add_neg_cancel,r74_free_zero]
  rw [hid,r87HartreeRhs,map_smul,← smul_add] at h
  simpa only [r86_physicalL2CLM_eq] using h

theorem r88_physical_hartreeL2_ae (v : H2) :
    (r76PhysicalL2 (r86Hartree v) : Item14.X → ℂ) =ᵐ[volume]
      Item14.hartree (r77PhysicalContinuous v) := by
  have h := (r77_physicalContinuous_ae (r86Hartree v)).symm
  filter_upwards [h] with x hx
  rw [hx,r86_hartree_realizes]

#print axioms r88_interaction_hartree_deriv
#print axioms r88_physical_hartreeL2_ae
end HBL.V7.Item50
end

/-! A local mild Hartree solution has a C¹ physical L² trajectory and solves
the strong equation there. The same mild trajectory is used throughout. -/
noncomputable section
open MeasureTheory Set Filter FourierTransform TemperedDistribution
open scoped ENNReal Topology SchwartzMap
namespace HBL.V7.Item50

private theorem r89_laplacian_continuous : Continuous r76LaplacianL2 := by
  let m := r76_laplacianWeight_top.toLp r76LaplacianWeight
  let L : H2 →L[ℂ] H2 := (fourierInvCLM ℂ H2).comp
    ((ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure Item14.X) ∞ 2 2 m)
  have he (v : H2) : L v = r76LaplacianL2 v := by
    change 𝓕⁻ ((ContinuousLinearMap.lsmul ℂ ℂ).holder 2 m v) = 𝓕⁻ (m • v : H2)
    rfl
  simpa only [show (L : H2 → H2) = r76LaplacianL2 from funext he] using L.continuous

private def r89TimeDerivative (v : H2) : H2 :=
  Complex.I • (r76LaplacianL2 v + r76PhysicalL2 (r86Hartree v))

private theorem r89_timeDerivative_continuous : Continuous r89TimeDerivative := by
  have hN : Continuous r86Hartree := by
    have h : Continuous (fun v => (-Complex.I) • r87HartreeRhs v) := by
      change Continuous ((-Complex.I) • r87HartreeRhs)
      exact r87_hartree_continuous.const_smul (-Complex.I)
    simpa only [r87HartreeRhs,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] using h
  have hp : Continuous r76PhysicalL2 := by
    simpa only [show (r86PhysicalL2CLM : H2 → H2) = r76PhysicalL2 from funext r86_physicalL2CLM_eq]
      using r86PhysicalL2CLM.continuous
  change Continuous (Complex.I • (r76LaplacianL2 + r76PhysicalL2 ∘ r86Hartree))
  exact (r89_laplacian_continuous.add (hp.comp hN)).const_smul Complex.I

private theorem r89_unframe_integral (u : ℝ → H2) (v : H2) (t : ℝ)
    (hi : IntervalIntegrable (fun s => r74Free (t-s) (r87HartreeRhs (u s))) volume 0 t)
    (hu : u t = r74Free t v + ∫ s in (0:ℝ)..t, r74Free (t-s) (r87HartreeRhs (u s))) :
    r74Free (-t) (u t) = v + ∫ s in (0:ℝ)..t, r74Free (-s) (r87HartreeRhs (u s)) := by
  let L := r74FreeLinear (-t)
  rw [hu,r74_free_linear_add,← r74_free_add_time,neg_add_cancel,r74_free_zero]
  change v + L (∫ s in (0:ℝ)..t, r74Free (t-s) (r87HartreeRhs (u s))) = _
  rw [← L.intervalIntegral_comp_comm hi]
  apply congrArg (v + ·)
  apply intervalIntegral.integral_congr
  intro s _
  change r74Free (-t) (r74Free (t-s) (r87HartreeRhs (u s))) = r74Free (-s) (r87HartreeRhs (u s))
  rw [← r74_free_add_time,show -t+(t-s) = -s by ring]

set_option maxHeartbeats 2000000 in
private theorem r89_interaction_of_mild (d : ℝ) (hd : 0 < d) (v : H2) (u : ℝ → H2)
    (huc : ContinuousOn u (Icc (-d) d))
    (hu : ∀ t ∈ Icc (-d) d,
      u t = r74Free t v + ∫ s in (0:ℝ)..t, r74Free (t-s) (r87HartreeRhs (u s))) :
    ∀ t ∈ Ioo (-d) d,
      HasDerivAt (fun s => r74Free (-s) (u s))
        (r75Interaction r87HartreeRhs t (r74Free (-t) (u t))) t := by
  let I := Icc (-d) d
  let J := Ioo (-d) d
  let b : ℝ → H2 := fun t => r74Free (-t) (u t)
  let f : ℝ → H2 := fun t => r74Free (-t) (r87HartreeRhs (u t))
  have hzero : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hd.le,hd.le⟩
  have hRc : ContinuousOn (fun t => r87HartreeRhs (u t)) I :=
    r87_hartree_continuous.comp_continuousOn huc
  have hp : ContinuousOn (fun t : ℝ => (-t,r87HartreeRhs (u t))) I :=
    continuous_neg.continuousOn.prodMk hRc
  have hfc := r75_free_joint.comp_continuousOn
    (f := fun t : ℝ => (-t,r87HartreeRhs (u t))) hp
  change ContinuousOn f I at hfc
  have hb (t) (ht : t ∈ I) : b t = v+∫ s in (0:ℝ)..t, f s := by
    have hp' : ContinuousOn (fun s : ℝ => (t-s,r87HartreeRhs (u s))) I :=
      (continuous_const.sub continuous_id).continuousOn.prodMk hRc
    have hconv := r75_free_joint.comp_continuousOn
      (f := fun s : ℝ => (t-s,r87HartreeRhs (u s))) hp'
    change ContinuousOn (fun s => r74Free (t-s) (r87HartreeRhs (u s))) I at hconv
    have hi : IntervalIntegrable (fun s => r74Free (t-s) (r87HartreeRhs (u s))) volume 0 t :=
      (hconv.mono (uIcc_subset_Icc hzero ht)).intervalIntegrable
    exact r89_unframe_integral u v t hi (hu t ht)
  have hFrame (s : ℝ) : r74Free s (b s) = u s := by
    change r74Free s (r74Free (-s) (u s)) = _
    rw [← r74_free_add_time,add_neg_cancel,r74_free_zero]
  intro t ht
  have htc : t ∈ I := ⟨ht.1.le,ht.2.le⟩
  have hI : I ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hi : IntervalIntegrable f volume 0 t :=
    (hfc.mono (uIcc_subset_Icc hzero htc)).intervalIntegrable
  have hm : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hfc.mono Ioo_subset_Icc_self) t ht
  have hdI := intervalIntegral.integral_hasDerivAt_right hi hm ((hfc t htc).continuousAt hI)
  have ht' : HasDerivAt b (f t) t := by
    apply (hdI.const_add v).congr_of_eventuallyEq
    filter_upwards [hI] with s hs
    exact hb s hs
  have hsource : r75Interaction r87HartreeRhs t (b t) = f t := by
    unfold r75Interaction
    rw [hFrame]
  change HasDerivAt b (r75Interaction r87HartreeRhs t (b t)) t
  rw [hsource]
  exact ht'

theorem r89_strong_of_mild (d : ℝ) (hd : 0 < d) (v : H2) (u : ℝ → H2)
    (huc : ContinuousOn u (Icc (-d) d))
    (hu : ∀ t ∈ Icc (-d) d,
      u t = r74Free t v + ∫ s in (0:ℝ)..t, r74Free (t-s) (r87HartreeRhs (u s))) :
    ∀ t ∈ Ioo (-d) d,
      HasDerivAt (fun s => r76PhysicalL2 (u s)) (r89TimeDerivative (u t)) t := by
  let b : ℝ → H2 := fun t => r74Free (-t) (u t)
  have hFrame (s : ℝ) : r74Free s (b s) = u s := by
    change r74Free s (r74Free (-s) (u s)) = _
    rw [← r74_free_add_time,add_neg_cancel,r74_free_zero]
  intro t ht
  have hderiv : HasDerivAt b (r75Interaction r87HartreeRhs t (b t)) t :=
    r89_interaction_of_mild d hd v u huc hu t ht
  simpa only [hFrame,r89TimeDerivative] using r88_interaction_hartree_deriv b t hderiv

theorem r89_local_hartree_strong (v : H2) :
    ∃ d : ℝ, 0 < d ∧ ∃ u : ℝ → H2,
      u 0 = v ∧ ContinuousOn u (Icc (-d) d) ∧
      (∀ t ∈ Icc (-d) d,
        u t = r74Free t v + ∫ s in (0:ℝ)..t, r74Free (t-s) (r87HartreeRhs (u s))) ∧
      ContDiffOn ℝ 1 (fun t => r76PhysicalL2 (u t)) (Ioo (-d) d) ∧
      (∀ t ∈ Ioo (-d) d,
        HasDerivAt (fun s => r76PhysicalL2 (u s)) (r89TimeDerivative (u t)) t ∧
        Complex.I • r89TimeDerivative (u t) + r76LaplacianL2 (u t) + r76PhysicalL2 (r86Hartree (u t)) = 0) := by
  obtain ⟨d,hd,u,huc,hu0,hu⟩ := r87_local_hartree v
  let J := Ioo (-d) d
  have hderiv := r89_strong_of_mild d hd v u huc hu
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Ioo (-d) d
  have hdc : ContinuousOn (fun t => r89TimeDerivative (u t)) J :=
    r89_timeDerivative_continuous.comp_continuousOn (huc.mono Ioo_subset_Icc_self)
  refine ⟨d,hd,u,hu0,huc,hu,?_,?_⟩
  · apply (contDiffOn_one_iff_derivWithin hJ).mpr
    refine ⟨(fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt),hdc.congr ?_⟩
    intro t ht
    exact (hderiv t ht).hasDerivWithinAt.derivWithin (hJ t ht)
  · intro t ht
    refine ⟨hderiv t ht,?_⟩
    rw [r89TimeDerivative,smul_smul,Complex.I_mul_I,neg_one_smul]
    abel

#print axioms r89_local_hartree_strong
end HBL.V7.Item50
end

/-! Rotation covariance of the exact Fourier free group and Cartesian nonlinearity. -/
noncomputable section
open MeasureTheory FourierTransform HBL.Modulation
open scoped BoundedContinuousFunction ENNReal
namespace HBL.V7.Item50

private def r90Rotation (U : Item14.X ≃ₗᵢ[ℝ] Item14.X) : H2 →L[ℂ] H2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ U U.measurePreserving).toContinuousLinearMap

private theorem r90_rotation_ae (U : Item14.X ≃ₗᵢ[ℝ] Item14.X) (v : H2) :
    ∀ᵐ x ∂(volume : Measure Item14.X), r90Rotation U v x = v (U x) :=
  Lp.coeFn_compMeasurePreserving v U.measurePreserving

private theorem r90_rotation_norm (U : Item14.X ≃ₗᵢ[ℝ] Item14.X) (v : H2) :
    ‖r90Rotation U v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v U.measurePreserving

private theorem r90_rotation_realizes (U : Item14.X ≃ₗᵢ[ℝ] Item14.X) (v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r90Rotation U v) x = r77PhysicalContinuous v (U x) := by
  let f : Item14.X → ℂ := r77FrequencyL1 v
  have hrot := U.measurePreserving.quasiMeasurePreserving.ae_eq_comp (r80_frequency_ae v)
  have hf : (r77FrequencyL1 (r90Rotation U v) : Item14.X → ℂ) =ᵐ[volume] f ∘ U := by
    filter_upwards [r80_frequency_ae (r90Rotation U v), r90_rotation_ae U v, hrot]
      with ξ h₁ h₂ h₃
    change f (U ξ) = r76BesselWeight (U ξ) * v (U ξ) at h₃
    change _ = f (U ξ)
    rw [h₁,h₂,h₃]
    simp only [r76BesselWeight,U.norm_map]
  simp only [r77PhysicalContinuous,ContinuousLinearMap.comp_apply,
    Real.Lp.fourierTransformInvCLM_apply,Real.Lp.fourierTransformInv_apply]
  rw [Real.fourierInv_congr_ae hf x]
  exact Real.fourierInv_comp_linearIsometry U f x

private theorem r90_rotation_free (U : Item14.X ≃ₗᵢ[ℝ] Item14.X) (t : ℝ) (v : H2) :
    r90Rotation U (r74Free t v) = r74Free t (r90Rotation U v) := by
  apply Lp.ext
  have hrot := U.measurePreserving.quasiMeasurePreserving.ae_eq_comp (r74_free_ae t v)
  filter_upwards [r90_rotation_ae U (r74Free t v),r74_free_ae t (r90Rotation U v),
    r90_rotation_ae U v,hrot] with ξ h₁ h₂ h₃ h₄
  change r74Free t v (U ξ) = r74Phase t (U ξ) * v (U ξ) at h₄
  rw [h₁,h₂,h₃,h₄]
  simp only [r74Phase,r74Frequency,U.norm_map]

private theorem r90_hartree_comp_equiv (U : Item14.X ≃ₗᵢ[ℝ] Item14.X) (v : Item14.Field)
    (x : Item14.X) : Item14.hartree (v ∘ U) x = Item14.hartree v (U x) := by
  have hrow (y : Item14.X) : Item14.densityRow (v ∘ U) x y = Item14.densityRow v (U x) (U y) := by
    simp only [Item14.densityRow,Function.comp_apply,← U.map_sub,
      HBL.Modulation.Monopole.physicalHartreeKernel,U.norm_map]
  unfold Item14.hartree
  simp_rw [hrow]
  rw [show (∫ y : Item14.X, Item14.densityRow v (U x) (U y)) =
      ∫ y : Item14.X, Item14.densityRow v (U x) y from
    U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding _]; rfl

private theorem r90_rotation_hartree (U : Item14.X ≃ₗᵢ[ℝ] Item14.X) (v : H2) :
    r90Rotation U (r86Hartree v) = r86Hartree (r90Rotation U v) := by
  apply r80_physical_injective
  ext x
  have hre : (r77PhysicalContinuous (r90Rotation U v) : Item14.Field) =
      (r77PhysicalContinuous v : Item14.Field) ∘ U :=
    funext (r90_rotation_realizes U v)
  rw [r90_rotation_realizes,r86_hartree_realizes,r86_hartree_realizes,hre,r90_hartree_comp_equiv]

private theorem r90_rotation_interaction (U : Item14.X ≃ₗᵢ[ℝ] Item14.X) (t : ℝ) (v : H2) :
    r90Rotation U (r75Interaction r87HartreeRhs t v) =
      r75Interaction r87HartreeRhs t (r90Rotation U v) := by
  simp only [r75Interaction,r87HartreeRhs,r90_rotation_free,map_smul,r90_rotation_hartree]

#print axioms r90_rotation_realizes
#print axioms r90_rotation_interaction
end HBL.V7.Item50
end

/-! The physical symmetry is preserved by the unique interaction-coordinate trajectory. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HBL.V7.Item50

def r91IsRadial (v : H2) : Prop :=
  ∀ (U : Item14.X ≃ₗᵢ[ℝ] Item14.X) (x : Item14.X),
    r77PhysicalContinuous v (U x) = r77PhysicalContinuous v x

set_option maxHeartbeats 2000000 in
theorem r91_radial_of_mild (d : ℝ) (hd : 0 < d) (v : H2) (u : ℝ → H2)
    (hv : r91IsRadial v) (hu0 : u 0 = v) (huc : ContinuousOn u (Icc (-d) d))
    (hu : ∀ t ∈ Icc (-d) d,
      u t = r74Free t v + ∫ s in (0:ℝ)..t, r74Free (t-s) (r87HartreeRhs (u s))) :
    ∀ t ∈ Icc (-d) d, r91IsRadial (u t) := by
  let I := Icc (-d) d
  let J := Ioo (-d) d
  let b : ℝ → H2 := fun t => r74Free (-t) (u t)
  have hb0 : b 0 = v := by simp only [b,neg_zero,r74_free_zero,hu0]
  have hf (s : ℝ) : r74Free s (b s) = u s := by
    change r74Free s (r74Free (-s) (u s)) = u s
    rw [← r74_free_add_time,add_neg_cancel,r74_free_zero]
  have hc : ContinuousOn b I := by
    have hp : ContinuousOn (fun t : ℝ => (-t,u t)) I :=
      continuous_neg.continuousOn.prodMk huc
    exact r75_free_joint.comp_continuousOn (f := fun t : ℝ => (-t,u t)) hp
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact I).exists_bound_of_continuousOn hc
  let R : ℝ≥0 := C.toNNReal
  have hR (s : ℝ) (hs : s ∈ I) : ‖b s‖ ≤ (R:ℝ) :=
    (hC s hs).trans (Real.le_coe_toNNReal C)
  have hder : ∀ s ∈ J, HasDerivAt b (r75Interaction r87HartreeRhs s (b s)) s :=
    r89_interaction_of_mild d hd v u huc hu
  have hL (s : ℝ) : LipschitzOnWith (r87_hartree_bounds.lipBound R)
      (r75Interaction r87HartreeRhs s) (closedBall (0:H2) R) :=
    r75_interaction_lip r87HartreeRhs R _ (r87_hartree_bounds.lipschitzOn R) s
  have hzero : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hd,hd⟩
  intro t ht U x
  let g : ℝ → H2 := fun s => r90Rotation U (b s)
  have hvrot : r90Rotation U v = v := by
    apply r80_physical_injective
    ext y
    rw [r90_rotation_realizes]
    exact hv U y
  have hrot : ∀ s ∈ J, HasDerivAt g (r75Interaction r87HartreeRhs s (g s)) s := by
    intro s hs
    let L := (r90Rotation U).restrictScalars ℝ
    have h := L.hasFDerivAt.comp_hasDerivAt s (hder s hs)
    change HasDerivAt g (r90Rotation U (r75Interaction r87HartreeRhs s (b s))) s at h
    rw [r90_rotation_interaction] at h
    exact h
  have hCrot : ContinuousOn g I := (r90Rotation U).continuous.comp_continuousOn hc
  have hin (s : ℝ) (hs : s ∈ J) : b s ∈ closedBall (0:H2) R := by
    rw [mem_closedBall,dist_zero_right]
    exact hR s (Ioo_subset_Icc_self hs)
  have hinrot (s : ℝ) (hs : s ∈ J) : g s ∈ closedBall (0:H2) R := by
    rw [mem_closedBall,dist_zero_right]
    change ‖r90Rotation U (b s)‖ ≤ (R:ℝ)
    rw [r90_rotation_norm]
    exact hR s (Ioo_subset_Icc_self hs)
  have heq0 : b 0 = g 0 := by
    change b 0 = r90Rotation U (b 0)
    rw [hb0,hvrot]
  have heq : EqOn b g I := ODE_solution_unique_of_mem_Icc
    (fun s _ => hL s) hzero hc hder hin hCrot hrot hinrot heq0
  have huRot : r90Rotation U (u t) = u t := by
    rw [← hf t, r90_rotation_free]
    exact congrArg (r74Free t) (heq ht).symm
  rw [← r90_rotation_realizes U (u t) x,huRot]

theorem r91_local_radial_hartree_strong (v : H2) (hv : r91IsRadial v) :
    ∃ d : ℝ, 0 < d ∧ ∃ u : ℝ → H2,
      u 0 = v ∧ ContinuousOn u (Icc (-d) d) ∧
      (∀ t ∈ Icc (-d) d, r91IsRadial (u t)) ∧
      (∀ t ∈ Icc (-d) d,
        u t = r74Free t v + ∫ s in (0:ℝ)..t, r74Free (t-s) (r87HartreeRhs (u s))) ∧
      ContDiffOn ℝ 1 (fun t => r76PhysicalL2 (u t)) (Ioo (-d) d) ∧
      (∀ t ∈ Ioo (-d) d,
        HasDerivAt (fun s => r76PhysicalL2 (u s)) (r89TimeDerivative (u t)) t ∧
        Complex.I • r89TimeDerivative (u t) + r76LaplacianL2 (u t) + r76PhysicalL2 (r86Hartree (u t)) = 0) := by
  obtain ⟨d,hd,u,hu0,huc,hu,hud,he⟩ := r89_local_hartree_strong v
  exact ⟨d,hd,u,hu0,huc,r91_radial_of_mild d hd v u hv hu0 huc hu,hu,hud,he⟩

#print axioms r91_local_radial_hartree_strong
end HBL.V7.Item50
end

/-! The first real correction is the already constructed monopole profile,
with the physical origin value and the tail bound needed for calibration. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole

def r92A : ℝ → ℝ := Function.update monopoleRadialProfile 0 monopoleRadialOriginValue

theorem r92_A_eq {r : ℝ} (hr : r ≠ 0) : r92A r = monopoleRadialProfile r :=
  Function.update_of_ne hr _ _

private theorem r92_A_eventuallyEq {r : ℝ} (hr : 0 < r) :
    r92A =ᶠ[𝓝 r] monopoleRadialProfile := by
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact r92_A_eq (ne_of_gt hy)

theorem r92_A_measurable : Measurable r92A := by
  have hm : Measurable monopoleRadialProfile := monopoleProfile_continuous.measurable.div measurable_id
  have he : r92A = fun r => if r ∈ ({0} : Set ℝ) then monopoleRadialOriginValue else
      monopoleRadialProfile r := by
    funext r
    simp only [r92A,Function.update_apply,mem_singleton_iff]
  rw [he]
  exact measurable_const.ite (measurableSet_singleton 0) hm

theorem r92_A_continuousOn : ContinuousOn r92A (Ici (0:ℝ)) := by
  rw [r92A,continuousOn_update_iff,Ici_sdiff_left]
  refine ⟨?_,fun _ => ?_⟩
  · intro r hr
    exact (monopoleRadialProfile_hasDerivAt (show 0 < r from hr)).continuousAt.continuousWithinAt
  · apply (monopoleInnerRadialProfile_tendsto_origin (R := 1) zero_lt_one).congr'
    have hn : Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hn] with r hr
    have hr1 : r < 1 := hr
    have h := monopoleInnerProfile_eq_remainder_of_le (R := 1) zero_lt_one hr1.le hr1.le
    unfold monopoleInnerRadialProfile monopoleRadialProfile
    rw [h,monopoleProfile,monopoleLogModel_zero_of_le_one r hr1.le,model_zero_of_le_one r hr1.le,
      mul_zero,zero_add]
    simp only [zero_add]

theorem r92_A_equation (r : ℝ) (hr : 0 < r) :
    hPlusApply (fun y => y * r92A y) r = r * bubble r ^ 3 := by
  have he : (fun y => y * r92A y) = monopoleProfile := by
    funext y
    by_cases hy : y = 0
    · simp [hy,monopoleProfile_zero]
    · rw [r92_A_eq hy,monopoleRadialProfile]; field_simp
  rw [he]
  exact monopoleProfile_hPlus_equation hr

theorem r92_A_bound (r : ℝ) (hr : 0 < r) : |r92A r| ≤ monopoleRadialBoundConstant := by
  rw [r92_A_eq hr.ne']
  exact monopoleRadialProfile_abs_le hr

theorem r92_A_dilation_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ r > 0, |dilationGenerator r92A r| ≤ K := by
  obtain ⟨K,hK,hb⟩ := monopoleRadialProfile_dilation_bounded
  refine ⟨K,hK,fun r hr => ?_⟩
  have he := (r92_A_eventuallyEq hr).deriv_eq
  unfold dilationGenerator at *
  rw [r92_A_eq hr.ne',he]
  exact hb r hr

theorem r92_A_far_value (r : ℝ) (hr : 2 < r) :
    |r92A r - (-(Real.pi/8) + (Real.log r + monopoleTailConstant)/r)| ≤
      monopoleSourceDecayConstant / r^2 := by
  rw [r92_A_eq (by linarith : r ≠ 0),← monopoleAffineSlope_eq_neg_pi_div_eight]
  exact monopoleRadialProfile_sub_asymptotic_abs_le hr

theorem r92_A_calibration_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ r > 0, |r92A r - (-(Real.pi/8))| ≤ K / Real.sqrt (1+r) := by
  let C := monopoleSourceDecayConstant
  let M := monopoleRadialBoundConstant
  let c := monopoleTailConstant
  let aInf := -(Real.pi / 8)
  let K := 4 + 2*|c| + 2*C + 2*(M+|aInf|)
  have hC : 0 ≤ C := monopoleSourceDecayConstant_nonneg
  have hM : 0 < M := monopoleRadialBoundConstant_pos
  refine ⟨K,by dsimp [K]; positivity,fun r hr => ?_⟩
  have hs : 0 < Real.sqrt (1+r) := Real.sqrt_pos.2 (by positivity)
  apply (le_div_iff₀ hs).2
  by_cases hb : r ≤ 2
  · have hsmall : Real.sqrt (1+r) ≤ 2 := by
      have h : Real.sqrt (1+r) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      norm_num at h
      exact h
    have habs : |r92A r-aInf| ≤ M+|aInf| :=
      by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (r92_A_bound r hr) le_rfl)
    calc
      _ ≤ (M+|aInf|)*2 := mul_le_mul habs hsmall hs.le (by positivity)
      _ ≤ K := by dsimp [K]; linarith [abs_nonneg c]
  · have hfar : 2 < r := lt_of_not_ge hb
    set q := Real.sqrt r with hq
    have hqs : q ^ 2 = r := Real.sq_sqrt hr.le
    have hq1 : 1 ≤ q := by rw [hq,Real.le_sqrt (by norm_num) hr.le]; linarith
    have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have hroot : Real.sqrt (1+r) ≤ 2*q := by
      have he : Real.sqrt (1+r) ≤ Real.sqrt (4*r) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),show Real.sqrt 4 = 2 by norm_num] at he
      exact he
    have hlog0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
    have hlog : Real.log r ≤ 2*q := by
      have hu := Real.log_le_sub_one_of_pos hqp
      have he : Real.log q = Real.log r / 2 := by rw [hq,Real.log_sqrt hr.le]
      linarith
    have hdev : |r92A r-aInf| ≤ (2*q+|c|)/r + C/r^2 := by
      calc
        _ = |(r92A r-(aInf+(Real.log r+c)/r))+(Real.log r+c)/r| := by congr 1; ring
        _ ≤ |r92A r-(aInf+(Real.log r+c)/r)| + |(Real.log r+c)/r| := abs_add_le _ _
        _ ≤ C/r^2 + (2*q+|c|)/r := by
          apply add_le_add (r92_A_far_value r hfar)
          rw [abs_div,abs_of_pos hr]
          exact div_le_div_of_nonneg_right
            ((abs_add_le _ _).trans (by rw [abs_of_nonneg hlog0]; exact add_le_add hlog le_rfl)) hr.le
        _ = _ := add_comm _ _
    have hRq : 1 ≤ r*q := by nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (sub_nonneg.mpr hq1)]
    calc
      _ ≤ ((2*q+|c|)/r + C/r^2) * (2*q) :=
        mul_le_mul hdev hroot hs.le (by positivity)
      _ = 4 + (2*|c|)/q + (2*C)/(r*q) := by
        rw [← hqs]
        field_simp [hqp.ne']; ring
      _ ≤ 4 + 2*|c| + 2*C := add_le_add
        (add_le_add le_rfl (div_le_self (by positivity) hq1))
        (div_le_self (by positivity) hRq)
      _ ≤ K := by dsimp [K]; linarith [abs_nonneg aInf]

#print axioms r92_A_continuousOn
#print axioms r92_A_equation
#print axioms r92_A_dilation_bound
#print axioms r92_A_calibration_tail
end HBL.V7.Item50
end

/-! Local stability of the genuine nonlocal potential with a quantitative
bound on sources outside the observation ball. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace HBL.V7.Item50
open HBL.RegularRadiation (kernel nearMass potential potential_bound)

private theorem r94_kernel_far (x y : Item14.X) (A L : ℝ)
    (hx : ‖x‖ ≤ A) (hy : L < ‖y‖) (hL : A < L) :
    kernel (x-y) ≤ ((L-A)^2)⁻¹ := by
  have ht : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x-y)
  have hdist : L-A ≤ ‖x-y‖ := by linarith
  unfold kernel
  have hpos : 0 < ‖x-y‖ := (sub_pos.mpr hL).trans_le hdist
  exact (inv_le_inv₀ (pow_pos hpos 2) (pow_pos (sub_pos.mpr hL) 2)).2
    (pow_le_pow_left₀ (sub_nonneg.mpr hL.le) hdist 2)

set_option maxHeartbeats 1700000 in
theorem r94_local_potential_difference (ρ σ : Item14.X → ℂ)
    (hρ : Integrable ρ) (hσ : Integrable σ)
    (M δ A L : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hL : A < L)
    (hbρ : ∀ᵐ y, ‖ρ y‖ ≤ M) (hbσ : ∀ᵐ y, ‖σ y‖ ≤ M)
    (hlocal : ∀ y ∈ closedBall (0 : Item14.X) L, ‖ρ y-σ y‖ ≤ δ)
    (x : Item14.X) (hx : ‖x‖ ≤ A) :
    ‖potential ρ x - potential σ x‖ ≤
      (nearMass + (volume : Measure Item14.X).real (closedBall 0 L))*δ +
        ((L-A)^2)⁻¹ * ((∫ y : Item14.X, ‖ρ y‖) + ∫ y : Item14.X, ‖σ y‖) := by
  let s := closedBall (0 : Item14.X) L
  let d : Item14.X → ℂ := fun y => ρ y-σ y
  let di := s.indicator d
  let de := sᶜ.indicator d
  let k := ((L-A)^2)⁻¹
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hs : MeasurableSet s := measurableSet_closedBall
  have hd : Integrable d := hρ.sub hσ
  have hi : Integrable di := hd.indicator hs
  have he : Integrable de := hd.indicator hs.compl
  have hib : ∀ᵐ y, ‖di y‖ ≤ δ := Eventually.of_forall fun y => by
    by_cases hy : y ∈ s
    · rw [show di y = d y from indicator_of_mem hy _]
      exact hlocal y hy
    · rw [show di y = 0 from indicator_of_notMem hy _,norm_zero]
      exact hδ
  have heb : ∀ᵐ y, ‖de y‖ ≤ 2*M := by
    filter_upwards [hbρ,hbσ] with y hyρ hyσ
    by_cases hy : y ∈ sᶜ
    · rw [show de y = d y from indicator_of_mem hy _]
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [show de y = 0 from indicator_of_notMem hy _,norm_zero]
      positivity
  have hpi := potential_bound di hi δ hδ hib x
  have hpe := potential_bound de he (2*M) (by positivity) heb x
  have hpρ := potential_bound ρ hρ M hM hbρ x
  have hpσ := potential_bound σ hσ M hM hbσ x
  have himass : (∫ y : Item14.X, ‖di y‖) ≤ (volume : Measure Item14.X).real s * δ := by
    have hc : Integrable (s.indicator (fun _ => δ)) := by
      apply (integrable_indicator_iff hs).2
      exact integrableOn_const (measure_closedBall_lt_top.ne)
    have h := integral_mono hi.norm hc (fun y => by
      by_cases hy : y ∈ s
      · rw [show di y = d y from indicator_of_mem hy _,indicator_of_mem hy]
        exact hlocal y hy
      · rw [show di y = 0 from indicator_of_notMem hy _,indicator_of_notMem hy,norm_zero])
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul] at h
    exact h
  have houter : ‖potential de x‖ ≤
      k * ((∫ y : Item14.X, ‖ρ y‖) + ∫ y : Item14.X, ‖σ y‖) := by
    have hmajor : Integrable (fun y : Item14.X => k * (‖ρ y‖ + ‖σ y‖)) :=
      (hρ.norm.add hσ.norm).const_mul k
    have hdom (y : Item14.X) : ‖(kernel (x-y) : ℂ) * de y‖ ≤ k*(‖ρ y‖+‖σ y‖) := by
      by_cases hy : y ∈ s
      · rw [show de y = 0 from indicator_of_notMem (not_not.mpr hy) _,mul_zero,norm_zero]
        positivity
      · have hy' : L < ‖y‖ := by simpa only [s,mem_closedBall,dist_zero_right,not_le] using hy
        rw [show de y = d y from indicator_of_mem hy _,norm_mul,Complex.norm_real,
          Real.norm_of_nonneg (by unfold kernel; positivity)]
        exact mul_le_mul (r94_kernel_far x y A L hx hy' hL) (norm_sub_le _ _)
          (norm_nonneg _) hk0
    have h := (norm_integral_le_integral_norm _).trans (integral_mono hpe.1.norm hmajor hdom)
    rw [integral_const_mul,integral_add hρ.norm hσ.norm] at h
    exact h
  have hsplit : potential ρ x - potential σ x = potential di x + potential de x := by
    unfold potential
    rw [← integral_sub hpρ.1 hpσ.1,← integral_add hpi.1 hpe.1]
    apply integral_congr_ae
    filter_upwards with y
    rw [← mul_sub,← mul_add]
    congr 1
    by_cases hy : y ∈ s
    · rw [show di y = d y from indicator_of_mem hy _,
        show de y = 0 from indicator_of_notMem (not_not.mpr hy) _,add_zero]
    · rw [show di y = 0 from indicator_of_notMem hy _,
        show de y = d y from indicator_of_mem hy _,zero_add]
  rw [hsplit]
  calc
    _ ≤ ‖potential di x‖ + ‖potential de x‖ := norm_add_le _ _
    _ ≤ (nearMass*δ + (volume : Measure Item14.X).real s*δ) +
        k*((∫ y : Item14.X, ‖ρ y‖) + ∫ y : Item14.X, ‖σ y‖) :=
      add_le_add (hpi.2.trans (add_le_add le_rfl himass)) houter
    _ = _ := by unfold s k; rw [add_mul]

#print axioms r94_local_potential_difference
end HBL.V7.Item50
end

/-! The second real correction is driven by the actual quadratic coefficient
of the Hartree Taylor expansion about the ground state. The source bound
uses the full radial Riesz row for both density coefficients. -/
noncomputable section
open Set MeasureTheory Filter
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole

private theorem r95_radial_potential_bound (f : ℝ → ℝ) (hf : Measurable f)
    (M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r)
    (hb : ∀ y > 0, |f y| ≤ M * bubble y ^ 2) :
    IntegrableOn (fun y => y * hartreeRadialLog r y * f y) (Ioi 0) ∧
      |radialHartreePotential f r| ≤ 2*Real.pi*hartreeKappa*M*radialHartreeBubbleBoundConstant := by
  have hrow := radialHartreeBubble_integrable_bound hr
  have hm : Measurable (hartreeRadialLog r) := by unfold hartreeRadialLog; fun_prop
  have hp (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      |y * hartreeRadialLog r y * f y| ≤ M * (y * hartreeRadialLog r y * bubble y ^ 2) := by
    have hlog := hartreeRadialLog_nonneg r y hr hy
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < y from hy),abs_of_nonneg hlog]
    calc
      _ ≤ y * hartreeRadialLog r y * (M * bubble y ^ 2) :=
        mul_le_mul_of_nonneg_left (hb y hy) (mul_nonneg hy.le hlog)
      _ = _ := by ring
  have hi : IntegrableOn (fun y => y * hartreeRadialLog r y * f y) (Ioi 0) := by
    apply (hrow.1.const_mul M).mono' ((measurable_id.mul hm).mul hf).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simpa only [Pi.mul_apply,id_eq,Real.norm_eq_abs] using hp y hy
  refine ⟨hi,?_⟩
  have hbound : |∫ y in Ioi (0:ℝ), y * hartreeRadialLog r y * f y| ≤
      M * (r * radialHartreeBubbleBoundConstant) := by
    apply (abs_integral_le_integral_abs).trans
    calc
      _ ≤ ∫ y in Ioi (0:ℝ), M * (y * hartreeRadialLog r y * bubble y ^ 2) := by
        apply integral_mono_ae hi.abs (hrow.1.const_mul M)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact hp y hy
      _ = M * ∫ y in Ioi (0:ℝ), y * hartreeRadialLog r y * bubble y ^ 2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hrow.2 hM
  have hc : 0 ≤ 2 * Real.pi * hartreeKappa / r := by unfold hartreeKappa; positivity
  rw [radialHartreePotential,abs_mul,abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left hbound hc).trans_eq (by field_simp)

private def r95FirstPotential (r : ℝ) : ℝ :=
  radialHartreePotential (fun y => 4*bubble y^3*r92A y) r

private def r95QuadraticPotential (r : ℝ) : ℝ :=
  radialHartreePotential (fun y => 6*bubble y^2*r92A y^2) r

def r95SecondProfileSource (r : ℝ) : ℝ :=
  r * bubble r^2 * (3*r92A r + 3*r95FirstPotential r*r92A r +
    bubble r*r95QuadraticPotential r + 9*bubble r*r92A r^2)

theorem r95_second_profile_source_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ r > 0, |r95SecondProfileSource r| ≤ D ∧
      |r95SecondProfileSource r| ≤ D/r ∧ |r95SecondProfileSource r| ≤ D*r := by
  let M := monopoleRadialBoundConstant
  let C₁ := 2*Real.pi*hartreeKappa*(4*M)*radialHartreeBubbleBoundConstant
  let C₂ := 2*Real.pi*hartreeKappa*(6*M^2)*radialHartreeBubbleBoundConstant
  let D := 1 + 3*M + 3*C₁*M + C₂ + 9*M^2
  have hM : 0 < M := monopoleRadialBoundConstant_pos
  have hκ : 0 < hartreeKappa := by unfold hartreeKappa; positivity
  have hK := radialHartreeBubbleBoundConstant_pos
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hW : ∀ x : ℝ, 0 ≤ bubble x := bubble_nonneg
  have hW1 : ∀ x : ℝ, bubble x ≤ 1 := bubble_le_one
  have hb1 (r : ℝ) (hr : 0 < r) : |r95FirstPotential r| ≤ C₁ := by
    apply (r95_radial_potential_bound _ ?_ (4*M) r (by positivity) hr ?_).2
    · exact ((measurable_const.mul (bubble_contDiff_infty.continuous.measurable.pow_const (3:ℕ))).mul
        r92_A_measurable)
    · intro y hy
      rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) (pow_nonneg (hW y) 3))]
      have hs : bubble y^3 ≤ bubble y^2 := by
        simpa only [pow_succ] using mul_le_of_le_one_right (sq_nonneg (bubble y)) (hW1 y)
      calc
        _ ≤ 4*bubble y^2*M := by gcongr; exact r92_A_bound y hy
        _ = _ := by ring
  have hb2 (r : ℝ) (hr : 0 < r) : |r95QuadraticPotential r| ≤ C₂ := by
    apply (r95_radial_potential_bound _ ?_ (6*M^2) r (by positivity) hr ?_).2
    · exact ((measurable_const.mul (bubble_contDiff_infty.continuous.measurable.pow_const (2:ℕ))).mul
        (r92_A_measurable.pow_const (2:ℕ)))
    · intro y hy
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6*bubble y^2),
        abs_of_nonneg (sq_nonneg _)]
      have hq : r92A y^2 ≤ M^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (r92_A_bound y hy) 2
      calc
        _ ≤ 6*bubble y^2*M^2 := by gcongr
        _ = _ := by ring
  refine ⟨D,hD,?_⟩
  intro r hr
  have hA := r92_A_bound r hr
  have hq : r92A r^2 ≤ M^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hA 2
  have h₁ : |3*r92A r| ≤ 3*M := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
    gcongr
  have h₂ : |3*r95FirstPotential r*r92A r| ≤ 3*C₁*M := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
    gcongr
    exact hb1 r hr
  have h₃ : |bubble r*r95QuadraticPotential r| ≤ C₂ := by
    rw [abs_mul,abs_of_nonneg (hW r)]
    exact (mul_le_mul (hW1 r) (hb2 r hr) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₄ : |9*bubble r*r92A r^2| ≤ 9*M^2 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : 0 ≤ (9:ℝ)) (hW r)),abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ 9*1*M^2 := by gcongr; exact hW1 r
      _ = _ := by ring
  have hsum (a b c d : ℝ) : |a+b+c+d| ≤ |a|+|b|+|c|+|d| :=
    calc
      _ ≤ |a+b+c|+|d| := abs_add_le _ _
      _ ≤ (|a+b|+|c|)+|d| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
  have hb (r) (hr : 0 < r) : r * bubble r^2 ≤ 1 := by
    calc
      _ = (r*bubble r)*bubble r := by ring
      _ ≤ 1*1 := mul_le_mul (radius_mul_bubble_le_one hr.le) (hW1 r) (hW r) zero_le_one
      _ = 1 := one_mul 1
  have hbr : r * bubble r^2 ≤ 1/r := by
    apply (le_div_iff₀ hr).2
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hr.le (hW r))
      (radius_mul_bubble_le_one hr.le) 2]
  have hmain : |r95SecondProfileSource r| ≤ r*bubble r^2*D := by
    unfold r95SecondProfileSource
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ r*bubble r^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (hsum _ _ _ _).trans ((add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans (by
      dsimp [D]; linarith))
  refine ⟨hmain.trans ((mul_le_mul_of_nonneg_right (hb r hr) hD.le).trans_eq (one_mul D)),
    hmain.trans ((mul_le_mul_of_nonneg_right hbr hD.le).trans_eq (by ring)),?_⟩
  calc
    _ ≤ r*bubble r^2*D := hmain
    _ ≤ r*1*D := by gcongr; exact pow_le_one₀ (hW r) (hW1 r)
    _ = _ := by ring

#print axioms r95_second_profile_source_bound
end HBL.V7.Item50
end

/-! Explicit phase-channel correction for the fixed physical scale
L = τ² and the normalized time s = 1/(3τ³). -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.AffineTail

private def r97BShape (r : ℝ) : ℝ :=
  (2/3)*(r^2/4 - (r-r⁻¹)*Real.arctan r + Real.log (1+r^2)-1)

def r97B : ℝ → ℝ := Function.update (fun r => bubble r*r97BShape r) 0 0

private def r97BShapeDeriv (r : ℝ) : ℝ :=
  (2/3)*(r/2 + r⁻¹ - (1+(r^2)⁻¹)*Real.arctan r)

private def r97BShapeSecond (r : ℝ) : ℝ :=
  (2/3)*(1/2 - 2/(r^2) + 2*Real.arctan r/(r^3))

private theorem r97_BShape_hasDerivAt (r : ℝ) (hr : 0 < r) :
    HasDerivAt r97BShape (r97BShapeDeriv r) r := by
  have hden : (1+r^2 : ℝ) ≠ 0 := by positivity
  have hi := hasDerivAt_id r
  have hpoly : HasDerivAt (fun y : ℝ => 1+y^2) (2*r) r := by
    simpa only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
      (hi.pow 2).const_add (1:ℝ)
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1+y^2)) ((2*r)/(1+r^2)) r := by
    simpa only [div_eq_mul_inv] using hpoly.log hden
  have h := ((((hi.pow 2).div_const 4).sub ((hi.sub (hi.inv hr.ne')).mul
    (Real.hasDerivAt_arctan' r))).add hlog).sub_const 1
  convert h.const_mul (2/3:ℝ) using 1
  · rfl
  · unfold r97BShapeDeriv
    simp only [Pi.sub_apply,Pi.inv_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp [hr.ne',hden]; ring

private theorem r97_BShapeDeriv_hasDerivAt (r : ℝ) (hr : 0 < r) :
    HasDerivAt r97BShapeDeriv (r97BShapeSecond r) r := by
  have hden : (1+r^2 : ℝ) ≠ 0 := by positivity
  have hi := hasDerivAt_id r
  have h := ((hi.div_const 2).add (hi.inv hr.ne')).sub
    ((((hi.pow 2).inv (pow_ne_zero 2 hr.ne')).const_add (1:ℝ)).mul
      (Real.hasDerivAt_arctan' r))
  convert h.const_mul (2/3:ℝ) using 1
  · rfl
  · unfold r97BShapeSecond
    simp only [Pi.inv_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp [hr.ne',hden]; ring

private theorem r97_resonanceMinus_deriv (r : ℝ) :
    deriv resonanceMinus r = bubbleRadialEnergyDerivative r := by
  change deriv (radialU bubble) r = _
  exact radialU_bubble_deriv_closed r

private theorem r97_resonanceMinus_logderiv (r : ℝ) (hr : 0 < r) :
    deriv resonanceMinus r = resonanceMinus r/(r*(1+r^2)) := by
  rw [r97_resonanceMinus_deriv,resonanceMinus_def]
  have hpos : (0:ℝ) < 1+r^2 := by positivity
  let z := Real.sqrt (1+r^2)
  have hz : 0 < z := Real.sqrt_pos.2 hpos
  have hz2 : z^2 = 1+r^2 := Real.sq_sqrt hpos.le
  change (z^3)⁻¹ = (r*z⁻¹)/(r*(1+r^2))
  rw [← hz2]
  field_simp [hr.ne',hz.ne']

set_option maxHeartbeats 1500000 in
theorem r97_B_equation (r : ℝ) (hr : 0 < r) :
    hMinusApply (fun y => y*r97B y) r = (2/3)*resonancePlus r := by
  let Q := resonanceMinus
  let S := r97BShape
  have hprod : (fun y => y*r97B y) = fun y => Q y*S y := by
    funext y
    by_cases hy : y = 0
    · simp [hy,Q]
    · rw [r97B,Function.update_of_ne hy]
      unfold Q S
      rw [resonanceMinus_def]
      ring
  have hQ (x : ℝ) : DifferentiableAt ℝ Q x :=
    differentiableAt_id.mul (bubble_differentiable x)
  have hQd : HasDerivAt (deriv Q) (deriv (deriv Q) r) r := by
    change HasDerivAt (deriv resonanceMinus) (deriv (deriv resonanceMinus) r) r
    rw [resonanceMinus_second_deriv_closed,show deriv resonanceMinus = bubbleRadialEnergyDerivative
      from funext r97_resonanceMinus_deriv]
    exact bubbleRadialEnergyDerivative_hasDerivAt_closed r
  have hfirst (y : ℝ) (hy : 0 < y) :
      deriv (fun x => Q x*S x) y = deriv Q y*S y + Q y*r97BShapeDeriv y :=
    ((hQ y).hasDerivAt.mul (r97_BShape_hasDerivAt y hy)).deriv
  have hsecond : deriv (deriv (fun x => Q x*S x)) r =
      deriv (deriv Q) r*S r + deriv Q r*r97BShapeDeriv r +
        (deriv Q r*r97BShapeDeriv r + Q r*r97BShapeSecond r) := by
    have hd := (hQd.mul (r97_BShape_hasDerivAt r hr)).add
      ((hQ r).hasDerivAt.mul (r97_BShapeDeriv_hasDerivAt r hr))
    apply (hd.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hr] with y hy
    exact hfirst y hy
  have hzero : -deriv (deriv Q) r - potential r*Q r = 0 :=
    hMinus_resonanceMinus_zero r
  rw [hprod]
  calc
    _ = (-deriv (deriv Q) r-potential r*Q r)*S r -
        2*deriv Q r*r97BShapeDeriv r-Q r*r97BShapeSecond r := by
      unfold hMinusApply
      rw [hsecond]
      ring
    _ = (2/3)*resonancePlus r := by
      rw [hzero,zero_mul,resonancePlus_eq_radius_deriv_sub_half]
      unfold Q r97BShapeDeriv r97BShapeSecond
      rw [r97_resonanceMinus_logderiv r hr]
      have hden : (1+r^2 : ℝ) ≠ 0 := by positivity
      field_simp [hr.ne',hden]
      ring

#print axioms r97_B_equation
end HBL.V7.Item50
end

/-! Continuity of the true inverse-square potential for continuous densities
bounded by the square of the ground state, including the quadratic source. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation

private theorem r98_smoothKernel_shift_bound (x y : Item14.X) (R : ℝ)
    (hx : ‖x‖ ≤ R) :
    r78SmoothKernel (x-y) ≤ 2*(1+R^2)*r78SmoothKernel y := by
  have hy : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x-y)
  have hy' : ‖y‖ ≤ R + ‖x-y‖ := hy.trans (add_le_add hx le_rfl)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hy' 2
  have hb : 1+‖y‖^2 ≤ 2*(1+R^2)*(1+‖x-y‖^2) := by
    nlinarith only [hs,sq_nonneg (R-‖x-y‖),sq_nonneg R,sq_nonneg ‖x-y‖,
      mul_nonneg (sq_nonneg R) (sq_nonneg ‖x-y‖)]
  rw [r78SmoothKernel,r78SmoothKernel,← div_eq_mul_inv,← one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa only [one_mul] using hb)

set_option maxHeartbeats 1800000 in
private theorem r98_cartesian_potential_continuous (ρ : Item14.X → ℝ)
    (hρ : Continuous ρ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y, |ρ y| ≤ M*r78SmoothKernel y) :
    Continuous (fun x : Item14.X =>
      ∫ y : Item14.X, HBL.Modulation.Monopole.physicalHartreeKernel (x-y)*ρ y) := by
  let S := r78SmoothKernel
  let K := r78IntegrableKernel
  let N : Item14.X → ℝ := fun x => ∫ y : Item14.X, K y*ρ (x-y)
  let F : Item14.X → ℝ := fun x => ∫ y : Item14.X, S (x-y)*ρ y
  have hS : Continuous S := r82_smoothKernel_growth.1.continuous
  have hS0 (y : Item14.X) : 0 ≤ S y := by unfold S r78SmoothKernel; positivity
  have hρbd (y : Item14.X) : |ρ y| ≤ M :=
    (hb y).trans (mul_le_of_le_one_right hM (r82_smoothKernel_le_one y))
  have hNear (x : Item14.X) : Integrable (fun y : Item14.X => K y*ρ (x-y)) := by
    apply (r78_integrableKernel_integrable.norm.mul_const M).mono'
      (r78_integrableKernel_integrable.aestronglyMeasurable.mul
        (hρ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    filter_upwards with y
    change ‖K y*ρ (x-y)‖ ≤ ‖K y‖*M
    rw [norm_mul,Real.norm_eq_abs (ρ (x-y))]
    exact mul_le_mul_of_nonneg_left (hρbd (x-y)) (norm_nonneg _)
  have hsquare : Integrable (fun y : Item14.X => S y ^ 2) := by
    have h := r78_smoothKernel_memLp.norm.integrable_sq
    apply h.congr
    filter_upwards with y
    rw [Real.norm_of_nonneg (hS0 y)]
  have hFarBound (R : ℝ) (x y : Item14.X) (hx : ‖x‖ ≤ R) :
      ‖S (x-y)*ρ y‖ ≤ (2*(1+R^2)*M) * S y^2 := by
    rw [norm_mul,Real.norm_of_nonneg (hS0 _),Real.norm_eq_abs (ρ y)]
    calc
      _ ≤ (2*(1+R^2)*S y)*(M*S y) :=
        mul_le_mul (r98_smoothKernel_shift_bound x y R hx) (hb y)
          (abs_nonneg _) (mul_nonneg (by positivity) (hS0 y))
      _ = _ := by ring
  have hFar (x : Item14.X) : Integrable (fun y : Item14.X => S (x-y)*ρ y) := by
    exact (hsquare.const_mul (2*(1+‖x‖^2)*M)).mono'
      (((hS.comp (continuous_const.sub continuous_id)).mul hρ).aestronglyMeasurable)
      (Eventually.of_forall fun y => hFarBound ‖x‖ x y le_rfl)
  have hNearC : Continuous N := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply tendsto_integral_filter_of_dominated_convergence (fun y : Item14.X => ‖K y‖*M)
    · exact Eventually.of_forall fun x => (hNear x).aestronglyMeasurable
    · exact Eventually.of_forall fun x => Eventually.of_forall fun y => by
        rw [norm_mul,Real.norm_eq_abs (ρ (x-y))]
        exact mul_le_mul_of_nonneg_left (hρbd (x-y)) (norm_nonneg _)
    · exact r78_integrableKernel_integrable.norm.mul_const M
    · filter_upwards with y
      exact (continuous_const.mul (hρ.comp (continuous_id.sub continuous_const))).continuousAt.tendsto
  have hFarC : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro a
    let R := ‖a‖+1
    apply tendsto_integral_filter_of_dominated_convergence (fun y : Item14.X => (2*(1+R^2)*M)*S y^2)
    · exact Eventually.of_forall fun x => (hFar x).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with x hx
      have hxa : ‖x-a‖ < 1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hx
      have hxR : ‖x‖ ≤ R := by
        have ht : ‖x‖ ≤ ‖x-a‖+‖a‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x-a) a
        dsimp [R]
        linarith
      exact Eventually.of_forall fun y => hFarBound R x y hxR
    · exact hsquare.const_mul _
    · filter_upwards with y
      exact ((hS.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousAt.tendsto
  have hsplit (x : Item14.X) :
      (∫ y : Item14.X, HBL.Modulation.Monopole.physicalHartreeKernel (x-y)*ρ y) = N x+F x := by
    have hi : Integrable (fun y : Item14.X => K (x-y)*ρ y) := by
      have ht := (hNear x).comp_sub_left x
      simpa only [sub_sub_cancel] using ht
    have hchange : (∫ y : Item14.X, K (x-y)*ρ y) = N x := by
      have ht := integral_sub_left_eq_self (fun y => K y*ρ (x-y)) (volume : Measure Item14.X) x
      simpa only [sub_sub_cancel,N] using ht
    rw [← hchange,show F x = ∫ y : Item14.X, S (x-y)*ρ y from rfl,← integral_add hi (hFar x)]
    apply integral_congr_ae
    filter_upwards with y
    rw [← add_mul]
    exact congrArg (· * ρ y) (r78_kernel_split (x-y)).symm
  exact (hNearC.add hFarC).congr (fun x => (hsplit x).symm)

theorem r98_radial_potential_continuousOn (g : ℝ → ℝ)
    (hg : Measurable g) (hc : ContinuousOn g (Ici 0)) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ r ≥ 0, |g r| ≤ M*bubble r^2) :
    ContinuousOn (HBL.Modulation.Monopole.radialHartreePotential g) (Ioi 0) := by
  let ρ : Item14.X → ℝ := fun x => g ‖x‖
  have hρ : Continuous ρ :=
    hc.comp_continuous continuous_norm (fun _ => norm_nonneg _)
  have hbs (x : Item14.X) : |ρ x| ≤ M*r78SmoothKernel x := by
    have he : bubble ‖x‖^2 = r78SmoothKernel x := by
      rw [bubble,r78SmoothKernel,inv_pow,Real.sq_sqrt (by positivity)]
    simpa only [ρ,he] using hb ‖x‖ (norm_nonneg x)
  let P := fun x : Item14.X =>
    HBL.Modulation.AffineTail.hartreeKappa *
      ∫ y : Item14.X, HBL.Modulation.Monopole.physicalHartreeKernel (x-y)*ρ y
  have hP : Continuous P := (r98_cartesian_potential_continuous ρ hρ M hM hbs).const_mul _
  let e : Item14.X := HBL.V7.Spherical.axis
  have haxis : ‖e‖ = 1 := HBL.V7.Spherical.axis_norm
  have hmap : Continuous (fun r : ℝ => r • e) := continuous_id.smul continuous_const
  apply (hP.comp hmap).continuousOn.congr
  intro r hr
  have hr' : 0 < r := hr
  have hn : ‖r • e‖ = r := by rw [norm_smul,haxis,Real.norm_of_nonneg hr'.le,mul_one]
  have hz : r • e ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact hr')
  have hrow := (r95_radial_potential_bound g hg M r hM hr' (fun t ht => hb t ht.le)).1
  have hh := (HBL.V7.Item19PhysicalRieszRow.physical_riesz_row
    (r • e) hz g hg (by rwa [hn])).2
  rw [hn] at hh
  change _ = P (r • e)
  rw [← hh]
  unfold P ρ HBL.Modulation.Monopole.physicalHartreeKernel
  simp only [norm_sub_rev]

#print axioms r98_radial_potential_continuousOn
end HBL.V7.Item50
end

/-! A free double primitive cancels the entire slowly decaying second-profile
source before the weighted real-channel reconstruction. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item50

private def r99Primitive (f : ℝ → ℝ) (r : ℝ) : ℝ := ∫ y in (0:ℝ)..r, f y

def r99SecondProfileModel (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -r99Primitive (r99Primitive f) r

private theorem r99_primitive_deriv (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) :
    HasDerivAt (r99Primitive f) (f r) r :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter volume (𝓝 r)) hf.continuousAt

theorem r99_model_equation (f : ℝ → ℝ) (hf : Continuous f) :
    r99SecondProfileModel f 0 = 0 ∧
    (∀ r, HasDerivAt (r99SecondProfileModel f) (-r99Primitive f r) r) ∧
    ∀ r, HasDerivAt (deriv (r99SecondProfileModel f)) (-f r) r := by
  have hI : Continuous (r99Primitive f) :=
    continuous_iff_continuousAt.mpr (fun r => (r99_primitive_deriv f hf r).continuousAt)
  have hD (r) : HasDerivAt (r99SecondProfileModel f) (-r99Primitive f r) r :=
    (r99_primitive_deriv _ hI r).neg
  have hEq : deriv (r99SecondProfileModel f) = fun r => -r99Primitive f r :=
    funext (fun r => (hD r).deriv)
  refine ⟨by simp [r99SecondProfileModel,r99Primitive],hD,fun r => ?_⟩
  rw [hEq]
  exact (r99_primitive_deriv f hf r).neg

set_option maxHeartbeats 1200000 in
theorem r99_model_bound (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0)
    (D : ℝ) (hD : 0 ≤ D) (hb : ∀ r > 0, |f r| ≤ D ∧ |f r| ≤ D/r) :
    ∀ r ≥ 0, |r99SecondProfileModel f r| ≤ 4*D*r^(5/4:ℝ) := by
  have hI : Continuous (r99Primitive f) :=
    continuous_iff_continuousAt.mpr (fun r => (r99_primitive_deriv f hf r).continuousAt)
  have he (r : ℝ) (hr : 0 ≤ r) : ‖f r‖ ≤ D*r^(-(3/4):ℝ) := by
    rw [Real.norm_eq_abs]
    rcases hr.eq_or_lt with hr0 | hrp
    · simp only [← hr0,h0,abs_zero,Real.zero_rpow (by norm_num : (-(3/4):ℝ) ≠ 0),mul_zero,le_refl]
    · by_cases hr1 : r ≤ 1
      · have h := Real.rpow_le_rpow_of_exponent_ge hrp hr1 (show (-(3/4):ℝ) ≤ 0 by norm_num)
        rw [Real.rpow_zero] at h
        exact (hb r hrp).1.trans ((mul_one D).symm.trans_le (mul_le_mul_of_nonneg_left h hD))
      · have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hr1))
          (show (-1:ℝ) ≤ -(3/4) by norm_num)
        rw [Real.rpow_neg_one] at h
        rw [div_eq_mul_inv] at *
        exact (hb r hrp).2.trans (mul_le_mul_of_nonneg_left h hD)
  have hp (r : ℝ) (hr : 0 ≤ r) : ‖r99Primitive f r‖ ≤ 4*D*r^(1/4:ℝ) := by
    have h := r52_outer_primitive_bound (ContinuousLinearMap.id ℝ ℝ) f r (-(3/4)) D
      hr (by norm_num) (hf.intervalIntegrable _ _) (fun y hy => he y hy.1)
    rw [r52OuterPrimitive,ContinuousLinearMap.id_apply,ContinuousLinearMap.norm_id,one_mul,
      show (-(3/4):ℝ)+1 = 1/4 by norm_num] at h
    exact h.trans_eq (by ring)
  intro r hr
  have h := r52_outer_primitive_bound (ContinuousLinearMap.id ℝ ℝ)
    (r99Primitive f) r (1/4) (4*D) hr (by norm_num) (hI.intervalIntegrable _ _)
    (fun y hy => hp y hy.1)
  rw [r52OuterPrimitive,ContinuousLinearMap.id_apply,ContinuousLinearMap.norm_id,one_mul,
    show (1/4:ℝ)+1 = 5/4 by norm_num] at h
  rw [r99SecondProfileModel,abs_neg,← Real.norm_eq_abs]
  exact h.trans (by
    have hp0 := Real.rpow_nonneg hr (5/4:ℝ)
    nlinarith only [mul_nonneg hD hp0])

#print axioms r99_model_equation
#print axioms r99_model_bound
end HBL.V7.Item50
end

/-! Reconstruct the actual real second correction by a free primitive and
the existing normalized affine-corrected Hartree inverse. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private theorem r102_model_weighted_memLp (f : ℝ → ℝ) (hf : Continuous f)
    (D : ℝ) (_hD : 0 ≤ D) (hb : ∀ r ≥ 0, |r99SecondProfileModel f r| ≤ 4*D*r^(5/4:ℝ)) :
    MemLp (fun r => weightedGreenDecay r * r99SecondProfileModel f r) 2 halfLineMeasure := by
  let q := r99SecondProfileModel f
  let g : ℝ → ℝ := fun r => weightedGreenDecay r*q r
  have hq : Continuous q := continuous_iff_continuousAt.mpr fun r =>
    ((r99_model_equation f hf).2.1 r).continuousAt
  have hg : Continuous g := weightedGreenDecay_continuous.mul hq
  have hpos (r : ℝ) : 0 ≤ weightedGreenDecay r := by unfold weightedGreenDecay; positivity
  have hfar (r : ℝ) (hr : 1 < r) : |g r| ≤ 4*D*r^(-(3/4):ℝ) := by
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hw : weightedGreenDecay r ≤ r^(-2:ℝ) := by
      rw [weightedGreenDecay,Real.rpow_neg hr0.le,Real.rpow_two]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith)
    rw [show g r = weightedGreenDecay r * q r from rfl,abs_mul,abs_of_nonneg (hpos r)]
    calc
      _ ≤ (r^(-2:ℝ))*(4*D*r^(5/4:ℝ)) :=
        mul_le_mul hw (hb r hr0.le) (abs_nonneg _) (Real.rpow_nonneg hr0.le _)
      _ = 4*D*(r^(-2:ℝ)*r^(5/4:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hr0]; norm_num
  have hnear : IntegrableOn (fun r => g r^2) (Ioc (0:ℝ) 1) :=
    (hg.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmajor : IntegrableOn (fun r : ℝ => (4*D)^2*r^(-(3/2):ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)).const_mul _
  have htail : IntegrableOn (fun r => g r^2) (Ioi 1) := by
    apply hmajor.mono' (hg.pow 2).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 1 < r := hr
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hfar r hr') 2
    change ‖g r^2‖ ≤ (4*D)^2 * r^(-(3/2):ℝ)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (g r)]
    refine h2.trans_eq ?_
    rw [mul_pow,← Real.rpow_natCast (r^(-(3/4):ℝ)) 2,
      ← Real.rpow_mul (by linarith : 0 ≤ r)]
    norm_num
  apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable.restrict).2
  change IntegrableOn (fun r => g r^2) (Ioi (0:ℝ))
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)]
  exact hnear.union htail

set_option maxHeartbeats 1700000 in
theorem r102_second_profile_reconstructed (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0)
    (D : ℝ) (hD : 0 ≤ D) (hb : ∀ r > 0, |f r| ≤ D ∧ |f r| ≤ D/r) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = 0 ∧
      (∀ r > 0, DifferentiableAt ℝ q r ∧ DifferentiableAt ℝ (deriv q) r ∧
        hPlusApply q r = f r) ∧
      MemLp (fun r => weightedGreenDecay r*q r) 2 halfLineMeasure := by
  let p := r99SecondProfileModel f
  let g : ℝ → ℝ := fun r => 3*potential r*p r+nonlocalApply p r
  have he := r99_model_equation f hf
  have hp : Continuous p :=
    continuous_iff_continuousAt.mpr fun r => (he.2.1 r).continuousAt
  have hpw := r102_model_weighted_memLp f hf D hD (r99_model_bound f hf h0 D hD hb)
  have hg : Continuous g :=
    (((continuous_const.mul potential_continuous).mul hp).add
      (nonlocalApply_continuous_of_weighted_memLp p hpw))
  let σ : ℝ := 7/4
  have hgl : InWeightedL2 σ (fun r => 3*potential r*p r) := by
    have hi : MemLp (fun r => ‖9*(weightedGreenDecay r*p r)‖) 2 halfLineMeasure :=
      (hpw.const_mul (9:ℝ)).norm
    unfold InWeightedL2
    refine hi.mono' (((affineJapaneseWeight_continuous σ).mul
      ((continuous_const.mul potential_continuous).mul hp)).aestronglyMeasurable.restrict) ?_
    filter_upwards with r
    have hw : 0 ≤ affineJapaneseWeight σ r := by unfold affineJapaneseWeight; positivity
    have hwm : affineJapaneseWeight σ r ≤ 1+r^2 := by
      unfold affineJapaneseWeight σ
      calc
        _ ≤ (1+r^2)^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg r]) (by norm_num)
        _ = _ := Real.rpow_one _
    have hp0 : 0 ≤ potential r := by unfold potential; positivity
    change ‖affineJapaneseWeight σ r * (3*potential r*p r)‖ ≤
      ‖9*(weightedGreenDecay r*p r)‖
    rw [norm_mul,Real.norm_of_nonneg hw]
    calc
      _ ≤ (1+r^2)*‖3*potential r*p r‖ :=
        mul_le_mul_of_nonneg_right hwm (norm_nonneg _)
      _ = _ := by
        rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (by norm_num) hp0)]
        unfold potential weightedGreenDecay
        rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (9:ℝ)),
          Real.norm_of_nonneg (by positivity : 0 ≤ (1+r^2)⁻¹)]
        field_simp; ring
  have hgn : InWeightedL2 σ (nonlocalApply p) :=
    general_nonlocal_source_weighted σ (by norm_num [σ]) p hpw
  have hgw : InWeightedL2 σ g := by
    unfold InWeightedL2 at *
    have heq : (fun r => affineJapaneseWeight σ r * g r) =
        (fun r => affineJapaneseWeight σ r*(3*potential r*p r)) +
          (fun r => affineJapaneseWeight σ r*nonlocalApply p r) := by
      funext r
      simp only [g,mul_add,Pi.add_apply]
    rw [heq]
    exact hgl.add hgn
  have hz : InWeightedL2 σ (fun _ : ℝ => (0:ℝ)) := by
    unfold InWeightedL2
    simp only [mul_zero]
    exact MemLp.zero
  obtain ⟨_,u,_,_,_,hu,_,hdu⟩ := exists_actualInner_classical_affine
    σ (by norm_num [σ]) (by norm_num [σ]) g (fun _ => 0)
    hgw hz hg continuous_const
  have huw := hu.2.2.1 2 (by norm_num)
  have hweight : affineJapaneseWeight (-2) = weightedGreenDecay := by
    funext r
    rw [affineJapaneseWeight,weightedGreenDecay,show (-2:ℝ)/2 = -1 by norm_num,
      Real.rpow_neg_one]
  unfold InWeightedL2 at huw
  rw [hweight] at huw
  refine ⟨fun r => p r+u r,hp.add hu.1,?_,?_,?_⟩
  · change p 0+u 0=0
    rw [show p 0=0 from he.1,hu.2.1,add_zero]
  · intro r hr
    have hu' := hdu r hr
    have hp' (y : ℝ) : DifferentiableAt ℝ p y := (he.2.1 y).differentiableAt
    have hpd (y : ℝ) : DifferentiableAt ℝ (deriv p) y := (he.2.2 y).differentiableAt
    have hd₁ := (hp' r).add hu'.1
    have hd₂ : DifferentiableAt ℝ (deriv (fun y => p y+u y)) r := by
      apply ((hpd r).add hu'.2.1).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact ((hp' y).hasDerivAt.add (hdu y hy).1.hasDerivAt).deriv
    refine ⟨hd₁,hd₂,?_⟩
    have hi := nonlocalApply_integrable_of_weighted_memLp p hpw hr.le
    have hj := nonlocalApply_integrable_of_weighted_memLp u huw hr.le
    rw [HBL.V7.Item19RadialReturn.hPlus_add_positive p u hr (fun y _ => hp' y)
      (fun y hy => (hdu y hy).1) (hpd r) hu'.2.1 hi hj,hu'.2.2.2.2.1]
    change -deriv (deriv p) r - 3*potential r*p r - nonlocalApply p r + g r = f r
    rw [(he.2.2 r).deriv]
    unfold g
    ring
  · have hs : (fun r => weightedGreenDecay r*(p r+u r)) =
        (fun r => weightedGreenDecay r*p r)+(fun r => weightedGreenDecay r*u r) := by
      funext r
      rw [Pi.add_apply,mul_add]
    rw [hs]
    exact hpw.add huw

#print axioms r102_second_profile_reconstructed
end HBL.V7.Item50
end

/-! Actual substitution of the quadratic Hartree source into the real
second-profile reconstruction. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private def r103SecondSourceExtension (r : ℝ) : ℝ :=
  if 0 < r then r95SecondProfileSource r else 0

private theorem r103_secondSource_continuousOn :
    ContinuousOn r95SecondProfileSource (Ioi 0) := by
  let M := monopoleRadialBoundConstant+|r92A 0|
  have hM : 0 ≤ M := (add_nonneg monopoleRadialBoundConstant_pos.le (abs_nonneg _))
  have hA : ∀ r ≥ 0, |r92A r| ≤ M := by
    intro r hr
    rcases hr.eq_or_lt with h0 | hr'
    · rw [← h0]
      exact le_add_of_nonneg_left monopoleRadialBoundConstant_pos.le
    · exact (r92_A_bound r hr').trans (le_add_of_nonneg_right (abs_nonneg _))
  let f₁ : ℝ → ℝ := fun y => 4*bubble y^3*r92A y
  let f₂ : ℝ → ℝ := fun y => 6*bubble y^2*r92A y^2
  have hmW := bubble_contDiff_infty.continuous.measurable
  have hcW := bubble_contDiff_infty.continuous.continuousOn (s := Ici (0:ℝ))
  have hm₁ : Measurable f₁ := (measurable_const.mul (hmW.pow_const (3:ℕ))).mul r92_A_measurable
  have hm₂ : Measurable f₂ :=
    (measurable_const.mul (hmW.pow_const (2:ℕ))).mul (r92_A_measurable.pow_const (2:ℕ))
  have hc₁ : ContinuousOn f₁ (Ici 0) := ((hcW.pow 3).const_mul 4).mul r92_A_continuousOn
  have hc₂ : ContinuousOn f₂ (Ici 0) := ((hcW.pow 2).const_mul 6).mul (r92_A_continuousOn.pow 2)
  have hb₁ : ∀ r ≥ 0, |f₁ r| ≤ (4*M)*bubble r^2 := by
    intro r hr
    dsimp [f₁]
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (bubble_nonneg r) 3))]
    have hW : bubble r^3 ≤ bubble r^2 := by
      simpa only [pow_succ] using mul_le_of_le_one_right (sq_nonneg (bubble r)) (bubble_le_one r)
    calc
      _ ≤ 4*bubble r^2*M := by gcongr; exact hA r hr
      _ = _ := by ring
  have hb₂ : ∀ r ≥ 0, |f₂ r| ≤ (6*M^2)*bubble r^2 := by
    intro r hr
    dsimp [f₂]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6*bubble r^2),abs_of_nonneg (sq_nonneg _)]
    have hA2 : r92A r^2 ≤ M^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA r hr) 2
    calc
      _ ≤ 6*bubble r^2*M^2 := by gcongr
      _ = _ := by ring
  have hP₁ : ContinuousOn r95FirstPotential (Ioi 0) :=
    r98_radial_potential_continuousOn f₁ hm₁ hc₁ (4*M) (by positivity) hb₁
  have hP₂ : ContinuousOn r95QuadraticPotential (Ioi 0) :=
    r98_radial_potential_continuousOn f₂ hm₂ hc₂ (6*M^2) (by positivity) hb₂
  have hAc : ContinuousOn r92A (Ioi (0:ℝ)) := r92_A_continuousOn.mono Ioi_subset_Ici_self
  have hWc : ContinuousOn bubble (Ioi (0:ℝ)) := bubble_contDiff_infty.continuous.continuousOn
  have hs : ContinuousOn (fun r => 3*r92A r + 3*r95FirstPotential r*r92A r +
      bubble r*r95QuadraticPotential r + 9*bubble r*r92A r^2) (Ioi 0) :=
    (((hAc.const_mul 3).add ((hP₁.const_mul 3).mul hAc)).add (hWc.mul hP₂)).add
      ((hWc.const_mul 9).mul (hAc.pow 2))
  exact ((continuousOn_id.mul (hWc.pow 2)).mul hs)

theorem r103_secondSource_continuous : Continuous r103SecondSourceExtension := by
  obtain ⟨D,hD,hb⟩ := r95_second_profile_source_bound
  apply continuous_iff_continuousAt.mpr
  intro r
  rcases lt_trichotomy r 0 with hr|rfl|hr
  · apply (continuousAt_const (x := r) (y := (0:ℝ))).congr
    filter_upwards [Iio_mem_nhds hr] with s hs
    simp only [r103SecondSourceExtension, ite_eq_right (not_lt.mpr (show s ≤ 0 from hs.le))]
  · change Tendsto r103SecondSourceExtension (𝓝 (0:ℝ)) (𝓝 (r103SecondSourceExtension 0))
    rw [show r103SecondSourceExtension 0 = 0 by simp [r103SecondSourceExtension]]
    have hdom (x : ℝ) : ‖r103SecondSourceExtension x‖ ≤ D*|x| := by
      rw [Real.norm_eq_abs]
      by_cases hx : 0 < x
      · rw [r103SecondSourceExtension,ite_eq_left hx,abs_of_pos hx]
        exact (hb x hx).2.2
      · simp only [r103SecondSourceExtension,ite_eq_right hx,abs_zero]
        positivity
    have hlim : Tendsto (fun y : ℝ => D*|y|) (𝓝 (0:ℝ)) (𝓝 0) := by
      have h : Tendsto (fun y : ℝ => D*|y|) (𝓝 (0:ℝ)) (𝓝 (D*|0|)) :=
        (continuous_abs.const_mul D).continuousAt.tendsto
      simpa only [abs_zero,mul_zero] using h
    exact squeeze_zero_norm hdom hlim
  · apply ((r103_secondSource_continuousOn r hr).continuousAt (Ioi_mem_nhds hr)).congr
    filter_upwards [Ioi_mem_nhds hr] with s hs
    simp only [r103SecondSourceExtension, ite_eq_left (show 0 < s from hs)]

theorem r103_second_profile_actual :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = 0 ∧
      (∀ r > 0, DifferentiableAt ℝ q r ∧ DifferentiableAt ℝ (deriv q) r ∧
        hPlusApply q r = r95SecondProfileSource r) ∧
      MemLp (fun r => weightedGreenDecay r*q r) 2 halfLineMeasure := by
  obtain ⟨D,hD,hb⟩ := r95_second_profile_source_bound
  have h₀ : r103SecondSourceExtension 0 = 0 := by simp [r103SecondSourceExtension]
  obtain ⟨q,hq,hq0,he,hw⟩ := r102_second_profile_reconstructed r103SecondSourceExtension
    r103_secondSource_continuous h₀ D hD.le (by
      intro r hr
      simpa only [r103SecondSourceExtension,ite_eq_left hr] using ⟨(hb r hr).1,(hb r hr).2.1⟩)
  exact ⟨q,hq,hq0,fun r hr => by simpa only [r103SecondSourceExtension,ite_eq_left hr] using he r hr,hw⟩

#print axioms r103_second_profile_actual
end HBL.V7.Item50
end

/-! Genuine physical first derivatives for the Bessel coordinate and the
Cartesian L² gradient norm used by the blow-up criterion. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap LineDeriv RealInnerProductSpace
namespace HBL.V7.Item50

private def r104DirectionalWeight (d x : Item14.X) : ℂ :=
  Complex.ofReal (2*Real.pi*inner ℝ x d) * Complex.I * r76BesselWeight x

private theorem r104_directionalWeight_growth (d : Item14.X) :
    (r104DirectionalWeight d).HasTemperateGrowth := by
  unfold r104DirectionalWeight
  have h := r76_besselWeight_growth
  fun_prop

private theorem r104_directionalWeight_bound (d x : Item14.X) :
    ‖r104DirectionalWeight d x‖ ≤ Real.pi*‖d‖ := by
  have hp : 0 ≤ 2*Real.pi := by positivity
  rw [r104DirectionalWeight,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,r76_besselWeight_norm]
  calc
    _ ≤ (2*Real.pi*(‖x‖*‖d‖))*(1+‖x‖^2)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x d) hp) (by positivity)
    _ = (Real.pi*‖d‖)*((2*‖x‖)/(1+‖x‖^2)) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (‖x‖-1)]))

private theorem r104_directionalWeight_top (d : Item14.X) :
    MemLp (r104DirectionalWeight d) ∞ (volume : Measure Item14.X) :=
  memLp_top_of_bound (r104_directionalWeight_growth d).1.continuous.aestronglyMeasurable
    (Real.pi*‖d‖) (Eventually.of_forall (r104_directionalWeight_bound d))

def r104DirectionalL2 (d : Item14.X) (v : H2) : H2 :=
  r76WeightedInverse (r104_directionalWeight_top d) v

private theorem r104_directional_continuous (d : Item14.X) : Continuous (r104DirectionalL2 d) := by
  let L : H2 →L[ℂ] H2 := (fourierInvCLM ℂ H2).comp
    ((ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure Item14.X) ∞ 2 2
      ((r104_directionalWeight_top d).toLp (r104DirectionalWeight d)))
  exact L.continuous

theorem r104_directionalL2_toDistr (d : Item14.X) (t : ℝ) (v : H2) :
    (r104DirectionalL2 d (r74Free t v) : 𝓢'(Item14.X, ℂ)) = ∂_{d} (r74PhysicalH2 t v) := by
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  let g : Item14.X → ℂ := fun x => Complex.ofReal (inner ℝ x d)
  have hg : g.HasTemperateGrowth := by unfold g; fun_prop
  rw [r104DirectionalL2,r76_weightedInverse_toDistr (r104_directionalWeight_growth d),
    r74PhysicalH2,besselPotential]
  change _ = ∂_{d} (fourierMultiplierCLM ℂ r76BesselWeight (F.symm (r74Free t v) : H2))
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM]
  change _ = ((2*Real.pi : ℂ)*Complex.I) •
    fourierMultiplierCLM ℂ g (fourierMultiplierCLM ℂ r76BesselWeight (F.symm (r74Free t v) : H2))
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply r76_besselWeight_growth hg,
    ← smul_apply,← fourierMultiplierCLM_smul (r76_besselWeight_growth.mul hg)]
  have hsymbol : ((2*Real.pi : ℂ)*Complex.I) • (r76BesselWeight*g) = r104DirectionalWeight d := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,g,r104DirectionalWeight,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [hsymbol,fourierMultiplierCLM_apply,Lp.fourier_toTemperedDistribution_eq]
  change _ = 𝓕⁻ (smulLeftCLM ℂ (r104DirectionalWeight d) (F (F.symm (r74Free t v)) : H2))
  rw [F.apply_symm_apply]

def r104GradientNorm (v : H2) : ℝ :=
  Real.sqrt (∑ i, ‖r104DirectionalL2 ((stdOrthonormalBasis ℝ Item14.X) i) v‖^2)

theorem r104_gradientNorm_continuous : Continuous r104GradientNorm := by
  unfold r104GradientNorm
  apply Real.continuous_sqrt.comp
  exact continuous_finsetSum _ (fun i _ =>
    (r104_directional_continuous ((stdOrthonormalBasis ℝ Item14.X) i)).norm.pow 2)

#print axioms r104_directionalL2_toDistr
#print axioms r104_gradientNorm_continuous
end HBL.V7.Item50
end

/-! Exact radial cancellation at the first two real static orders. The
potential coefficients here retain the genuine inverse-square Riesz integral. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private theorem r105_radial_potential_const_mul (c : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    radialHartreePotential (fun y => c*g y) r = c*radialHartreePotential g r := by
  unfold radialHartreePotential
  simp_rw [show (fun y => y*hartreeRadialLog r y*(c*g y)) =
      (fun y => c*(y*hartreeRadialLog r y*g y)) by funext y; ring]
  rw [integral_const_mul]
  ring

private def r105LinearPotential (a : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialHartreePotential (fun y => 4*bubble y^3*a y) r

private theorem r105_linear_potential (a : ℝ → ℝ) (r : ℝ) :
    r105LinearPotential a r = 4*radialHartreePotential (fun y => bubble y^3*a y) r := by
  unfold r105LinearPotential
  simp_rw [mul_assoc (4:ℝ)]
  exact r105_radial_potential_const_mul 4 _ _

theorem r105_second_radial_cancellation :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = 0 ∧
      ∀ r > 0,
        radialLaplacian (fun y => q y/y) r + 9*bubble r^4*(q r/r) +
          r105LinearPotential (fun y => q y/y) r*bubble r^3 +
          bubble r^2*(3*r92A r + 3*r95FirstPotential r*r92A r +
            bubble r*r95QuadraticPotential r + 9*bubble r*r92A r^2) = 0 := by
  obtain ⟨q,hq,hq0,he,_⟩ := r103_second_profile_actual
  refine ⟨q,hq,hq0,?_⟩
  intro r hr
  have hqeq := HBL.V7.Item19RadialReturn.radial_real_operator_conjugacy q
    (fun y hy => (he y hy).1) hr (he r hr).2.1
  rw [(he r hr).2.2,HBL.V7.Item19RadialReturn.radialRealOperator,
    radialHartreePotential_bubble_four hr] at hqeq
  rw [r105_linear_potential]
  have hR : r95SecondProfileSource r/r =
      bubble r^2*(3*r92A r + 3*r95FirstPotential r*r92A r +
        bubble r*r95QuadraticPotential r + 9*bubble r*r92A r^2) := by
    unfold r95SecondProfileSource
    field_simp [hr.ne']
  rw [hR] at hqeq
  linear_combination -hqeq

#print axioms r105_second_radial_cancellation
end HBL.V7.Item50
end

/-! The outer correction uses the actual Hartree residual in physical L².
These identities apply to the same corrected field in the normal PDE. -/
noncomputable section
open MeasureTheory Filter FourierTransform Set
open scoped ENNReal BoundedContinuousFunction Topology
namespace HBL.V7.Item50

def r106SmoothedOuterSource (mollifier : R77FrequencyL1) (raw : H2) : H2 :=
  r84ConvolutionCLM mollifier raw

theorem r106_outer_source_zero_inner (mollifier : R77FrequencyL1) (raw : H2)
    (d : ℝ) (hm : ∀ᵐ y ∂(volume : Measure Item14.X), ‖y‖ ≤ d/8 ∨ mollifier y = 0)
    (hraw : ∀ y : Item14.X, ‖y‖ ≤ 2*d → r77PhysicalContinuous raw y = 0)
    (x : Item14.X) (hx : ‖x‖ ≤ 15*d/8) :
    r77PhysicalContinuous (r106SmoothedOuterSource mollifier raw) x = 0 := by
  rw [r106SmoothedOuterSource,r84_convolution_realizes]
  calc
    _ = ∫ _ : Item14.X, (0:ℂ) := by
      apply integral_congr_ae
      filter_upwards [hm] with y hy
      rcases hy with hy | hy
      · have hxy : ‖x-y‖ ≤ 2*d := (norm_sub_le x y).trans (by linarith)
        rw [hraw (x-y) hxy,mul_zero]
      · rw [hy,zero_mul]
    _ = 0 := by simp

private def r106LaplacianCLM : H2 →L[ℂ] H2 :=
  (fourierInvCLM ℂ H2).comp
    ((ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure Item14.X) ∞ 2 2
      (r76_laplacianWeight_top.toLp r76LaplacianWeight))

private theorem r106_laplacianCLM_eq (v : H2) : r106LaplacianCLM v = r76LaplacianL2 v := rfl

def r106OuterCorrection (h : ℝ → H2) (τ : ℝ) : H2 :=
  (-Complex.I) • ∫ s in (0:ℝ)..τ, h s

def r106PhysicalResidual (v dv : H2) : H2 :=
  (-Complex.I) • dv + r76LaplacianL2 v + r76PhysicalL2 (r86Hartree v)

theorem r106_outer_physical_deriv (h : ℝ → H2) (τ : ℝ)
    (hi : IntervalIntegrable h volume 0 τ) (hm : StronglyMeasurableAtFilter h (𝓝 τ))
    (hc : ContinuousAt h τ) :
    HasDerivAt (fun s => r76PhysicalL2 (r106OuterCorrection h s))
      ((-Complex.I) • r76PhysicalL2 (h τ)) τ := by
  let J : H2 →L[ℝ] H2 := ((-Complex.I) • ContinuousLinearMap.id ℂ H2).restrictScalars ℝ
  have hJ (x : H2) : J (J x) = -x := by
    change (-Complex.I) • ((-Complex.I) • x) = -x
    rw [smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul]
  have hd := (r52_outer_primitive J h τ hJ hi hm hc).1
  have hl := (r86PhysicalL2CLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hd
  change HasDerivAt (fun s => r86PhysicalL2CLM (r106OuterCorrection h s))
    (r86PhysicalL2CLM ((-Complex.I) • h τ)) τ at hl
  rw [map_smul] at hl
  simpa only [r86_physicalL2CLM_eq] using hl

theorem r106_corrected_residual (u h : ℝ → H2) (du : H2) (τ : ℝ)
    (hdu : HasDerivAt (fun s => r76PhysicalL2 (u s)) du τ)
    (hi : IntervalIntegrable h volume 0 τ) (hm : StronglyMeasurableAtFilter h (𝓝 τ))
    (hc : ContinuousAt h τ) :
    let b := r106OuterCorrection h
    let v := fun s => u s+b s
    HasDerivAt (fun s => r76PhysicalL2 (v s))
      (du + (-Complex.I) • r76PhysicalL2 (h τ)) τ ∧
    r106PhysicalResidual (v τ) (du + (-Complex.I) • r76PhysicalL2 (h τ)) =
      r106PhysicalResidual (u τ) du - r76PhysicalL2 (h τ) + r76LaplacianL2 (b τ) +
        (r76PhysicalL2 (r86Hartree (v τ)) - r76PhysicalL2 (r86Hartree (u τ))) := by
  dsimp only
  refine ⟨?_,?_⟩
  · have hu := hdu.add (r106_outer_physical_deriv h τ hi hm hc)
    have he : (fun s => r76PhysicalL2 (u s+r106OuterCorrection h s)) =
        (fun s => r76PhysicalL2 (u s)) + (fun s => r76PhysicalL2 (r106OuterCorrection h s)) := by
      funext s
      simp only [← r86_physicalL2CLM_eq,map_add,Pi.add_apply]
    rw [he]
    exact hu
  · unfold r106PhysicalResidual
    simp only [smul_add,smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul,
      ← r106_laplacianCLM_eq,map_add]
    abel

#print axioms r106_outer_source_zero_inner
#print axioms r106_corrected_residual
end HBL.V7.Item50
end

/-! The explicit regular Dirichlet inverse of the genuine phase channel.
The normalization chooses zero value for the returned radial correction
at the origin. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private def r107PhaseAccum (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r99Primitive (fun y => resonanceMinus y*y*f y) r

private def r107PhaseSlope (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then -r107PhaseAccum f r/(resonanceMinus r)^2 else 0

def r107PhaseCorrection (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  resonanceMinus r*r99Primitive (r107PhaseSlope f) r

private theorem r107_resonance_pos (r : ℝ) (hr : 0 < r) : 0 < resonanceMinus r := by
  rw [resonanceMinus_def,bubble]
  positivity

private theorem r107_accum_bound (f : ℝ → ℝ) (hf : Continuous f)
    (M : ℝ) (_hM : 0 ≤ M) (hb : ∀ r ≥ 0, |f r| ≤ M) (r : ℝ) (hr : 0 ≤ r) :
    |r107PhaseAccum f r| ≤ M*(r^3/3) := by
  have hQ : Continuous resonanceMinus := by
    change Continuous (id * bubble : ℝ → ℝ)
    exact continuous_id.mul bubble_contDiff_infty.continuous
  let g : ℝ → ℝ := fun y => resonanceMinus y*y*f y
  have hg : Continuous g := (hQ.mul continuous_id).mul hf
  have h := r52_outer_primitive_bound (ContinuousLinearMap.id ℝ ℝ) g r 2 M hr (by norm_num)
    (hg.intervalIntegrable _ _) (by
      intro y hy
      have hy0 : 0 ≤ y := hy.1
      have hb0 : 0 ≤ bubble y := bubble_nonneg y
      have hb1 := bubble_le_one y
      rw [show g y = y*bubble y*y*f y from rfl,Real.norm_eq_abs,
        abs_mul,abs_of_nonneg (by positivity : 0 ≤ y*bubble y*y)]
      calc
        _ ≤ (y*1*y)*M := by gcongr; exact hb y hy0
        _ = _ := by rw [Real.rpow_two]; ring)
  rw [r52OuterPrimitive,ContinuousLinearMap.id_apply,ContinuousLinearMap.norm_id,one_mul,
    show (2:ℝ)+1 = 3 by norm_num] at h
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  simpa only [r107PhaseAccum,r99Primitive,g,Real.norm_eq_abs,Nat.cast_ofNat] using h

private theorem r107_phaseSlope_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ r ≥ 0, |f r| ≤ M) :
    Continuous (r107PhaseSlope f) := by
  have hQ : Continuous resonanceMinus := by
    change Continuous (id * bubble : ℝ → ℝ)
    exact continuous_id.mul bubble_contDiff_infty.continuous
  have hg : Continuous (fun y => resonanceMinus y*y*f y) := (hQ.mul continuous_id).mul hf
  have hI : Continuous (r107PhaseAccum f) := continuous_iff_continuousAt.mpr fun r =>
    (r99_primitive_deriv _ hg r).continuousAt
  have hQsq (r : ℝ) : (resonanceMinus r)^2 = r^2/(1+r^2) := by
    rw [resonanceMinus_def,bubble,mul_pow,inv_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv]
  apply continuous_iff_continuousAt.mpr
  intro r
  rcases lt_trichotomy r 0 with hr|rfl|hr
  · apply (continuousAt_const (x := r) (y := (0:ℝ))).congr
    filter_upwards [Iio_mem_nhds hr] with y hy
    simp only [r107PhaseSlope, ite_eq_right (not_lt.mpr (show y ≤ 0 from hy.le))]
  · change Tendsto (r107PhaseSlope f) (𝓝 (0:ℝ)) (𝓝 (r107PhaseSlope f 0))
    rw [show r107PhaseSlope f 0 = 0 by simp [r107PhaseSlope]]
    have hdom : ∀ᶠ y in 𝓝 (0:ℝ), ‖r107PhaseSlope f y‖ ≤ (2*M/3)*|y| := by
      filter_upwards [Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with y hy
      have hy' : y < 1 := hy
      rw [Real.norm_eq_abs]
      by_cases hy0 : 0 < y
      · rw [r107PhaseSlope,ite_eq_left hy0,abs_div,abs_neg,
          abs_of_nonneg (sq_nonneg (resonanceMinus y)),abs_of_pos hy0,hQsq]
        calc
          _ ≤ (M*(y^3/3))/(y^2/(1+y^2)) :=
            div_le_div_of_nonneg_right (r107_accum_bound f hf M hM hb y hy0.le) (by positivity)
          _ = (M/3)*y*(1+y^2) := by field_simp [hy0.ne']
          _ ≤ _ := by
            have h2 : y^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy'.le) hy0.le]
            have hsum : 1+y^2 ≤ (2:ℝ) := by linarith only [h2]
            calc
              _ ≤ (M/3)*y*2 := mul_le_mul_of_nonneg_left hsum (by positivity)
              _ = _ := by ring
      · simp only [r107PhaseSlope, ite_eq_right hy0,abs_zero]
        positivity
    have hlim : Tendsto (fun y : ℝ => (2*M/3)*|y|) (𝓝 (0:ℝ)) (𝓝 0) := by
      have h : Tendsto (fun y : ℝ => (2*M/3)*|y|) (𝓝 (0:ℝ)) (𝓝 ((2*M/3)*|0|)) :=
        (continuous_abs.const_mul _).continuousAt.tendsto
      simpa only [abs_zero,mul_zero] using h
    exact squeeze_zero_norm' hdom hlim
  · have hden : (resonanceMinus r)^2 ≠ 0 := pow_ne_zero 2 (r107_resonance_pos r hr).ne'
    apply (hI.continuousAt.neg.div (hQ.continuousAt.pow 2) hden).congr
    filter_upwards [Ioi_mem_nhds hr] with y hy
    simp only [r107PhaseSlope,ite_eq_left (show 0 < y from hy),Pi.div_apply,Pi.neg_apply,Pi.pow_apply]

set_option maxHeartbeats 1700000 in
theorem r107_actual_phase_inverse (f : ℝ → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ r ≥ 0, |f r| ≤ M) :
    Continuous (r107PhaseCorrection f) ∧ r107PhaseCorrection f 0 = 0 ∧
      ∀ r > 0, DifferentiableAt ℝ (r107PhaseCorrection f) r ∧
        DifferentiableAt ℝ (deriv (r107PhaseCorrection f)) r ∧
        hMinusApply (r107PhaseCorrection f) r = r*f r := by
  let Q := resonanceMinus
  let I := r107PhaseAccum f
  let H := r107PhaseSlope f
  let S := r99Primitive H
  have hQ (x : ℝ) : DifferentiableAt ℝ Q x :=
    differentiableAt_id.mul (bubble_differentiable x)
  have hcQ : Continuous Q := (show Differentiable ℝ Q from hQ).continuous
  have hH : Continuous H := r107_phaseSlope_continuous f hf M hM hb
  have hSd (r : ℝ) : HasDerivAt S (H r) r := r99_primitive_deriv H hH r
  have hS : Continuous S := continuous_iff_continuousAt.mpr fun r => (hSd r).continuousAt
  have hId (r : ℝ) : HasDerivAt I (Q r*r*f r) r :=
    r99_primitive_deriv _ ((hcQ.mul continuous_id).mul hf) r
  refine ⟨hcQ.mul hS,by simp [r107PhaseCorrection],?_⟩
  intro r hr
  have hQr : 0 < Q r := r107_resonance_pos r hr
  have hQd : HasDerivAt (deriv Q) (deriv (deriv Q) r) r := by
    change HasDerivAt (deriv resonanceMinus) (deriv (deriv resonanceMinus) r) r
    rw [resonanceMinus_second_deriv_closed,show deriv resonanceMinus = bubbleRadialEnergyDerivative
      from funext r97_resonanceMinus_deriv]
    exact bubbleRadialEnergyDerivative_hasDerivAt_closed r
  let H' := (-(Q r*r*f r)*(Q r)^2 + I r*(2*Q r*deriv Q r))/((Q r)^2)^2
  have hHd : HasDerivAt H H' r := by
    have h := (hId r).neg.div ((hQ r).hasDerivAt.pow 2) (pow_ne_zero 2 hQr.ne')
    have hd : HasDerivAt (fun y => -I y/(Q y)^2) H' r := by
      convert h using 1
      dsimp [H']
      ring
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy
    exact ite_eq_left (show 0 < y from hy)
  have hfirst (y : ℝ) : deriv (r107PhaseCorrection f) y = deriv Q y*S y+Q y*H y :=
    ((hQ y).hasDerivAt.mul (hSd y)).deriv
  have hnd : HasDerivAt (deriv (r107PhaseCorrection f))
      (deriv (deriv Q) r*S r + deriv Q r*H r + (deriv Q r*H r+Q r*H')) r :=
    ((hQd.mul (hSd r)).add ((hQ r).hasDerivAt.mul hHd)).congr_of_eventuallyEq
      (Eventually.of_forall hfirst)
  refine ⟨(hQ r).mul (hSd r).differentiableAt,hnd.differentiableAt,?_⟩
  have hzero : -deriv (deriv Q) r - potential r*Q r = 0 := hMinus_resonanceMinus_zero r
  calc
    _ = (-deriv (deriv Q) r-potential r*Q r)*S r-2*deriv Q r*H r-Q r*H' := by
      rw [hMinusApply,hnd.deriv]
      change -(deriv (deriv Q) r*S r+deriv Q r*H r+(deriv Q r*H r+Q r*H')) -
        potential r*(Q r*S r) = _
      ring
    _ = r*f r := by
      have hHr : H r = -I r/(Q r)^2 := ite_eq_left hr
      rw [hzero,zero_mul,hHr]
      dsimp [H']
      field_simp [hQr.ne']
      ring

#print axioms r107_actual_phase_inverse
end HBL.V7.Item50
end

/-! The phase correction has its physical value at the origin and the
linear growth used by the matching region. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole

theorem r108_B_continuous : Continuous r97B := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    rw [r97B,continuousAt_update_same]
    have ha0 : HasDerivAt Real.arctan 1 0 := by simpa using Real.hasDerivAt_arctan 0
    have ha : Tendsto (fun r : ℝ => Real.arctan r/r) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
      have he : slope Real.arctan 0 = fun r : ℝ => Real.arctan r/r := by
        funext x
        simp only [slope_def_field,Real.arctan_zero,sub_zero,div_eq_mul_inv,mul_comm]
      rw [← he]
      exact hasDerivAt_iff_tendsto_slope.mp ha0
    let g : ℝ → ℝ := fun x => x^2/4-x*Real.arctan x+Real.log (1+x^2)-1
    have hgc : ContinuousAt g 0 := by
      have hA : ContinuousAt Real.arctan (0:ℝ) := ha0.continuousAt
      unfold g
      fun_prop (discharger := first | assumption | positivity)
    have hg : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 (-1)) := by
      simpa [g,Real.arctan_zero,Real.log_one] using hgc.tendsto.mono_left nhdsWithin_le_nhds
    have hs : Tendsto r97BShape (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have h := ((hg.add ha).const_mul (2/3:ℝ)).congr'
        (show (fun x : ℝ => (2/3)*(g x+Real.arctan x/x)) =ᶠ[𝓝[≠] (0:ℝ)] r97BShape from
          Eventually.of_forall fun x => by unfold g r97BShape; rw [div_eq_mul_inv]; ring)
      simpa using h
    have hw : Tendsto bubble (𝓝[≠] (0:ℝ)) (𝓝 (bubble 0)) :=
      bubble_contDiff_infty.continuous.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    have h := hw.mul hs
    simpa only [mul_zero] using h
  · have hs : ContinuousAt r97BShape r := by
      have hA : ContinuousAt Real.arctan r := (Real.hasDerivAt_arctan r).continuousAt
      unfold r97BShape
      fun_prop (discharger := first | assumption | positivity)
    have hb : ContinuousAt (fun x => bubble x*r97BShape x) r :=
      bubble_contDiff_infty.continuous.continuousAt.mul hs
    apply hb.congr
    filter_upwards [isOpen_compl_singleton.mem_nhds (show r ∈ ({0} : Set ℝ)ᶜ from hr)] with y hy
    change bubble y*r97BShape y = Function.update (fun x => bubble x*r97BShape x) 0 0 y
    rw [Function.update_of_ne (show y ≠ 0 from hy)]

theorem r108_B_linear_bound (r : ℝ) (hr : 0 ≤ r) :
    |r97B r| ≤ 2*(1+r) := by
  rcases hr.eq_or_lt with hr0 | hrp
  · simp [← hr0,r97B]
  have hA0 : 0 ≤ Real.arctan r := Real.arctan_nonneg.2 hrp.le
  have hA : Real.arctan r ≤ r := Real.arctan_le_self hrp.le
  have hL0 : 0 ≤ Real.log (1+r^2) := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  have hL : Real.log (1+r^2) ≤ r^2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+r^2 by positivity)
    linarith
  have hterm : |(r-r⁻¹)*Real.arctan r| ≤ r^2+1 := by
    rw [abs_mul,abs_of_nonneg hA0]
    have hD : |r-r⁻¹| ≤ r+r⁻¹ := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg,abs_of_nonneg hrp.le,abs_of_nonneg (inv_nonneg.2 hrp.le)] using
        abs_add_le r (-r⁻¹)
    calc
      _ ≤ (r+r⁻¹)*r := mul_le_mul hD hA hA0 (by positivity)
      _ = _ := by rw [add_mul,inv_mul_cancel₀ hrp.ne',pow_two]
  have hs : |r97BShape r| ≤ 2*(1+r^2) := by
    rw [r97BShape,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
    have hh := abs_add_le (r^2/4 - (r-r⁻¹)*Real.arctan r + Real.log (1+r^2)) (-1)
    have hh' := abs_add_le (r^2/4 - (r-r⁻¹)*Real.arctan r) (Real.log (1+r^2))
    have hh'' := abs_add_le (r^2/4) (-((r-r⁻¹)*Real.arctan r))
    rw [← sub_eq_add_neg] at hh hh''
    rw [abs_neg,abs_one] at hh
    rw [abs_of_nonneg hL0] at hh'
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ r^2/4)] at hh''
    nlinarith only [hh,hh',hh'',hterm,hL,sq_nonneg r]
  rw [r97B,Function.update_of_ne hrp.ne',abs_mul,abs_of_nonneg (bubble_nonneg r)]
  calc
    _ ≤ bubble r*(2*(1+r^2)) := mul_le_mul_of_nonneg_left hs (bubble_nonneg r)
    _ = 2*(bubble r+(r*bubble r)*r) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (radius_mul_bubble_le_one hrp.le) hrp.le
      linarith [bubble_le_one r]

#print axioms r108_B_continuous
#print axioms r108_B_linear_bound
end HBL.V7.Item50
end

/-! A local-uniform perturbation estimate for the original nonlinearity:
the remote density enters only through its total mass and the true kernel tail. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace HBL.V7.Item50
open HBL.Modulation.AffineTail (hartreeKappa)
open HBL.RegularRadiation (nearMass potential quarticDensity)

private def r109Cubic (z : ℂ) : ℂ := Complex.ofReal (‖z‖^2)*z

private theorem r109_cubic_difference (z w : ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖r109Cubic z - r109Cubic w‖ ≤ 3*M^2*‖z-w‖ := by
  have habs : |‖z‖^2-‖w‖^2| ≤ 2*M*‖z-w‖ := by
    rw [show ‖z‖^2-‖w‖^2 = (‖z‖+‖w‖)*(‖z‖-‖w‖) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖z‖+‖w‖)]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)
  have he : r109Cubic z-r109Cubic w =
      Complex.ofReal (‖z‖^2)*(z-w)+Complex.ofReal (‖z‖^2-‖w‖^2)*w := by
    unfold r109Cubic
    rw [Complex.ofReal_sub]
    ring
  rw [he]
  calc
    _ ≤ ‖Complex.ofReal (‖z‖^2)*(z-w)‖ + ‖Complex.ofReal (‖z‖^2-‖w‖^2)*w‖ := norm_add_le _ _
    _ ≤ M^2*‖z-w‖ + (2*M*‖z-w‖)*M := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖z‖)]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (norm_nonneg _))
        (mul_le_mul habs hw (norm_nonneg _) (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem r109_local_hartree_difference (v w : Item14.Field)
    (hv : Integrable (quarticDensity v)) (hw : Integrable (quarticDensity w))
    (M δ A L : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hL : A < L)
    (hbv : ∀ x, ‖v x‖ ≤ M) (hbw : ∀ x, ‖w x‖ ≤ M)
    (hlocal : ∀ y ∈ closedBall (0 : Item14.X) L, ‖v y-w y‖ ≤ δ)
    (x : Item14.X) (hx : ‖x‖ ≤ A) :
    let Bv := ∫ y : Item14.X, ‖quarticDensity v y‖
    let Bw := ∫ y : Item14.X, ‖quarticDensity w y‖
    let R := (nearMass + (volume : Measure Item14.X).real (closedBall 0 L))*(4*M^3*δ) +
      ((L-A)^2)⁻¹*(Bv+Bw)
    ‖Item14.hartree v x - Item14.hartree w x‖ ≤
      |hartreeKappa| * (R*M^3+(nearMass*M^4+Bw)*(3*M^2*δ)) := by
  let pv := potential (quarticDensity v) x
  let pw := potential (quarticDensity w) x
  have hρv (y : Item14.X) : ‖quarticDensity v y‖ ≤ M^4 := by
    simpa only [quarticDensity,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ ‖v y‖^4)] using
      pow_le_pow_left₀ (norm_nonneg _) (hbv y) 4
  have hρw (y : Item14.X) : ‖quarticDensity w y‖ ≤ M^4 := by
    simpa only [quarticDensity,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ ‖w y‖^4)] using
      pow_le_pow_left₀ (norm_nonneg _) (hbw y) 4
  have hρd (y : Item14.X) (hy : y ∈ closedBall (0:Item14.X) L) :
      ‖quarticDensity v y-quarticDensity w y‖ ≤ 4*M^3*δ := by
    unfold quarticDensity
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (2*M^2)*(‖v y‖+‖w y‖)*‖v y-w y‖ :=
        HBL.RegularRadiation.quartic_difference _ _ M (hbv y) (hbw y)
      _ ≤ (2*M^2)*(2*M)*δ := by
        have hsum : ‖v y‖+‖w y‖ ≤ 2*M := by linarith [hbv y,hbw y]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity))
          (hlocal y hy) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hp := r94_local_potential_difference (quarticDensity v) (quarticDensity w) hv hw
    (M^4) (4*M^3*δ) A L (by positivity) (by positivity) hL
    (Eventually.of_forall hρv) (Eventually.of_forall hρw) hρd x hx
  have hpw := (HBL.RegularRadiation.potential_bound (quarticDensity w) hw (M^4)
    (by positivity) (Eventually.of_forall hρw) x).2
  have hc : ‖r109Cubic (v x)‖ ≤ M^3 := by
    rw [r109Cubic,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg ‖v x‖),← pow_succ]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbv x) 3
  have hx' : x ∈ closedBall (0:Item14.X) L := by
    rw [mem_closedBall,dist_zero_right]
    exact hx.trans hL.le
  have hcd := (r109_cubic_difference (v x) (w x) M hM (hbv x) (hbw x)).trans
    (mul_le_mul_of_nonneg_left (hlocal x hx') (by positivity))
  dsimp only
  rw [← r78_hartree_formula,← r78_hartree_formula]
  change ‖(hartreeKappa:ℂ)*pv*r109Cubic (v x)-(hartreeKappa:ℂ)*pw*r109Cubic (w x)‖ ≤ _
  rw [show (hartreeKappa:ℂ)*pv*r109Cubic (v x)-(hartreeKappa:ℂ)*pw*r109Cubic (w x) =
    (hartreeKappa:ℂ)*((pv-pw)*r109Cubic (v x)+pw*(r109Cubic (v x)-r109Cubic (w x))) by ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hp hc (norm_nonneg _) ((norm_nonneg _).trans hp))
    (mul_le_mul hpw hcd (norm_nonneg _) ((norm_nonneg _).trans hpw))

#print axioms r109_local_hartree_difference
end HBL.V7.Item50
end

/-! Exact physical-to-normalized residual scaling at the prescribed rate. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace HBL.V7.Item50

def r110RescaledResidual (τ : ℝ) (f : Item14.Field) : Item14.Field :=
  fun y => τ^5 • f (τ^2 • y)

theorem r110_l2_power_scaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) (hτ : 0 < τ) (k : ℕ) (f : Item14.X → E) :
    (∫ y : Item14.X, ‖(τ^k) • f ((τ^2) • y)‖^2) =
      ((τ^k)^2 * (τ^6)⁻¹)*(∫ x : Item14.X, ‖f x‖^2) := by
  simp only [norm_smul,Real.norm_of_nonneg (pow_nonneg hτ.le _),mul_pow]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg (volume : Measure Item14.X)
    (fun x => ‖f x‖^2) (τ^2) (hR := sq_nonneg τ)]
  have hd : Module.finrank ℝ Item14.X = 3 := by simp [Item14.X]
  rw [hd,smul_eq_mul,← pow_mul]
  ring

private theorem r110_grad_scale (τ : ℝ) (f : Item14.Field)
    (hf : Differentiable ℝ f) (y d : Item14.X) :
    fderiv ℝ (r110RescaledResidual τ f) y d = τ^7 • fderiv ℝ f (τ^2 • y) d := by
  let L : Item14.X →L[ℝ] Item14.X := τ^2 • ContinuousLinearMap.id ℝ Item14.X
  have h := (((hf (L y)).hasFDerivAt.comp y L.hasFDerivAt).const_smul (τ^5)).fderiv
  change fderiv ℝ (r110RescaledResidual τ f) y =
    τ^5 • (fderiv ℝ f (L y)).comp L at h
  rw [h]
  change τ^5 • fderiv ℝ f (τ^2 • y) (τ^2 • d) = _
  rw [map_smul,smul_smul,← pow_add]

theorem r110_gradient_squared_scaling (τ : ℝ) (hτ : 0 < τ) (f : Item14.Field)
    (hf : Differentiable ℝ f) (d : Item14.X) :
    (∫ y : Item14.X, ‖fderiv ℝ (r110RescaledResidual τ f) y d‖^2) =
      τ^8*(∫ x : Item14.X, ‖fderiv ℝ f x d‖^2) := by
  simp_rw [r110_grad_scale τ f hf]
  rw [r110_l2_power_scaling τ hτ 7 (fun x => fderiv ℝ f x d)]
  congr 1
  field_simp [hτ.ne']

private theorem r110_laplacian_scale (τ : ℝ) (hτ : 0 < τ) (f : Item14.Field)
    (hf : ContDiff ℝ 2 f) (y : Item14.X) :
    Laplacian.laplacian (r110RescaledResidual τ f) y =
      τ^9 • Laplacian.laplacian f (τ^2 • y) := by
  let g := Item14.scaled (τ^2) 0 f
  let L : Item14.X →L[ℝ] Item14.X := τ^2 • ContinuousLinearMap.id ℝ Item14.X
  have hg : ContDiff ℝ 2 g := by
    unfold g Item14.scaled
    change ContDiff ℝ 2 (fun x => (Item14.phase 0 * (Real.sqrt (τ^2) : ℂ)) * f (L x))
    exact contDiff_const.mul (hf.comp L.contDiff)
  have hphase : Item14.phase 0 = 1 := by simp [Item14.phase]
  have he : r110RescaledResidual τ f = (τ^4:ℝ) • g := by
    funext x
    simp only [r110RescaledResidual,g,Item14.scaled,hphase,one_mul,
      Real.sqrt_sq_eq_abs,abs_of_pos hτ,Pi.smul_apply,Complex.real_smul,Complex.ofReal_pow]
    ring
  rw [he,← Complex.coe_smul,InnerProductSpace.laplacian_smul ((τ^4:ℝ):ℂ) hg.contDiffAt,
    Item14.lap_scale _ _ _ hf]
  simp only [hphase,one_mul,Real.sqrt_sq_eq_abs,abs_of_pos hτ,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_pow]
  ring

theorem r110_laplacian_squared_scaling (τ : ℝ) (hτ : 0 < τ) (f : Item14.Field)
    (hf : ContDiff ℝ 2 f) :
    (∫ y : Item14.X, ‖Laplacian.laplacian (r110RescaledResidual τ f) y‖^2) =
      τ^12*(∫ x : Item14.X, ‖Laplacian.laplacian f x‖^2) := by
  simp_rw [r110_laplacian_scale τ hτ f hf]
  rw [r110_l2_power_scaling τ hτ 9 (Laplacian.laplacian f)]
  congr 1
  field_simp [hτ.ne']

theorem r110_fixed_rate_residual_identity (T t : ℝ) (ht : t < T)
    (v : Item14.Flow) (y : Item14.X)
    (hv : Item14.JointRegular v (Item14.clock T (3/2) t) y)
    (hv2 : ContDiff ℝ 2 (v (Item14.clock T (3/2) t))) :
    r110RescaledResidual (T-t) (Item14.physicalResidual (Item14.lift T (3/2) 0 v) t) y =
      Item14.normalizedResidual (3/2) 0 v (Item14.clock T (3/2) t) y := by
  let τ := T-t
  have hτ : 0 < τ := sub_pos.mpr ht
  have hScale : Item14.scale T (3/2) t = (τ^2)⁻¹ := by
    unfold Item14.scale
    rw [show -(1/2+(3/2):ℝ) = -2 by norm_num,Real.rpow_neg hτ.le,Real.rpow_two]
  have hx : Item14.scale T (3/2) t • (τ^2 • y) = y := by
    rw [hScale,inv_smul_smul₀ (pow_ne_zero 2 hτ.ne')]
  change τ^5 • Item14.physicalResidual (Item14.lift T (3/2) 0 v) t (τ^2 • y) = _
  have hphase : Item14.phase (Item14.angle T 0 t) = 1 := by simp [Item14.angle,Item14.phase]
  rw [Item14.residual_identity T (3/2) 0 t v _ (by norm_num) ht (by rwa [hx]) hv2,hx,
    hScale,hphase,one_mul,Real.sqrt_inv,Real.sqrt_sq_eq_abs,abs_of_pos hτ,Complex.real_smul]
  push_cast
  field_simp [show (τ:ℂ) ≠ 0 by exact_mod_cast hτ.ne']

#print axioms r110_gradient_squared_scaling
#print axioms r110_laplacian_squared_scaling
#print axioms r110_fixed_rate_residual_identity
end HBL.V7.Item50
end

/-! A genuinely negative radial trial field of finite physical L² norm,
obtained from the actual Hessian mode and dense physical gradient core. -/
noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology
namespace HBL.V7.Item50
open HBL.L2Kernel HBL.Modulation HBL.Modulation.Monopole HBL.V7.Original10 HBL.V7.Original10Physical

theorem r111_negative_physical_trial :
    ∃ f : PhysicalGradientCore,
      realPhysicalForm (f : PhysicalRadialEnergyCompletion) < 0 ∧
      MemLp (physicalRadial3_radialLift f) 2 (volume : Measure PhysicalRadialSpace3) := by
  let Q : FullRadialEnergyL2 → ℝ := fun q => inner ℝ (weightedVolterraAPlus q) q
  have hQc : Continuous Q := weightedVolterraAPlus.continuous.inner continuous_id
  let u := weightedVolterraSineMode 0
  have hnorm : ‖u‖ = 1 := weightedVolterraSineMode_orthonormal.norm_eq_one 0
  have hneg : Q u < 0 := by
    change inner ℝ (weightedVolterraAPlus (weightedVolterraSineMode 0))
      (weightedVolterraSineMode 0) < 0
    rw [weightedVolterraAPlus_negative_sineMode,real_inner_smul_left,real_inner_self_eq_norm_sq]
    change -6*‖u‖^2 < 0
    rw [hnorm]
    norm_num
  let U := {q | Q q < 0}
  have hU : IsOpen U := isOpen_lt hQc continuous_const
  obtain ⟨f,hf⟩ := physicalEnergySurjectivity_certified.1.exists_mem_open hU ⟨u,hneg⟩
  have hef := physicalEnergyCompletion_certified.2.2.1 f
  refine ⟨f,?_ ,?_⟩
  · have hform : realPhysicalForm (f : PhysicalRadialEnergyCompletion) =
        (4*Real.pi)*Q (physicalCoreCoordinate f) := by
      rw [physical_form_eq,radialRealForm,completedRadialTwoChannelForm,hef]
      simp only [map_zero,inner_zero_right,add_zero,Q]
    rw [hform]
    exact mul_neg_of_pos_of_neg (by positivity) hf
  · have hdata : ContDiff ℝ 1 (f : ℝ → ℝ) ∧
        ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R ≤ r → f r = 0 := Subtype.property f
    have hc : Continuous (physicalRadial3_radialLift f) := hdata.1.continuous.comp continuous_norm
    obtain ⟨R,hR,hfR⟩ := hdata.2
    have hs : HasCompactSupport (physicalRadial3_radialLift f) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:PhysicalRadialSpace3) R)
      intro x hx
      by_contra hn
      have hxr : R ≤ ‖x‖ := by
        have hxr' : R < ‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hn
        exact hxr'.le
      exact hx (hfR ‖x‖ hxr)
    exact hc.memLp_of_hasCompactSupport hs

#print axioms r111_negative_physical_trial
end HBL.V7.Item50
end

/-! Bounded H² states have a uniform physical modulus of continuity.
The modulus uses the same inverse Fourier representation as the PDE. -/
noncomputable section
open MeasureTheory Filter FourierTransform Metric
open scoped ENNReal BoundedContinuousFunction Topology RealInnerProductSpace
namespace HBL.V7.Item50

private def r112FrequencyWeight : H2 := r77_besselWeight_two.toLp r76BesselWeight

def r112Modulus (z : Item14.X) : ℝ :=
  ‖r86L1Product‖ * ‖r83Translate z r112FrequencyWeight-r112FrequencyWeight‖

theorem r112_modulus_continuous : Continuous r112Modulus := by
  unfold r112Modulus
  exact (((r83_translate_continuous _).sub continuous_const).norm).const_mul _

theorem r112_modulus_zero : r112Modulus 0 = 0 := by
  have hz : r83Translate (0:Item14.X) r112FrequencyWeight = r112FrequencyWeight := by
    apply Lp.ext
    filter_upwards [r83_translate_ae 0 r112FrequencyWeight] with ξ hξ
    rw [hξ]
    simp [r83ShiftPhase]
  rw [r112Modulus,hz,sub_self,norm_zero,mul_zero]

private def r112Phase (x ξ : Item14.X) : ℂ :=
  Complex.exp (Complex.ofReal (2 * Real.pi * inner ℝ ξ x) * Complex.I)

private theorem r112_phase_norm (x ξ : Item14.X) : ‖r112Phase x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem r112_phase_add (x y ξ : Item14.X) :
    r112Phase x ξ = r112Phase y ξ*r83ShiftPhase (y-x) ξ := by
  unfold r112Phase r83ShiftPhase
  rw [← Complex.exp_add]
  congr 1
  simp only [inner_sub_right,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  ring

set_option maxHeartbeats 1700000 in
theorem r112_physical_modulus (v : H2) (x y : Item14.X) :
    ‖r77PhysicalContinuous v x-r77PhysicalContinuous v y‖ ≤ r112Modulus (y-x)*‖v‖ := by
  let w := r112FrequencyWeight
  let a := r83Translate (y-x) w-w
  let b := r86L1Product a v
  let g : Item14.X → ℂ := r77FrequencyL1 v
  have hp (z : Item14.X) : Continuous (r112Phase z) := by unfold r112Phase; fun_prop
  have hi (z : Item14.X) : Integrable (fun ξ : Item14.X => r112Phase z ξ*g ξ) := by
    refine (L1.integrable_coeFn (r77FrequencyL1 v)).norm.mono'
      ((hp z).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (r77FrequencyL1 v))) ?_
    filter_upwards with ξ
    change ‖r112Phase z ξ*g ξ‖ ≤ ‖g ξ‖
    rw [norm_mul,r112_phase_norm,one_mul]
  have hpv (z : Item14.X) : r77PhysicalContinuous v z = ∫ ξ : Item14.X, r112Phase z ξ*g ξ := by
    simp only [r77PhysicalContinuous,ContinuousLinearMap.comp_apply,
      Real.Lp.fourierTransformInvCLM_apply,Real.Lp.fourierTransformInv_apply,
      Real.fourierInv_eq',r112Phase,smul_eq_mul,g]
  have he : r77PhysicalContinuous v x-r77PhysicalContinuous v y =
      ∫ ξ : Item14.X, r112Phase y ξ*b ξ := by
    rw [hpv x,hpv y,← integral_sub (hi x) (hi y)]
    apply integral_congr_ae
    filter_upwards [r80_frequency_ae v,Lp.coeFn_sub (r83Translate (y-x) w) w,
      r83_translate_ae (y-x) w,r77_besselWeight_two.coeFn_toLp,
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) a v] with ξ h₁ h₂ h₃ h₄ h₅
    change w ξ = r76BesselWeight ξ at h₄
    change r112Phase x ξ*r77FrequencyL1 v ξ-r112Phase y ξ*r77FrequencyL1 v ξ =
      r112Phase y ξ*((ContinuousLinearMap.mul ℂ ℂ).holder 1 a v) ξ
    rw [h₁,h₅]
    change _ = r112Phase y ξ*(a ξ*v ξ)
    rw [show a ξ = (r83Translate (y-x) w-w : H2) ξ from rfl,h₂,Pi.sub_apply,h₃,h₄,r112_phase_add x y ξ]
    ring
  rw [he,r112Modulus]
  calc
    _ ≤ ∫ ξ : Item14.X, ‖r112Phase y ξ*b ξ‖ := norm_integral_le_integral_norm _
    _ = ‖b‖ := by simp_rw [norm_mul,r112_phase_norm,one_mul,L1.norm_eq_integral_norm]
    _ ≤ ‖r86L1Product‖ * ‖a‖ * ‖v‖ := (r86L1Product.le_opNorm₂ a v)
    _ = _ := rfl

theorem r112_uniform_physical_continuity (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : H2) (x y : Item14.X),
      ‖v‖ ≤ R → ‖x-y‖ < δ → ‖r77PhysicalContinuous v x-r77PhysicalContinuous v y‖ < ε := by
  have hc : ContinuousAt (fun z : Item14.X => r112Modulus z*R) 0 :=
    (r112_modulus_continuous.mul_const R).continuousAt
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ,hδ,?_⟩
  intro v x y hv hxy
  have hd := h (x := y-x) (by simpa only [dist_zero_right,norm_sub_rev] using hxy)
  have hm : 0 ≤ r112Modulus (y-x) := by unfold r112Modulus; positivity
  refine (r112_physical_modulus v x y).trans_lt
    ((mul_le_mul_of_nonneg_left hv hm).trans_lt ?_)
  simpa only [dist_eq_norm,r112_modulus_zero,zero_mul,sub_zero,Real.norm_of_nonneg (mul_nonneg hm hR)] using hd

#print axioms r112_physical_modulus
#print axioms r112_uniform_physical_continuity
end HBL.V7.Item50
end

/-! Compactness of the genuine physical H² trajectory on a fixed compact
observation set with its uniform topology. -/
noncomputable section
open Set Filter Metric
open scoped BoundedContinuousFunction
namespace HBL.V7.Item50

def r113RestrictPhysical (K : Set Item14.X) (v : H2) : K →ᵇ ℂ :=
  (r77PhysicalContinuous v).compContinuous ⟨Subtype.val,continuous_subtype_val⟩

theorem r113_local_H2_compact (K : Set Item14.X) (hK : IsCompact K)
    (R : ℝ) (hR : 0 ≤ R) :
    IsCompact (closure (r113RestrictPhysical K '' closedBall (0:H2) R)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A := r113RestrictPhysical K '' closedBall (0:H2) R
  let B := ‖r77PhysicalContinuous‖*R
  have hvnorm (v : H2) (hv : v ∈ closedBall (0:H2) R) : ‖v‖ ≤ R := by
    simpa only [mem_closedBall,dist_zero_right] using hv
  have htarget (f : K →ᵇ ℂ) (x : K) (hf : f ∈ A) : f x ∈ closedBall (0:ℂ) B := by
    obtain ⟨v,hv,rfl⟩ := hf
    change r77PhysicalContinuous v x ∈ closedBall (0:ℂ) B
    rw [mem_closedBall,dist_zero_right]
    exact ((r77PhysicalContinuous v).norm_coe_le_norm x).trans
      (((r77PhysicalContinuous).le_opNorm v).trans
        (mul_le_mul_of_nonneg_left (hvnorm v hv) (norm_nonneg _)))
  have hu : UniformEquicontinuous (fun f : A => fun x : K => (f : K →ᵇ ℂ) x) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := r112_uniform_physical_continuity R ε hR hε
    refine ⟨δ,hδ,?_⟩
    intro x y hxy f
    obtain ⟨v,hv,he⟩ := f.property
    rw [← he,dist_eq_norm]
    exact h v x y (hvnorm v hv) (by
      change dist (x : Item14.X) (y : Item14.X) < δ at hxy
      simpa only [dist_eq_norm] using hxy)
  exact BoundedContinuousFunction.arzela_ascoli (closedBall (0:ℂ) B) (isCompact_closedBall _ _) A
    htarget hu.equicontinuous

#print axioms r113_local_H2_compact
end HBL.V7.Item50
end


/-! Explicit coefficient identities for the forced similarity equation
at the prescribed Hartree rate. -/
noncomputable section
open Complex
namespace HBL.V7.Item50

def r147SimilarityP (y : ℝ) : ℂ :=
  (y:ℂ)⁻¹+(3*I/2)*(y:ℂ)-(1/4)*(y:ℂ)^3-(I/120)*(y:ℂ)^5

private def r147P1 (y : ℝ) : ℂ :=
  -((y:ℂ)^2)⁻¹+3*I/2-(3/4)*(y:ℂ)^2-(I/24)*(y:ℂ)^4

private def r147P2 (y : ℝ) : ℂ :=
  2*((y:ℂ)^3)⁻¹-(3/2)*(y:ℂ)-(I/6)*(y:ℂ)^3

def r147SimilarityS (y : ℝ) : ℂ :=
  (y:ℂ)⁻¹+(12*I/5)*(y:ℂ)+(43/20)*(y:ℂ)^3+
    (161*I/300)*(y:ℂ)^5-(109/1200)*(y:ℂ)^7-
    (7*I/1200)*(y:ℂ)^9+(1/4800)*(y:ℂ)^11

private def r147S1 (y : ℝ) : ℂ :=
  -((y:ℂ)^2)⁻¹+12*I/5+(129/20)*(y:ℂ)^2+
    (161*I/60)*(y:ℂ)^4-(763/1200)*(y:ℂ)^6-
    (21*I/400)*(y:ℂ)^8+(11/4800)*(y:ℂ)^10

def r147SimilarityG (y : ℝ) : ℂ :=
  -((y:ℂ)^3)⁻¹-2*I*(y:ℂ)⁻¹+2*(y:ℂ)+(I/4)*(y:ℂ)^3-(1/80)*(y:ℂ)^5

def r147SimilarityOp (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  deriv (deriv f) y+(2/(y:ℂ)+I*(y:ℂ)/2)*deriv f y-(5*I/2)*f y

private theorem r147_cast_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
  simpa only [id] using (hasDerivAt_id' (x:ℂ)).comp_ofReal

private theorem r147_pow_deriv (x : ℝ) (n : ℕ) :
    HasDerivAt (fun y : ℝ => (y:ℂ)^n) ((n:ℂ)*(x:ℂ)^(n-1)) x := by
  simpa only [mul_one] using (r147_cast_deriv x).fun_pow n

private theorem r147_inv_deriv (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y:ℂ)⁻¹) (-((x:ℂ)^2)⁻¹) x := by
  simpa only [neg_div,one_div] using
    (r147_cast_deriv x).fun_inv (Complex.ofReal_ne_zero.mpr hx)

private theorem r147_P_deriv (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt r147SimilarityP (r147P1 x) x := by
  unfold r147SimilarityP r147P1
  apply ((((r147_inv_deriv x hx).add ((r147_cast_deriv x).const_mul (3*I/2))).sub
    ((r147_pow_deriv x 3).const_mul (1/4))).sub
    ((r147_pow_deriv x 5).const_mul (I/120))).congr_deriv
  norm_num
  ring

private theorem r147_P_second (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt r147P1 (r147P2 x) x := by
  have hn : (x:ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx)
  have hi := ((r147_pow_deriv x 2).inv hn).neg
  unfold r147P1 r147P2
  apply (((hi.add_const (3*I/2)).sub ((r147_pow_deriv x 2).const_mul (3/4))).sub
    ((r147_pow_deriv x 4).const_mul (I/24))).congr_deriv
  norm_num
  field_simp [Complex.ofReal_ne_zero.mpr hx]
  ring

private theorem r147_S_deriv (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt r147SimilarityS (r147S1 x) x := by
  unfold r147SimilarityS r147S1
  have h1 := (r147_inv_deriv x hx).add ((r147_cast_deriv x).const_mul (12*I/5))
  have h2 := (h1.add ((r147_pow_deriv x 3).const_mul (43/20))).add
    ((r147_pow_deriv x 5).const_mul (161*I/300))
  have h3 := (h2.sub ((r147_pow_deriv x 7).const_mul (109/1200))).sub
    ((r147_pow_deriv x 9).const_mul (7*I/1200))
  apply (h3.add ((r147_pow_deriv x 11).const_mul (1/4800))).congr_deriv
  norm_num
  ring

theorem r147_similarity_homogeneous (y : ℝ) (hy : 0 < y) :
    r147SimilarityOp r147SimilarityP y = 0 := by
  have h₁ := r147_P_deriv y hy.ne'
  have h₂ : HasDerivAt (deriv r147SimilarityP) (r147P2 y) y := by
    apply (r147_P_second y hy.ne').congr_of_eventuallyEq
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi (show y ∈ Set.Ioi (0:ℝ) from hy)] with x hx
    exact (r147_P_deriv x (ne_of_gt hx)).deriv
  unfold r147SimilarityOp
  rw [h₁.deriv,h₂.deriv]
  unfold r147SimilarityP r147P1 r147P2
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  ring_nf
  simp [Complex.I_sq]

theorem r147_similarity_source_primitive (y : ℝ) (hy : 0 < y) :
    (y:ℂ)^2*r147SimilarityP y*r147SimilarityG y =
      deriv r147SimilarityS y+I*(y:ℂ)/2*r147SimilarityS y-32*I/5 := by
  rw [(r147_S_deriv y hy.ne').deriv]
  unfold r147SimilarityS r147S1 r147SimilarityP r147SimilarityG
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  ring_nf
  simp [Complex.I_sq]
  ring

theorem r147_similarity_P_ne_zero {y : ℝ} (hy : 0 < y) : r147SimilarityP y ≠ 0 := by
  intro h
  have hpoly : (y:ℂ)*r147SimilarityP y =
      (1-y^4/4 : ℝ)+(3*y^2/2-y^6/120 : ℝ)*I := by
    unfold r147SimilarityP
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
    ring
  rw [h,mul_zero] at hpoly
  have hRe := congrArg Complex.re hpoly
  have hIm := congrArg Complex.im hpoly
  simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,-Complex.ofReal_pow] at hRe hIm
  have h4 : y^4 = 4 := by linarith
  have h6 : y^6 = 4*y^2 := by
    calc
      _ = y^4*y^2 := by ring
      _ = _ := by rw [h4]
  rw [h6] at hIm
  nlinarith [sq_pos_of_pos hy]

#print axioms r147_similarity_homogeneous
#print axioms r147_similarity_source_primitive
#print axioms r147_similarity_P_ne_zero
end HBL.V7.Item50
end


/-! The forced similarity correction constructed by the actual Fresnel
primitive and a second single-variable integral. -/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology Interval
namespace HBL.V7.Item50

private def r148SimilarityPhase (s : ℝ) : ℂ := I/4*(s:ℂ)^2

def r148SimilarityExpo (s : ℝ) : ℂ := Complex.exp (r148SimilarityPhase s)

def r148Fresnel (s : ℝ) : ℂ := ∫ x in (0:ℝ)..s, r148SimilarityExpo x

private def r148FresnelMinus (s : ℝ) : ℂ := Complex.exp (-r148SimilarityPhase s)

private def r148SimilarityJ (s : ℝ) : ℂ := (s:ℂ)^2*(r147SimilarityP s)^2

private def r148SimilarityJ1 (s : ℝ) : ℂ :=
  2*(s:ℂ)*(r147SimilarityP s)^2+
    2*(s:ℂ)^2*r147SimilarityP s*r147P1 s

private def r148Numerator (m s : ℝ) : ℂ :=
  (m:ℂ)*(r147SimilarityS s-(32*I/5)*(r148FresnelMinus s*r148Fresnel s))

private def r148Numerator1 (m s : ℝ) : ℂ :=
  (m:ℂ)*(r147S1 s-(32*I/5)*
    ((-I*(s:ℂ)/2*r148FresnelMinus s)*r148Fresnel s+1))

def r148SimilaritySlope (m s : ℝ) : ℂ := r148Numerator m s/r148SimilarityJ s

private def r148SimilaritySlope1 (m s : ℝ) : ℂ :=
  (r148Numerator1 m s*r148SimilarityJ s-r148Numerator m s*r148SimilarityJ1 s)/
    (r148SimilarityJ s)^2

def r148SimilarityPrimitive (m : ℝ) (C : ℂ) (s : ℝ) : ℂ :=
  C+∫ y in (1:ℝ)..s, r148SimilaritySlope m y

def r148SimilarityCorrection (m : ℝ) (C : ℂ) (s : ℝ) : ℂ :=
  r147SimilarityP s*r148SimilarityPrimitive m C s

private theorem r148_exp_continuous : Continuous r148SimilarityExpo := by
  unfold r148SimilarityExpo r148SimilarityPhase
  fun_prop

private theorem r148_fresnel_deriv (y : ℝ) :
    HasDerivAt r148Fresnel (r148SimilarityExpo y) y := by
  exact intervalIntegral.integral_hasDerivAt_right
    (r148_exp_continuous.intervalIntegrable 0 y)
    (r148_exp_continuous.stronglyMeasurableAtFilter volume (𝓝 y))
    r148_exp_continuous.continuousAt

private theorem r148_exp_minus_deriv (y : ℝ) :
    HasDerivAt r148FresnelMinus (-I*(y:ℂ)/2*r148FresnelMinus y) y := by
  unfold r148FresnelMinus r148SimilarityPhase
  apply (((r147_pow_deriv y 2).const_mul (I/4)).neg.cexp).congr_deriv
  norm_num
  ring

private theorem r148_exp_mul (y : ℝ) :
    r148FresnelMinus y*r148SimilarityExpo y = 1 := by
  rw [r148FresnelMinus,r148SimilarityExpo,← Complex.exp_add,neg_add_cancel,Complex.exp_zero]

private theorem r148_numerator_deriv (m y : ℝ) (hy : 0 < y) :
    HasDerivAt (r148Numerator m) (r148Numerator1 m y) y := by
  unfold r148Numerator r148Numerator1
  have h := ((r148_exp_minus_deriv y).mul (r148_fresnel_deriv y)).const_mul (32*I/5)
  apply (((r147_S_deriv y hy.ne').sub h).const_mul (m:ℂ)).congr_deriv
  rw [r148_exp_mul]

private theorem r148_J_deriv (y : ℝ) (hy : 0 < y) :
    HasDerivAt r148SimilarityJ (r148SimilarityJ1 y) y := by
  unfold r148SimilarityJ r148SimilarityJ1
  apply ((r147_pow_deriv y 2).mul ((r147_P_deriv y hy.ne').pow 2)).congr_deriv
  norm_num
  ring

private theorem r148_J_ne (y : ℝ) (hy : 0 < y) :
    r148SimilarityJ y ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy.ne'))
    (pow_ne_zero _ (r147_similarity_P_ne_zero hy))

private theorem r148_slope_deriv (m y : ℝ) (hy : 0 < y) :
    HasDerivAt (r148SimilaritySlope m) (r148SimilaritySlope1 m y) y :=
  (r148_numerator_deriv m y hy).div (r148_J_deriv y hy) (r148_J_ne y hy)

private theorem r148_primitive_deriv (m : ℝ) (C : ℂ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (r148SimilarityPrimitive m C) (r148SimilaritySlope m y) y := by
  have hc : ContinuousAt (r148SimilaritySlope m) y := (r148_slope_deriv m y hy).continuousAt
  have hci : ContinuousOn (r148SimilaritySlope m) [[(1:ℝ),y]] := by
    intro t ht
    have hp : 0 < t := by
      rcases mem_uIcc.mp ht with ht | ht
      · exact zero_lt_one.trans_le ht.1
      · exact hy.trans_le ht.1
    exact (r148_slope_deriv m t hp).continuousAt.continuousWithinAt
  exact (intervalIntegral.integral_hasDerivAt_right hci.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx => (r148_slope_deriv m x hx).continuousAt) y hy) hc).const_add C

private theorem r148_numerator_transport (m y : ℝ) (hy : 0 < y) :
    r148Numerator1 m y+I*(y:ℂ)/2*r148Numerator m y =
      (m:ℂ)*(y:ℂ)^2*r147SimilarityP y*r147SimilarityG y := by
  calc
    _ = (m:ℂ)*(deriv r147SimilarityS y+I*(y:ℂ)/2*r147SimilarityS y-32*I/5) := by
      rw [(r147_S_deriv y hy.ne').deriv]
      unfold r148Numerator r148Numerator1
      ring
    _ = _ := by rw [← r147_similarity_source_primitive y hy]; ring

private theorem r148_slope_transport (m y : ℝ) (hy : 0 < y) :
    r147SimilarityP y*r148SimilaritySlope1 m y+
      (2*r147P1 y+(2/(y:ℂ)+I*(y:ℂ)/2)*r147SimilarityP y)*r148SimilaritySlope m y =
      (m:ℂ)*r147SimilarityG y := by
  have hz : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  let a : ℂ := (y:ℂ)^2*r147SimilarityP y
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) (r147_similarity_P_ne_zero hy)
  apply mul_left_cancel₀ ha
  have h1 : r148SimilarityJ y*r148SimilaritySlope1 m y+
      (r148SimilarityJ1 y+I*(y:ℂ)/2*r148SimilarityJ y)*r148SimilaritySlope m y =
      r148Numerator1 m y+I*(y:ℂ)/2*r148Numerator m y := by
    unfold r148SimilaritySlope r148SimilaritySlope1
    field_simp [r148_J_ne y hy]
    ring
  calc
    _ = r148SimilarityJ y*r148SimilaritySlope1 m y+
          (r148SimilarityJ1 y+I*(y:ℂ)/2*r148SimilarityJ y)*r148SimilaritySlope m y := by
      dsimp [a,r148SimilarityJ,r148SimilarityJ1]
      field_simp [hz]
      ring
    _ = r148Numerator1 m y+I*(y:ℂ)/2*r148Numerator m y := h1
    _ = a*((m:ℂ)*r147SimilarityG y) := by
      rw [r148_numerator_transport m y hy]
      dsimp [a]
      ring

/-- This explicit radial row solves the full forced positive similarity
equation from the Hartree transition, with its integration constant left
available for matching at the inner endpoint. -/
theorem r148_actual_similarity_equation (m : ℝ) (C : ℂ) (y : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ (r148SimilarityCorrection m C) y ∧
    DifferentiableAt ℝ (deriv (r148SimilarityCorrection m C)) y ∧
    r147SimilarityOp (r148SimilarityCorrection m C) y = (m:ℂ)*r147SimilarityG y := by
  let U := r148SimilarityPrimitive m C
  let p := r147SimilarityP
  let q := r148SimilaritySlope m
  have h1 (x : ℝ) (hx : 0 < x) : HasDerivAt (r148SimilarityCorrection m C)
      (r147P1 x*U x+p x*q x) x :=
    (r147_P_deriv x hx.ne').mul (r148_primitive_deriv m C x hx)
  have h2 : HasDerivAt (deriv (r148SimilarityCorrection m C))
      (r147P2 y*U y+2*r147P1 y*q y+p y*r148SimilaritySlope1 m y) y := by
    have hk := ((r147_P_second y hy.ne').mul (r148_primitive_deriv m C y hy)).add
      ((r147_P_deriv y hy.ne').mul (r148_slope_deriv m y hy))
    have hk' : HasDerivAt (fun x => r147P1 x*U x+p x*q x)
        (r147P2 y*U y+2*r147P1 y*q y+p y*r148SimilaritySlope1 m y) y :=
      hk.congr_deriv (by dsimp [U,p,q]; ring)
    apply hk'.congr_of_eventuallyEq
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi (show y ∈ Ioi (0:ℝ) from hy)] with x hx
    exact (h1 x hx).deriv
  refine ⟨(h1 y hy).differentiableAt,h2.differentiableAt,?_⟩
  have hp2 : HasDerivAt (deriv p) (r147P2 y) y := by
    apply (r147_P_second y hy.ne').congr_of_eventuallyEq
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi (show y ∈ Ioi (0:ℝ) from hy)] with x hx
    exact (r147_P_deriv x (ne_of_gt hx)).deriv
  have hp := r147_similarity_homogeneous y hy
  change r147SimilarityOp p y = 0 at hp
  rw [r147SimilarityOp,(r147_P_deriv y hy.ne').deriv,hp2.deriv] at hp
  have hq := r148_slope_transport m y hy
  unfold r147SimilarityOp
  rw [h2.deriv,(h1 y hy).deriv]
  change r147P2 y*U y+2*r147P1 y*q y+p y*r148SimilaritySlope1 m y+
      (2/(y:ℂ)+I*(y:ℂ)/2)*(r147P1 y*U y+p y*q y)-(5*I/2)*(p y*U y) = _
  calc
    _ = U y*(r147P2 y+(2/(y:ℂ)+I*(y:ℂ)/2)*r147P1 y-(5*I/2)*p y)+
        (p y*r148SimilaritySlope1 m y+
          (2*r147P1 y+(2/(y:ℂ)+I*(y:ℂ)/2)*p y)*q y) := by ring
    _ = _ := by rw [hp,mul_zero,zero_add]; exact hq

#print axioms r148_actual_similarity_equation
end HBL.V7.Item50
end


/-! Uniform Fresnel bounds at both endpoints of the actual similarity
coordinate. -/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology Interval
namespace HBL.V7.Item50

private theorem r149_exp_norm (y : ℝ) : ‖r148SimilarityExpo y‖ = 1 := by
  rw [r148SimilarityExpo,Complex.norm_exp]
  simp [r148SimilarityPhase,← Complex.ofReal_pow,Complex.mul_re]

private theorem r149_phase_norm (y : ℝ) : ‖r148SimilarityPhase y‖ = y^2/4 := by
  rw [r148SimilarityPhase,norm_mul,norm_div,Complex.norm_I,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  norm_num
  ring

theorem r149_fresnel_local (y : ℝ) (hy : 0 ≤ y) : ‖r148Fresnel y‖ ≤ y := by
  unfold r148Fresnel
  refine (intervalIntegral.norm_integral_le_integral_norm hy).trans_eq ?_
  simp_rw [r149_exp_norm]
  simp

theorem r149_fresnel_expansion (y : ℝ) (hy : 0 ≤ y) (h₁ : y ≤ 1) :
    ‖r148Fresnel y-(y:ℂ)‖ ≤ y^3/6 := by
  have hconst : IntervalIntegrable (fun _ : ℝ => (1:ℂ)) volume 0 y :=
    continuous_const.intervalIntegrable _ _
  have hs : (∫ t in (0:ℝ)..y, (1:ℂ)) = (y:ℂ) := by simp
  rw [r148Fresnel,← hs,← intervalIntegral.integral_sub (r148_exp_continuous.intervalIntegrable _ _) hconst]
  have hp : Continuous (fun x : ℝ => x^2/2) := by fun_prop
  have hnorm : Continuous (fun x : ℝ => ‖r148SimilarityExpo x-1‖) :=
    (r148_exp_continuous.sub continuous_const).norm
  have hle : ∀ x ∈ Icc (0:ℝ) y, ‖r148SimilarityExpo x-1‖ ≤ x^2/2 := by
    intro x hx
    have h0 : 0 ≤ x := hx.1
    have hm : x ≤ 1 := hx.2.trans h₁
    have hsmall : ‖r148SimilarityPhase x‖ ≤ 1 := by
      rw [r149_phase_norm]
      nlinarith only [mul_nonneg h0 (sub_nonneg.mpr hm),hm]
    unfold r148SimilarityExpo
    exact (Complex.norm_exp_sub_one_le hsmall).trans_eq (by rw [r149_phase_norm]; ring)
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x^3/6) (x^2/2) x := by
    apply (((hasDerivAt_id' x).pow 3).div_const (6:ℝ)).congr_deriv
    norm_num
    ring
  calc
    _ ≤ ∫ t in (0:ℝ)..y, ‖r148SimilarityExpo t-1‖ :=
      intervalIntegral.norm_integral_le_integral_norm hy
    _ ≤ ∫ t in (0:ℝ)..y, t^2/2 :=
      intervalIntegral.integral_mono_on hy (hnorm.intervalIntegrable _ _)
        (hp.intervalIntegrable _ _) hle
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (hp.intervalIntegrable _ _)]
      norm_num

private def r149FresnelBoundary (y : ℝ) : ℂ :=
  (2/I)*r148SimilarityExpo y*(y:ℂ)⁻¹

private def r149FresnelCorrection (y : ℝ) : ℂ :=
  (2/I)*r148SimilarityExpo y*((y:ℂ)^2)⁻¹

private theorem r149_boundary_deriv (y : ℝ) (hy : 0 < y) :
    HasDerivAt r149FresnelBoundary (r148SimilarityExpo y-r149FresnelCorrection y) y := by
  have hE : HasDerivAt r148SimilarityExpo (I*(y:ℂ)/2*r148SimilarityExpo y) y := by
    unfold r148SimilarityExpo r148SimilarityPhase
    apply (((r147_pow_deriv y 2).const_mul (I/4)).cexp).congr_deriv
    norm_num
    ring
  unfold r149FresnelBoundary r149FresnelCorrection
  apply ((hE.const_mul (2/I)).mul (r147_inv_deriv y hy.ne')).congr_deriv
  field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr hy.ne']
  ring

private theorem r149_boundary_norm (y : ℝ) (hy : 0 < y) : ‖r149FresnelBoundary y‖ = 2/y := by
  rw [r149FresnelBoundary,norm_mul,norm_mul,norm_div,Complex.norm_I,r149_exp_norm,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg hy.le]
  norm_num [div_eq_mul_inv]

private theorem r149_correction_norm (y : ℝ) (hy : 0 < y) :
    ‖r149FresnelCorrection y‖ = 2/y^2 := by
  rw [r149FresnelCorrection,norm_mul,norm_mul,norm_div,Complex.norm_I,r149_exp_norm,norm_inv,
    norm_pow,Complex.norm_real,Real.norm_of_nonneg hy.le]
  norm_num [div_eq_mul_inv]

theorem r149_fresnel_tail_bound (y : ℝ) (hy : 1 ≤ y) : ‖r148Fresnel y‖ ≤ 7 := by
  let C := r149FresnelCorrection
  let B := r149FresnelBoundary
  let E := r148SimilarityExpo
  have hE := r148_exp_continuous
  have hC : ContinuousOn C (Icc 1 y) := by
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans_le hx.1
    have h := ((r147_pow_deriv x 2).inv
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx'.ne'))).continuousAt
    exact ((hE.continuousAt.const_mul (2/I)).mul h).continuousWithinAt
  have hCi : IntervalIntegrable C volume 1 y := hC.intervalIntegrable_of_Icc hy
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := B) (f' := fun s => E s-C s) (a := (1:ℝ)) (b := y)
    (fun t ht => r149_boundary_deriv t
      (zero_lt_one.trans_le ((uIcc_of_le hy ▸ ht).1))) ((hE.intervalIntegrable _ _).sub hCi)
  rw [intervalIntegral.integral_sub (hE.intervalIntegrable _ _) hCi] at hEq
  have hCInt : ‖∫ x in (1:ℝ)..y, C x‖ ≤ 2 := by
    have he : (∫ x in (1:ℝ)..y, ‖C x‖) = ∫ x in (1:ℝ)..y, 2/x^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact r149_correction_norm x (zero_lt_one.trans_le ((uIcc_of_le hy ▸ hx).1))
    have hmain : (∫ x in (1:ℝ)..y, 2/x^2) = 2-2/y := by
      have hfun : ContinuousOn (fun x : ℝ => 2/x^2) (Icc 1 y) := by
        refine continuousOn_const.div (continuousOn_id.pow 2) ?_
        exact fun x hx => pow_ne_zero _ (zero_lt_one.trans_le hx.1).ne'
      have hderiv : ∀ x ∈ [[(1:ℝ),y]],
          HasDerivAt (fun s : ℝ => -2/s) (2/x^2) x := by
        intro x hx
        have hx' := (zero_lt_one.trans_le ((uIcc_of_le hy ▸ hx).1)).ne'
        convert (hasDerivAt_inv hx').const_mul (-2:ℝ) using 1 <;>
          simp [div_eq_mul_inv]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hfun.intervalIntegrable_of_Icc hy)]
      norm_num
      ring
    exact (intervalIntegral.norm_integral_le_integral_norm hy).trans
      (by
        rw [he,hmain]
        have hnonneg : 0 ≤ (2:ℝ)/y := by positivity
        linarith)
  have hBy : ‖B y‖ ≤ 2 := by
    rw [r149_boundary_norm y (zero_lt_one.trans_le hy)]
    exact (div_le_iff₀ (zero_lt_one.trans_le hy)).mpr (by linarith)
  have hB1 : ‖B 1‖ = 2 := by simp [B,r149_boundary_norm (1:ℝ) zero_lt_one]
  have heq : r148Fresnel y = r148Fresnel 1+(B y-B 1)+∫ x in (1:ℝ)..y, C x := by
    unfold r148Fresnel
    change (∫ x in (0:ℝ)..y, E x) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hE.intervalIntegrable 0 1)
      (hE.intervalIntegrable 1 y)]
    rw [← hEq]
    abel
  rw [heq]
  have h := (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans
      (add_le_add (r149_fresnel_local 1 zero_le_one)
        ((norm_sub_le _ _).trans (add_le_add hBy hB1.le)))) hCInt)
  norm_num at h
  exact h

#print axioms r149_fresnel_local
#print axioms r149_fresnel_expansion
#print axioms r149_fresnel_tail_bound
end HBL.V7.Item50
end


/-! Integrable correction to the logarithmic slope at the remote end
of the actual forced similarity row. -/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item50

private def r150ScaledP (s : ℝ) : ℂ :=
  (s:ℂ)^6+(3*I/2)*(s:ℂ)^4-(1/4)*(s:ℂ)^2-I/120

private def r150PRem (s : ℝ) : ℂ :=
  (s:ℂ)^4+(3*I/2)*(s:ℂ)^2-1/4

private def r150SRem (s : ℝ) : ℂ :=
  (s:ℂ)^10+(12*I/5)*(s:ℂ)^8+(43/20)*(s:ℂ)^6+
    (161*I/300)*(s:ℂ)^4-(109/1200)*(s:ℂ)^2-7*I/1200

private def r150Poly (s : ℝ) : ℂ :=
  r150SRem s+3*r150PRem s*(r150ScaledP s-I/120)

private theorem r150_scaledP_identity (y : ℝ) (hy : y ≠ 0) :
    r147SimilarityP y = (y:ℂ)^5*r150ScaledP y⁻¹ := by
  unfold r147SimilarityP r150ScaledP
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hy]

private theorem r150_scaledS_identity (y : ℝ) (hy : y ≠ 0) :
    r147SimilarityS y = (y:ℂ)^11*(1/4800+(y⁻¹:ℝ)^2*r150SRem y⁻¹) := by
  unfold r147SimilarityS r150SRem
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hy]
  ring

private theorem r150_scaledJ_identity (y : ℝ) (hy : y ≠ 0) :
    r148SimilarityJ y = (y:ℂ)^12*(r150ScaledP y⁻¹)^2 := by
  rw [r148SimilarityJ,r150_scaledP_identity y hy]
  ring

private theorem r150_constant_cancel (s : ℝ) :
    1/4800+(s:ℂ)^2*r150SRem s+3*(r150ScaledP s)^2 =
      (s:ℂ)^2*r150Poly s := by
  have hp : r150ScaledP s=(s:ℂ)^2*r150PRem s-I/120 := by
    unfold r150ScaledP r150PRem
    ring
  unfold r150Poly
  rw [hp]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem r150_similarity_slope_asymptotic_identity (m y : ℝ) (hy : 0 < y) :
    r148SimilaritySlope m y+(3*m:ℝ)/(y:ℂ) =
      (m:ℂ)*(((y:ℂ)⁻¹)^2*r150Poly y⁻¹-
        (32*I/5)*r148FresnelMinus y*r148Fresnel y*((y:ℂ)⁻¹)^11)/
        ((y:ℂ)*(r150ScaledP y⁻¹)^2) := by
  have hz : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp : r150ScaledP y⁻¹ ≠ 0 := by
    intro hp
    have h := r150_scaledP_identity y hy.ne'
    rw [hp,mul_zero] at h
    exact r147_similarity_P_ne_zero hy h
  let z : ℂ := y
  let A := r150ScaledP y⁻¹
  let U := (32*I/5)*r148FresnelMinus y*r148Fresnel y
  have hC : 1/4800+z⁻¹^2*r150SRem y⁻¹+3*A^2 = z⁻¹^2*r150Poly y⁻¹ := by
    simpa only [z,A,Complex.ofReal_inv] using r150_constant_cancel y⁻¹
  have hC' : 1/4800+z⁻¹^2*r150SRem y⁻¹-U*z⁻¹^11+3*A^2 =
      z⁻¹^2*r150Poly y⁻¹-U*z⁻¹^11 := by linear_combination hC
  have h : r148SimilaritySlope m y+((3*m:ℝ):ℂ)/z =
      (m:ℂ)*(1/4800+z⁻¹^2*r150SRem y⁻¹-U*z⁻¹^11+3*A^2)/(z*A^2) := by
    rw [r148SimilaritySlope,r148Numerator,r150_scaledJ_identity y hy.ne',
      r150_scaledS_identity y hy.ne']
    dsimp [z,A,U]
    push_cast
    field_simp [hz,hp]
  rw [h,hC']

theorem r150_similarity_slope_asymptotic_bound (m : ℝ) :
    ∃ D ≥ 0, ∀ᶠ y : ℝ in atTop,
      ‖r148SimilaritySlope m y+(3*m:ℝ)/(y:ℂ)‖ ≤ D/y^3 := by
  have hpC : Continuous r150ScaledP := by unfold r150ScaledP; fun_prop
  have hp0 : r150ScaledP 0 = -I/120 := by simp [r150ScaledP,neg_div]
  have hpn0 : ‖r150ScaledP 0‖ = 1/120 := by
    rw [hp0,norm_div,norm_neg,Complex.norm_I]
    norm_num
  have hlim : Tendsto (fun y : ℝ => ‖r150ScaledP y⁻¹‖) atTop (𝓝 (1/120:ℝ)) := by
    rw [← hpn0]
    exact hpC.norm.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hlarge := hlim.eventually (Ioi_mem_nhds (by norm_num : (1/240:ℝ)<1/120))
  have hc : Continuous r150Poly := by
    unfold r150Poly r150SRem r150PRem r150ScaledP
    fun_prop
  obtain ⟨d,hd⟩ := isCompact_Icc.bddAbove_image
    (f := fun x : ℝ => ‖r150Poly x‖) (K := Icc 0 1) hc.norm.continuousOn
  let C := max d 0
  let D := |m| * (C+(32/5)*7)*(240:ℝ)^2
  refine ⟨D,by dsimp [D,C]; positivity,?_⟩
  filter_upwards [hlarge,eventually_ge_atTop (1:ℝ)] with y hpy hy
  have hyn : 0 < y := zero_lt_one.trans_le hy
  have hyi : 0 < y⁻¹ := inv_pos.mpr hyn
  have hyi1 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  have hpc : ‖r150Poly y⁻¹‖ ≤ C := (hd ⟨y⁻¹,⟨hyi.le,hyi1⟩,rfl⟩).trans (le_max_left _ _)
  have hExpo : ‖r148FresnelMinus y‖ = 1 := by
    rw [r148FresnelMinus,Complex.norm_exp]
    simp [r148SimilarityPhase,← Complex.ofReal_pow,Complex.mul_re]
  have hNum :
      ‖(y:ℂ)⁻¹^2*r150Poly y⁻¹-
        (32*I/5)*r148FresnelMinus y*r148Fresnel y*(y:ℂ)⁻¹^11‖ ≤
        (C+(32/5)*7)*y⁻¹^2 := by
    apply (norm_sub_le _ _).trans
    simp only [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hyn.le,hExpo,
      norm_div,Complex.norm_I,Complex.norm_ofNat,mul_one]
    have hpow : (y⁻¹)^11 ≤ (y⁻¹)^2 :=
      pow_le_pow_of_le_one hyi.le hyi1 (by norm_num)
    calc
      _ ≤ (y⁻¹)^2*C+(32/5 : ℝ)*7*(y⁻¹)^2 := by
        gcongr
        exact r149_fresnel_tail_bound y hy
      _ = _ := by ring
  have hden : y*(1/240:ℝ)^2 ≤ ‖(y:ℂ)*(r150ScaledP y⁻¹)^2‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hyn.le,norm_pow]
    have hp' : (1/240:ℝ) ≤ ‖r150ScaledP y⁻¹‖ := (show 1/240 < ‖r150ScaledP y⁻¹‖ from hpy).le
    gcongr
  rw [r150_similarity_slope_asymptotic_identity m y hyn,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hNum (abs_nonneg m)) (norm_nonneg _)).trans
  apply (div_le_div_of_nonneg_left (by dsimp [C]; positivity) (by positivity) hden).trans_eq
  dsimp [D]
  field_simp [hyn.ne']

#print axioms r150_similarity_slope_asymptotic_identity
#print axioms r150_similarity_slope_asymptotic_bound
end HBL.V7.Item50
end


/-! Fix the remote logarithmic matching coefficient by integrating the
actual slope, with a quantified tail for the same primitive. -/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology Interval
namespace HBL.V7.Item50

private def r151TailSlope (m y : ℝ) : ℂ :=
  r148SimilaritySlope m y+(3*m:ℝ)/(y:ℂ)

private def r151RemoteLog (m : ℝ) (C : ℂ) (y : ℝ) : ℂ :=
  r148SimilarityPrimitive m C y+(3*m:ℝ)*(Real.log y:ℂ)

private theorem r151_tailSlope_continuous (m : ℝ) :
    ContinuousOn (r151TailSlope m) (Ioi 0) := by
  intro y hy
  have hy' : 0 < y := hy
  have hq := (r148_slope_deriv m y hy').continuousAt
  have h1 : ContinuousAt (fun y : ℝ => ((3*m:ℝ):ℂ)/(y:ℂ)) y :=
    continuousAt_const.div (r147_cast_deriv y).continuousAt (Complex.ofReal_ne_zero.mpr hy'.ne')
  exact (hq.add h1).continuousWithinAt

private theorem r151_remoteLog_deriv (m : ℝ) (C : ℂ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (r151RemoteLog m C) (r151TailSlope m y) y := by
  have hlog := (Real.hasDerivAt_log hy.ne').ofReal_comp
  unfold r151RemoteLog r151TailSlope
  simpa only [Complex.ofReal_inv,div_eq_mul_inv] using
    (r148_primitive_deriv m C y hy).fun_add (hlog.const_mul ((3*m:ℝ):ℂ))

private theorem r151_rpow_integrals (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => 1/x^3) (Ioi a) ∧
      (∫ x in Ioi a, 1/x^3) = 1/(2*a^2) := by
  have hEq : ∀ x ∈ Ioi a, x^(-3:ℝ) = 1/x^3 := by
    intro x hx
    rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num,Real.rpow_neg (ha.trans hx).le,
      Real.rpow_natCast,one_div]
  have hi := integrableOn_Ioi_rpow_of_lt (a := (-3:ℝ)) (by norm_num) ha
  refine ⟨hi.congr_fun hEq measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hEq,
    integral_Ioi_rpow_of_lt (a := (-3:ℝ)) (by norm_num) ha]
  norm_num
  ring

/-- The constant in the remote logarithmic asymptotic is determined by
the same integral that defines the positive-radius similarity solution. -/
theorem r151_actual_remote_log_primitive (m : ℝ) (C : ℂ) :
    ∃ (L : ℂ) (D a : ℝ), 0 ≤ D ∧ 1 ≤ a ∧ ∀ y ≥ a,
      ‖r148SimilarityPrimitive m C y+(3*m:ℝ)*(Real.log y:ℂ)-L‖ ≤ D/y^2 := by
  obtain ⟨M,hM,hbig⟩ := r150_similarity_slope_asymptotic_bound m
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.1 hbig
  let a := max 1 a₀
  have ha : 1 ≤ a := le_max_left _ _
  have hap : 0 < a := zero_lt_one.trans_le ha
  let g := r151TailSlope m
  have hg := r151_tailSlope_continuous m
  have ht (x : ℝ) (hx : a ≤ x) : ‖g x‖ ≤ M/x^3 :=
    ha₀ x ((le_max_right 1 a₀).trans hx)
  have hmaj (y : ℝ) (hy : 0 < y) :
      IntegrableOn (fun x : ℝ => M/x^3) (Ioi y) ∧
        (∫ x in Ioi y, M/x^3) = M/(2*y^2) := by
    obtain ⟨hi,he⟩ := r151_rpow_integrals y hy
    have hEq : (fun x : ℝ => M/x^3) = fun x => M*(1/x^3) := by
      funext x
      ring
    rw [hEq]
    refine ⟨hi.const_mul M,?_⟩
    rw [integral_const_mul,he]
    ring
  have hgi : IntegrableOn g (Ioi a) := (hmaj a hap).1.mono'
    ((hg.mono (Ioi_subset_Ioi hap.le)).aestronglyMeasurable measurableSet_Ioi) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact ht x hx.le)
  let L := r151RemoteLog m C a+(∫ x in Ioi a, g x)
  refine ⟨L,M/2,a,by positivity,ha,?_⟩
  intro y hy
  have hyp : 0 < y := hap.trans_le hy
  have hc : ContinuousOn g (Icc a y) :=
    hg.mono (fun _ ht => hap.trans_le ht.1)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := r151RemoteLog m C) (f' := g) (a := a) (b := y)
    (fun x hx => r151_remoteLog_deriv m C x
      (hap.trans_le ((uIcc_of_le hy ▸ hx).1))) (hc.intervalIntegrable_of_Icc hy)
  have hEq : r151RemoteLog m C y-L = -(∫ x in Ioi y, g x) := by
    dsimp [L]
    rw [sub_add_eq_sub_sub,← hF,← intervalIntegral.integral_Ioi_sub_Ioi hgi hy]
    abel
  have hbd : ‖∫ x in Ioi y, g x‖ ≤ M/(2*y^2) := by
    rw [← (hmaj y hyp).2]
    exact (norm_integral_le_integral_norm g).trans
      (integral_mono_ae (hgi.mono_set (Ioi_subset_Ioi hy)).norm (hmaj y hyp).1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact ht x (hy.trans hx.le)))
  change ‖r151RemoteLog m C y-L‖ ≤ _
  rw [hEq,norm_neg]
  exact hbd.trans_eq (by ring)

#print axioms r151_actual_remote_log_primitive
end HBL.V7.Item50
end


/-! The coefficient needed to match the actual inner third phase is
the next term of the same Fresnel slope. -/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item50

private def r152PRem (s : ℝ) : ℂ := -(1/4)-(I/120)*(s:ℂ)^2
private def r152PSplit (s : ℝ) : ℂ := 3*I/2+(s:ℂ)^2*r152PRem s
private def r152PScaled (s : ℝ) : ℂ := 1+(s:ℂ)^2*r152PSplit s

private def r152SRem (s : ℝ) : ℂ :=
  43/20+(161*I/300)*(s:ℂ)^2-(109/1200)*(s:ℂ)^4-
    (7*I/1200)*(s:ℂ)^6+(1/4800)*(s:ℂ)^8

private def r152JRem (s : ℝ) : ℂ :=
  2*r152PRem s+(r152PSplit s)^2

private def r152Poly (s : ℝ) : ℂ :=
  r152SRem s-((1-7*I*(s:ℂ)^2)*r152JRem s+21)

private theorem r152_P_scale (y : ℝ) (hy : y ≠ 0) :
    (y:ℂ)*r147SimilarityP y = r152PScaled y := by
  unfold r147SimilarityP r152PScaled r152PSplit r152PRem
  field_simp [Complex.ofReal_ne_zero.mpr hy]
  ring

private theorem r152_S_scale (y : ℝ) (hy : y ≠ 0) :
    (y:ℂ)*r147SimilarityS y =
      1+(12*I/5)*(y:ℂ)^2+(y:ℂ)^4*r152SRem y := by
  unfold r147SimilarityS r152SRem
  field_simp [Complex.ofReal_ne_zero.mpr hy]
  ring

private theorem r152_J_scale (y : ℝ) (hy : y ≠ 0) :
    r148SimilarityJ y = (r152PScaled y)^2 := by
  rw [r148SimilarityJ,← r152_P_scale y hy,mul_pow]

private theorem r152_J_expansion (y : ℝ) (hy : y ≠ 0) :
    r148SimilarityJ y = 1+3*I*(y:ℂ)^2+(y:ℂ)^4*r152JRem y := by
  rw [r152_J_scale y hy]
  unfold r152PScaled r152JRem
  have h := show r152PSplit y = 3*I/2+(y:ℂ)^2*r152PRem y from rfl
  linear_combination 2*(y:ℂ)^2*h

theorem r152_similarity_slope_inner_identity (m y : ℝ) (hy : 0 < y) :
    r148SimilaritySlope m y-(m:ℂ)/(y:ℂ)+7*I*(m:ℂ)*(y:ℂ) =
      (m:ℂ)*((y:ℂ)^4*r152Poly y-(32*I/5)*(y:ℂ)*
        (r148FresnelMinus y*r148Fresnel y-(y:ℂ)))/
        ((y:ℂ)*r148SimilarityJ y) := by
  have hz : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hJ := r148_J_ne y hy
  apply (eq_div_iff (mul_ne_zero hz hJ)).2
  have hA :
      (y:ℂ)*r147SimilarityS y-(1-7*I*(y:ℂ)^2)*r148SimilarityJ y-(32*I/5)*(y:ℂ)^2 =
        (y:ℂ)^4*r152Poly y := by
    rw [r152_S_scale y hy.ne',r152_J_expansion y hy.ne']
    unfold r152Poly
    ring_nf
    simp [Complex.I_sq]
    ring
  calc
    _ = (m:ℂ)*((y:ℂ)*r147SimilarityS y-(1-7*I*(y:ℂ)^2)*r148SimilarityJ y-
        (32*I/5)*(y:ℂ)*r148FresnelMinus y*r148Fresnel y) := by
      unfold r148SimilaritySlope r148Numerator
      field_simp [hz,hJ]
      ring
    _ = _ := by linear_combination (m:ℂ)*hA

private theorem r152_exp_minus_near (y : ℝ) (hy : 0 ≤ y) (hy₁ : y ≤ 1) :
    ‖r148FresnelMinus y-1‖ ≤ y^2/2 := by
  have hp : ‖-r148SimilarityPhase y‖ ≤ 1 := by
    rw [norm_neg,r149_phase_norm]
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy₁),hy₁]
  rw [r148FresnelMinus]
  exact (Complex.norm_exp_sub_one_le hp).trans_eq (by rw [norm_neg,r149_phase_norm]; ring)

private theorem r152_exp_fresnel_near (y : ℝ) (hy : 0 ≤ y) (hy₁ : y ≤ 1) :
    ‖r148FresnelMinus y*r148Fresnel y-(y:ℂ)‖ ≤ (2/3)*y^3 := by
  have h :
      r148FresnelMinus y*r148Fresnel y-(y:ℂ) =
        (r148FresnelMinus y-1)*r148Fresnel y+(r148Fresnel y-(y:ℂ)) := by ring
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  calc
    _ ≤ (y^2/2)*y+y^3/6 := add_le_add
      (mul_le_mul (r152_exp_minus_near y hy hy₁) (r149_fresnel_local y hy)
        (norm_nonneg _) (by positivity)) (r149_fresnel_expansion y hy hy₁)
    _ = _ := by ring

theorem r152_similarity_slope_inner_bound (m : ℝ) :
    ∃ D ≥ 0, ∀ᶠ y : ℝ in 𝓝[>] 0,
      ‖r148SimilaritySlope m y-(m:ℂ)/(y:ℂ)+7*I*(m:ℂ)*(y:ℂ)‖ ≤ D*y^3 := by
  have hc : Continuous r152Poly := by
    unfold r152Poly r152JRem r152SRem r152PSplit r152PRem
    fun_prop
  obtain ⟨D₀,hD₀⟩ := isCompact_Icc.bddAbove_image
    (f := fun x : ℝ => ‖r152Poly x‖) (K := Icc 0 1) hc.norm.continuousOn
  have hpC : Continuous r152PScaled := by unfold r152PScaled r152PSplit r152PRem; fun_prop
  have hp0 : r152PScaled 0 = 1 := by simp [r152PScaled]
  have ht : Tendsto (fun y : ℝ => ‖r152PScaled y‖) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    rw [← show ‖r152PScaled 0‖ = (1:ℝ) by simp [hp0]]
    exact hpC.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let D := 4 * |m| * (max D₀ 0+(32/5)*(2/3))
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  filter_upwards [ht.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),
    self_mem_nhdsWithin (s := Ioi (0:ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with y hp hy h₁
  have hyn : 0 < y := hy
  have hy1 : y ≤ 1 := (show y < 1 from h₁).le
  have hp' : (1/2:ℝ) ≤ ‖r152PScaled y‖ := (show 1/2 < ‖r152PScaled y‖ from hp).le
  have hP : ‖r152Poly y‖ ≤ max D₀ 0 :=
    (hD₀ ⟨y,⟨hyn.le,hy1⟩,rfl⟩).trans (le_max_left _ _)
  have hN : ‖(y:ℂ)^4*r152Poly y-(32*I/5)*(y:ℂ)*
      (r148FresnelMinus y*r148Fresnel y-(y:ℂ))‖ ≤
        (max D₀ 0+(32/5)*(2/3))*y^4 := by
    apply (norm_sub_le _ _).trans
    simp only [norm_mul,norm_pow,norm_div,Complex.norm_ofNat,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_of_nonneg hyn.le]
    calc
      _ ≤ y^4*max D₀ 0+(32/5:ℝ)*y*((2/3)*y^3) := add_le_add
        (mul_le_mul_of_nonneg_left hP (by positivity))
        (mul_le_mul_of_nonneg_left (r152_exp_fresnel_near y hyn.le hy1) (by positivity))
      _ = _ := by ring
  have hden : y*(1/2:ℝ)^2 ≤ ‖(y:ℂ)*r148SimilarityJ y‖ := by
    rw [r152_J_scale y hyn.ne',norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hyn.le]
    gcongr
  rw [r152_similarity_slope_inner_identity m y hyn,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hN (abs_nonneg m)) (norm_nonneg _)).trans
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
  dsimp [D]
  field_simp [hyn.ne']
  ring

#print axioms r152_similarity_slope_inner_identity
#print axioms r152_similarity_slope_inner_bound
end HBL.V7.Item50
end


/-! The actual inner logarithmic constant is fixed by the integration
constant, with the third-phase linear coefficient retained. -/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology Interval
namespace HBL.V7.Item50

private def r153InnerSlope (m y : ℝ) : ℂ :=
  r148SimilaritySlope m y-(m:ℂ)/(y:ℂ)+7*I*(m:ℂ)*(y:ℂ)

private def r153InnerLog (m : ℝ) (C : ℂ) (y : ℝ) : ℂ :=
  r148SimilarityPrimitive m C y-(m:ℂ)*(Real.log y:ℂ)+(7*I/2)*(m:ℂ)*(y:ℂ)^2

private theorem r153_innerLog_deriv (m : ℝ) (C : ℂ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (r153InnerLog m C) (r153InnerSlope m y) y := by
  have hl := (Real.hasDerivAt_log hy.ne').ofReal_comp
  have h := ((r148_primitive_deriv m C y hy).sub (hl.const_mul (m:ℂ))).add
    ((r147_pow_deriv y 2).const_mul ((7*I/2)*(m:ℂ)))
  unfold r153InnerLog r153InnerSlope
  apply h.congr_deriv
  simp only [Complex.ofReal_inv,div_eq_mul_inv]
  norm_num
  ring

private theorem r153_inner_log_primitive (m : ℝ) :
    ∃ (L : ℂ) (D a : ℝ), 0 ≤ D ∧ 0 < a ∧
      ∀ y > 0, y ≤ a → ‖r153InnerLog m 0 y-L‖ ≤ D*y^4 := by
  obtain ⟨M,hM,hsmall⟩ := r152_similarity_slope_inner_bound m
  have hs : {x : ℝ | ‖r153InnerSlope m x‖ ≤ M*x^3} ∈ 𝓝[>] (0:ℝ) := hsmall
  obtain ⟨ε,hε,hεbd⟩ := Metric.mem_nhdsWithin_iff.1 hs
  let a := ε/2
  have ha : 0 < a := by dsimp [a]; positivity
  let q := r153InnerSlope m
  have hsmall' (y : ℝ) (hy : 0 < y) (hya : y ≤ a) : ‖q y‖ ≤ M*y^3 := by
    apply hεbd
    refine ⟨?_,hy⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hy]
    dsimp [a] at hya
    linarith
  have hc : ContinuousOn q (Ioi 0) := by
    intro y hy
    have hcast := (r147_cast_deriv y).continuousAt
    have hi : ContinuousAt (fun y : ℝ => (m:ℂ)/(y:ℂ)) y :=
      continuousAt_const.div hcast (Complex.ofReal_ne_zero.mpr (ne_of_gt hy))
    have h := (r148_slope_deriv m y hy).continuousAt.sub hi
    exact (h.add (hcast.const_mul (7*I*(m:ℂ)))).continuousWithinAt
  have hcont : Continuous (fun y : ℝ => M*y^3) := by fun_prop
  have hi : IntervalIntegrable q volume 0 a := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2
    have hm : IntegrableOn (fun y : ℝ => M*y^3) (Ioc 0 a) :=
      ((hcont.continuousOn (s := Icc 0 a)).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    exact hm.mono' ((hc.mono (fun _ hx => hx.1)).aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hsmall' x hx.1 hx.2)
  let L := r153InnerLog m 0 a-∫ x in (0:ℝ)..a, q x
  refine ⟨L,M/4,a,by positivity,ha,?_⟩
  intro y hy hya
  have hiy : IntervalIntegrable q volume 0 y := hi.mono_set (by
    rw [uIcc_of_le hy.le,uIcc_of_le ha.le]
    exact Icc_subset_Icc le_rfl hya)
  have hiy' : IntervalIntegrable q volume y a := hi.mono_set (by
    rw [uIcc_of_le hya,uIcc_of_le ha.le]
    exact Icc_subset_Icc_left hy.le)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := r153InnerLog m 0) (f' := q) (a := y) (b := a)
    (fun x hx => r153_innerLog_deriv m 0 x (hy.trans_le ((uIcc_of_le hya ▸ hx).1))) hiy'
  have he : r153InnerLog m 0 y-L = ∫ x in (0:ℝ)..y, q x := by
    dsimp [L]
    rw [← intervalIntegral.integral_add_adjacent_intervals hiy hiy',hF]
    abel
  have hqbound :
      ‖∫ x in (0:ℝ)..y, q x‖ ≤ ∫ x in (0:ℝ)..y, M*x^3 := by
    apply intervalIntegral.norm_integral_le_of_norm_le hy.le
    · exact Eventually.of_forall fun t ht => hsmall' t ht.1 (ht.2.trans hya)
    · exact hcont.intervalIntegrable _ _
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => (M/4)*x^4) (M*x^3) x := by
    apply ((hasDerivAt_id' x).pow 4 |>.const_mul (M/4)).congr_deriv
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hcont.intervalIntegrable 0 y)] at hqbound
  rw [he]
  simpa using hqbound

/-- Fix the regular integration constant against the actual inner
monopole constant. The outer constant remains determined by this choice. -/
theorem r153_actual_inner_log_primitive (m k : ℝ) :
    ∃ (C : ℂ) (D a : ℝ), 0 ≤ D ∧ 0 < a ∧
      ∀ y > 0, y ≤ a →
        ‖r148SimilarityPrimitive m C y-(m:ℂ)*(Real.log y:ℂ)-
          (m*k:ℝ)+(7*I/2)*(m:ℂ)*(y:ℂ)^2‖ ≤ D*y^4 := by
  obtain ⟨L,D,a,hD,ha,h⟩ := r153_inner_log_primitive m
  refine ⟨(m*k:ℝ)-L,D,a,hD,ha,?_⟩
  intro y hy hya
  convert h y hy hya using 1
  unfold r153InnerLog r148SimilarityPrimitive
  ring

#print axioms r153_actual_inner_log_primitive
end HBL.V7.Item50
end




/-! Physical L² mass conservation for the genuine strong Hartree
trajectory. It is valid on each finite terminal trajectory. -/
noncomputable section
open MeasureTheory Filter Set FourierTransform
open scoped ENNReal RealInnerProductSpace Topology BoundedContinuousFunction
namespace HBL.V7.Item50

private theorem r117_free_physical_norm (t : ℝ) (v : H2) :
    ‖r76PhysicalL2 (r74Free t v)‖ = ‖r76PhysicalL2 v‖ := by
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  have hf : ‖r76WeightedFree t v‖ = ‖r76WeightedFree 0 v‖ := by
    have he : (∫ x : Item14.X, ‖r76WeightedFree t v x‖^2) =
        ∫ x : Item14.X, ‖r76WeightedFree 0 v x‖^2 := by
      apply integral_congr_ae
      filter_upwards [r76_weightedFree_ae t v,r76_weightedFree_ae 0 v] with x ht h0
      rw [ht,h0,norm_mul,norm_mul,norm_mul,norm_mul,r74_phase_norm,r74_phase_norm]
    rw [lap_square,lap_square] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  nth_rewrite 2 [← r74_free_zero v]
  change ‖F.symm (r76WeightedFree t v)‖ = ‖F.symm (r76WeightedFree 0 v)‖
  rw [F.symm.norm_map,F.symm.norm_map,hf]

private theorem r117_laplacian_mass_pairing (v : H2) :
    (inner ℂ (r76PhysicalL2 v) (Complex.I • r76LaplacianL2 v)).re = 0 := by
  let : InnerProductSpace ℝ H2 := InnerProductSpace.complexToReal
  have hd := (r76_free_hasDerivAt 0 v).norm_sq
  have he : (fun t => ‖r76PhysicalL2 (r74Free t v)‖^2) = fun _ : ℝ => ‖r76PhysicalL2 v‖^2 :=
    funext fun t => congrArg (· ^ (2:ℕ)) (r117_free_physical_norm t v)
  rw [he,r74_free_zero] at hd
  have hd' := hd.deriv
  rw [deriv_const] at hd'
  change 0 = 2 * (inner ℂ (r76PhysicalL2 v) (Complex.I • r76LaplacianL2 v)).re at hd'
  linarith

private theorem r117_hartree_mass_pointwise (u : Item14.Field) (x : Item14.X) :
    (inner ℂ (u x) (Complex.I*Item14.hartree u x)).re = 0 := by
  let : InnerProductSpace ℝ ℂ := InnerProductSpace.complexToReal
  let a : ℝ := HBL.Modulation.AffineTail.hartreeKappa *
    (∫ y : Item14.X, Item14.densityRow u x y) * ‖u x‖^2
  have h : Complex.I*Item14.hartree u x = a • (Complex.I • u x) := by
    unfold Item14.hartree a
    simp only [Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
    ring
  rw [h]
  change inner ℝ (u x) (a • (Complex.I • u x)) = 0
  rw [real_inner_smul_right]
  have hi : inner ℝ (u x) (Complex.I • u x) = 0 := real_inner_I_smul_self ℂ (u x)
  rw [hi,mul_zero]

private theorem r117_hartree_mass_pairing (v : H2) :
    (inner ℂ (r76PhysicalL2 v) (Complex.I • r76PhysicalL2 (r86Hartree v))).re = 0 := by
  let a := r76PhysicalL2 v
  let b := Complex.I • r76PhysicalL2 (r86Hartree v)
  change (inner ℂ a b).re = 0
  rw [L2.inner_def]
  change Complex.reCLM (∫ y : Item14.X, inner ℂ (a y) (b y)) = 0
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner a b)]
  apply integral_eq_zero_of_ae
  filter_upwards [r77_physicalContinuous_ae v,r88_physical_hartreeL2_ae v,
    Lp.coeFn_smul Complex.I (r76PhysicalL2 (r86Hartree v))] with y h₁ h₂ h₃
  change Complex.reCLM (inner ℂ (r76PhysicalL2 v y)
    ((Complex.I • r76PhysicalL2 (r86Hartree v) : H2) y)) = 0
  rw [← h₁,h₃,Pi.smul_apply,smul_eq_mul,h₂]
  exact r117_hartree_mass_pointwise _ _

theorem r117_mass_derivative (u : ℝ → H2) (t : ℝ)
    (h : HasDerivAt (fun s => r76PhysicalL2 (u s)) (r89TimeDerivative (u t)) t) :
    HasDerivAt (fun s => ‖r76PhysicalL2 (u s)‖^2) 0 t := by
  let : InnerProductSpace ℝ H2 := InnerProductSpace.complexToReal
  have hd := h.norm_sq
  change HasDerivAt (fun s => ‖r76PhysicalL2 (u s)‖^2)
    (2*(inner ℂ (r76PhysicalL2 (u t)) (r89TimeDerivative (u t))).re) t at hd
  rw [r89TimeDerivative,smul_add,inner_add_right,Complex.add_re,r117_laplacian_mass_pairing,
    r117_hartree_mass_pairing,zero_add,mul_zero] at hd
  exact hd

theorem r117_local_mass_conserved (d : ℝ) (hd : 0 < d) (v : H2) (u : ℝ → H2)
    (hc : ContinuousOn u (Icc (-d) d))
    (hu : ∀ t ∈ Icc (-d) d,
      u t = r74Free t v + ∫ s in (0:ℝ)..t, r74Free (t-s) (r87HartreeRhs (u s))) :
    ∀ t ∈ Icc (-d) d, ‖r76PhysicalL2 (u t)‖^2 = ‖r76PhysicalL2 v‖^2 := by
  let I := Icc (-d) d
  let m : ℝ → ℝ := fun t => ‖r76PhysicalL2 (u t)‖^2
  have hm : ContinuousOn m I := by
    change ContinuousOn (fun t => ‖r86PhysicalL2CLM (u t)‖^2) I
    exact (r86PhysicalL2CLM.continuous.comp_continuousOn hc).norm.pow 2
  have hder (t : ℝ) (ht : t ∈ Ioo (-d) d) : HasDerivAt m 0 t :=
    r117_mass_derivative u t (r89_strong_of_mild d hd v u hc hu t ht)
  have hconst (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) : m a = m b := by
    have hc' : ContinuousOn m (Icc a b) := hm.mono (Icc_subset_Icc ha.1 hb.2)
    obtain ⟨c,hc'',he⟩ := exists_hasDerivAt_eq_slope m (fun _ => 0) hab hc'
      (fun t ht => hder t ⟨lt_of_le_of_lt ha.1 ht.1,lt_of_lt_of_le ht.2 hb.2⟩)
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hab.ne'))).symm
  have h0 : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr hd.le,hd.le⟩
  have hu0 : u 0 = v := by
    simpa only [r74_free_zero,intervalIntegral.integral_same,add_zero] using hu 0 h0
  intro t ht
  change m t = ‖r76PhysicalL2 v‖^2
  rw [← hu0]
  change m t = m 0
  rcases lt_trichotomy t 0 with h|rfl|h
  · exact hconst t 0 ht h0 h
  · rfl
  · exact (hconst 0 t h0 ht h).symm

#print axioms r117_mass_derivative
#print axioms r117_local_mass_conserved
end HBL.V7.Item50
end



/-! A variational chain rule with a strong derivative only in physical L².
This is the regularity available for the actual H² Hartree trajectory. -/
noncomputable section
open Set Filter Metric
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50

private theorem r118_energy_increment
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : E →L[ℝ] H) (energy : E → ℝ) (G : E → H)
    (hE : ∀ x, HasFDerivAt energy ((innerSL ℝ (G x)).comp L) x)
    (x y : E) :
    ∃ θ : ℝ, θ ∈ Ioo 0 1 ∧
      energy y-energy x = inner ℝ (G (x+θ • (y-x))) (L (y-x)) := by
  let p : ℝ → E := fun θ => x+θ • (y-x)
  let e : ℝ → ℝ := fun θ => energy (p θ)
  let e' : ℝ → ℝ := fun θ => inner ℝ (G (p θ)) (L (y-x))
  have hp (θ : ℝ) : HasDerivAt p (y-x) θ := by
    simpa only [p,id_eq,one_smul] using ((hasDerivAt_id θ).smul_const (y-x)).const_add x
  have he (θ : ℝ) : HasDerivAt e (e' θ) θ := (hE (p θ)).comp_hasDerivAt θ (hp θ)
  have hc : Continuous e := continuous_iff_continuousAt.mpr fun θ => (he θ).continuousAt
  obtain ⟨θ,hθ,heθ⟩ := exists_hasDerivAt_eq_slope e e' zero_lt_one hc.continuousOn (fun θ _ => he θ)
  have hp0 : p 0 = x := by simp [p]
  have hp1 : p 1 = y := by
    dsimp only [p]
    rw [one_smul]
    abel
  refine ⟨θ,hθ,?_⟩
  simpa only [e,e',hp1,hp0,sub_zero,div_one,p] using heθ.symm

set_option maxHeartbeats 1600000 in
theorem r118_energy_chain_of_physical_derivative
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : E →L[ℝ] H) (energy : E → ℝ) (G : E → H) (hG : Continuous G)
    (hE : ∀ x, HasFDerivAt energy ((innerSL ℝ (G x)).comp L) x)
    (u : ℝ → E) (t : ℝ) (v : H) (hUc : ContinuousAt u t)
    (hD : HasDerivAt (fun s => L (u s)) v t) :
    HasDerivAt (fun s => energy (u s)) (inner ℝ (G (u t)) v) t := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  let x := u t
  let U : ℝ → E := fun h => u (t+h)
  let S : ℝ → H := fun h => h⁻¹ • (L (U h)-L x)
  let R : ℝ → ℝ := fun h =>
    h⁻¹*(energy (U h)-energy x)-inner ℝ (G x) (S h)
  have hS : Tendsto S (𝓝[≠] 0) (𝓝 v) := hD.tendsto_slope_zero
  have hLead : Tendsto (fun h => inner ℝ (G x) (S h)) (𝓝[≠] 0) (𝓝 (inner ℝ (G x) v)) :=
    ((innerSL ℝ (G x)).continuous.tendsto v).comp hS
  have ht : Tendsto (fun h : ℝ => t+h) (𝓝[≠] 0) (𝓝 t) := by
    have ha : Tendsto (id : ℝ → ℝ) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hb : Tendsto (fun _ : ℝ => t) (𝓝[≠] 0) (𝓝 t) := tendsto_const_nhds
    simpa only [id_eq,add_zero] using hb.add ha
  have hU : Tendsto U (𝓝[≠] 0) (𝓝 x) := hUc.tendsto.comp ht
  have hSb : ∀ᶠ h in 𝓝[≠] (0:ℝ), ‖S h‖ ≤ ‖v‖+1 := by
    filter_upwards [Metric.tendsto_nhds.mp hS 1 zero_lt_one] with h hh
    have ht' : ‖S h‖ ≤ ‖S h-v‖+‖v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (S h-v) v
    rw [dist_eq_norm] at hh
    linarith
  have hR : Tendsto R (𝓝[≠] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let M := ‖v‖+1
    have hM : 0 < M := by dsimp [M]; positivity
    have hεM : 0 < ε/M := div_pos hε hM
    have hGc : ContinuousAt G x := hG.continuousAt
    obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp hGc (ε/M) hεM
    filter_upwards [Metric.tendsto_nhds.mp hU δ hδ,hSb] with h huc hsb
    obtain ⟨θ,hθ,hθE⟩ := r118_energy_increment L energy G hE x (U h)
    have hnear : dist (x+θ • (U h-x)) x < δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2.le).trans_lt (by simpa only [dist_eq_norm] using huc)
    have hdiff := hg hnear
    rw [dist_eq_norm] at hdiff
    have hrepr : R h = inner ℝ (G (x+θ • (U h-x))-G x) (S h) := by
      unfold R S
      rw [hθE,inner_sub_left,map_sub,real_inner_smul_right,real_inner_smul_right]
    rw [hrepr,dist_zero_right,Real.norm_eq_abs]
    calc
      _ ≤ ‖G (x+θ • (U h-x))-G x‖*‖S h‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖G (x+θ • (U h-x))-G x‖*M :=
        mul_le_mul_of_nonneg_left hsb (norm_nonneg _)
      _ < (ε/M)*M := mul_lt_mul_of_pos_right hdiff hM
      _ = ε := div_mul_cancel₀ ε hM.ne'
  apply (show Tendsto (fun h => R h + inner ℝ (G x) (S h)) (𝓝[≠] 0)
      (𝓝 (inner ℝ (G x) v)) from by simpa only [zero_add] using hR.add hLead).congr'
  filter_upwards with h
  simp only [R,U,x,sub_add_cancel]
  rfl

#print axioms r118_energy_chain_of_physical_derivative
end HBL.V7.Item50
end



/-! Fubini for the actual singular Hartree kernel and the exact symmetry of
its physical potential pairing. This also applies to mixed quartic densities. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction
namespace HBL.V7.Item50
open HBL.RegularRadiation (kernel nearMass potential potential_bound)

private theorem r120_kernel_nonneg (x : Item14.X) : 0 ≤ kernel x := by
  unfold kernel
  positivity

private theorem r120_normed_row_bound (ρ : Item14.X →ᵇ ℂ)
    (hi : Integrable ρ) (x : Item14.X) :
    (∫ y : Item14.X, ‖(kernel (x-y) : ℂ)*ρ y‖) ≤
      nearMass*‖ρ‖+∫ y : Item14.X, ‖ρ y‖ := by
  let d : Item14.X → ℂ := fun y => (‖ρ y‖ : ℂ)
  have hd : Integrable d := hi.norm.ofReal
  have hb : ∀ᵐ y, ‖d y‖ ≤ ‖ρ‖ := Eventually.of_forall fun y => by
    rw [show d y = (‖ρ y‖ : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact ρ.norm_coe_le_norm y
  have he : potential d x = Complex.ofReal (∫ y : Item14.X, ‖(kernel (x-y) : ℂ)*ρ y‖) := by
    rw [potential,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with y
    change (kernel (x-y) : ℂ)*(‖ρ y‖ : ℂ) = _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (r120_kernel_nonneg _),Complex.ofReal_mul]
  have hpos : 0 ≤ ∫ y : Item14.X, ‖(kernel (x-y) : ℂ)*ρ y‖ :=
    integral_nonneg (fun _ => norm_nonneg _)
  have h := (potential_bound d hd ‖ρ‖ (norm_nonneg _) hb x).2
  have hdNorm (y : Item14.X) : ‖d y‖ = ‖ρ y‖ := by
    change ‖(‖ρ y‖ : ℂ)‖ = ‖ρ y‖
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  rw [he,Complex.norm_real,Real.norm_of_nonneg hpos] at h
  simpa only [hdNorm] using h

set_option maxHeartbeats 1700000 in
theorem r120_hartree_pair_symmetry (f g : Item14.X →ᵇ ℂ)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x : Item14.X, f x * potential g x) =
      ∫ x : Item14.X, g x * potential f x := by
  let μ : Measure Item14.X := volume
  let F : Item14.X × Item14.X → ℂ := fun z => f z.1 * ((kernel (z.1-z.2) : ℂ)*g z.2)
  have hk : Measurable (fun z : Item14.X × Item14.X => (kernel (z.1-z.2) : ℂ)) := by
    unfold kernel
    fun_prop
  have hFm : Measurable F :=
    (f.continuous.measurable.comp measurable_fst).mul
      (hk.mul (g.continuous.measurable.comp measurable_snd))
  have hgi (x : Item14.X) : Integrable (fun y : Item14.X => (kernel (x-y) : ℂ)*g y) :=
    (potential_bound g hg ‖g‖ (norm_nonneg _)
      (Eventually.of_forall g.norm_coe_le_norm) x).1
  have hFi : Integrable F (μ.prod μ) := by
    have hm : AEStronglyMeasurable F (μ.prod μ) := hFm.aestronglyMeasurable
    apply (integrable_prod_iff hm).2
    refine ⟨Eventually.of_forall (fun x => (hgi x).const_mul (f x)),?_⟩
    let B := nearMass*‖g‖+∫ y : Item14.X, ‖g y‖
    refine (hf.norm.mul_const B).mono' hm.norm.integral_prod_right' ?_
    filter_upwards with x
    simp only [F,norm_mul] at *
    have hn : 0 ≤ ∫ y : Item14.X, ‖f x‖ * (‖(kernel (x-y) : ℂ)‖ * ‖g y‖) :=
      integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [Real.norm_of_nonneg hn,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [B,norm_mul] using r120_normed_row_bound g hg x)
      (norm_nonneg _)
  calc
    _ = ∫ x : Item14.X, ∫ y : Item14.X, F (x,y) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [F,potential,integral_const_mul]
    _ = ∫ y : Item14.X, ∫ x : Item14.X, F (x,y) :=
      integral_integral_swap (f := fun x y => F (x,y)) hFi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      unfold potential
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change f x * ((kernel (x-y) : ℂ)*g y) = g y * ((kernel (y-x) : ℂ)*f x)
      rw [show kernel (x-y) = kernel (y-x) by simp only [kernel,norm_sub_rev]]
      ring

#print axioms r120_hartree_pair_symmetry
end HBL.V7.Item50
end



/-! Actual far-field coefficients of the monopole and first phase,
reusing the historical normalized Fredholm and explicit phase proofs. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

theorem r154_B_regular_eq (r : ℝ) : r97B r = HBL.V7.Phase.Bregular (2/3) r := by
  by_cases h : r = 0
  · subst r
    simp [r97B,HBL.V7.Phase.Bregular_zero]
  · rw [r97B,Function.update_of_ne h,HBL.V7.Phase.Bregular,HBL.V7.Phase.Qregular_eq h]
    unfold r97BShape HBL.V7.Phase.Q bubble HBL.V7.Phase.root
    ring

theorem r154_B_far (r : ℝ) (hr : 1 ≤ r) :
    |r97B r-(r/6-Real.pi/3+(4*Real.log r/3-1/12)/r)| ≤ 32/(3*r^2) := by
  rw [r154_B_regular_eq]
  have he : r/6-Real.pi/3+(4*Real.log r/3-1/12)/r =
      (2/3)*(r/4-Real.pi/2+(2*Real.log r-1/8)/r) := by ring
  rw [he]
  have h := HBL.V7.Phase.Bregular_far_expansion (2/3) r hr
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)] at h
  exact h.trans_eq (by ring)

theorem r154_A_far (r : ℝ) (hr : 2 < r) :
    |r92A r-(monopoleAffineSlope+(Real.log r+monopoleTailConstant)/r)| ≤
      monopoleSourceDecayConstant/r^2 := by
  rw [r92_A_eq (by linarith : r ≠ 0)]
  exact monopoleRadialProfile_sub_asymptotic_abs_le hr

private theorem r154_actual_greenTail_bound (r : ℝ) (hr : 2 < r) :
    |halfLineGreenTail monopoleRemainderSource r| ≤ monopoleSourceDecayConstant/(2*r^2) := by
  let C := monopoleSourceDecayConstant
  have hr0 : 0 < r := by linarith
  have hC : 0 ≤ C := monopoleSourceDecayConstant_nonneg
  have hmajor : IntegrableOn (fun y : ℝ => C*y^(-3:ℝ)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (a := (-3:ℝ)) (by norm_num) hr0).const_mul C
  have hbase : IntegrableOn monopoleRemainderSource (Ioi (0:ℝ)) :=
    monopoleRemainderSource_integrable
  have hInt : IntegrableOn monopoleRemainderSource (Ioi r) :=
    hbase.mono_set (Ioi_subset_Ioi hr0.le)
  have hpoint : ∀ᵐ y ∂volume.restrict (Ioi r),
      |monopoleRemainderSource y| ≤ C*y^(-3:ℝ) := by
    have hae := ae_restrict_of_ae (μ := halfLineMeasure) (s := Ioi r)
      monopoleRemainderSource_ae_norm_le
    rw [halfLineMeasure_restrict_Ioi hr0.le] at hae
    filter_upwards [hae,ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy hyr
    have hy2 : 2 < y := hr.trans hyr
    have hy0 : 0 < y := hr0.trans hyr
    have hB : bubble y ≤ y⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hy0).2
      simpa only [mul_comm,one_mul] using radius_mul_bubble_le_one hy0.le
    rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num,Real.rpow_neg hy0.le,
      Real.rpow_natCast,← inv_pow]
    exact (hy hy2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (bubble_nonneg y) hB 3) hC)
  unfold halfLineGreenTail
  calc
    _ ≤ ∫ y in Ioi r, |monopoleRemainderSource y| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioi r)) monopoleRemainderSource
    _ ≤ ∫ y in Ioi r, C*y^(-3:ℝ) := integral_mono_ae hInt.abs hmajor hpoint
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (a := (-3:ℝ)) (by norm_num) hr0]
      norm_num
      dsimp [C]
      ring

/-- The first differentiated tail that enters the actual third phase
source, with its coefficient fixed by the monopole moment. -/
theorem r154_A_dilation_tail (r : ℝ) (hr : 2 < r) :
    |2*(dilationGenerator r92A r-r92A r)-
      (-monopoleAffineSlope+(2-3*(Real.log r+monopoleTailConstant))/r)| ≤
      4*monopoleSourceDecayConstant/r^2 := by
  have hp : 0 < r := by linarith
  have hder := (r92_A_eventuallyEq hp).deriv_eq
  have hId : dilationGenerator r92A r = r⁻¹+monopoleAffineSlope+
      halfLineGreenTail monopoleRemainderSource r-r92A r/2 := by
    have he : dilationGenerator r92A r = dilationGenerator monopoleRadialProfile r := by
      unfold dilationGenerator
      rw [r92_A_eq hp.ne',hder]
    rw [he,monopoleRadialProfile_dilation_green_eq hp,← r92_A_eq hp.ne',
      monopoleLogModel_deriv_eq_inv_of_two_lt r hr,model_deriv_eq_one_of_two_lt r hr,mul_one]
  let E := r92A r-(monopoleAffineSlope+(Real.log r+monopoleTailConstant)/r)
  have he : 2*(dilationGenerator r92A r-r92A r)-
      (-monopoleAffineSlope+(2-3*(Real.log r+monopoleTailConstant))/r) =
        2*halfLineGreenTail monopoleRemainderSource r-3*E := by
    rw [hId]
    dsimp [E]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
  calc
    _ ≤ 2*(monopoleSourceDecayConstant/(2*r^2))+3*(monopoleSourceDecayConstant/r^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (r154_actual_greenTail_bound r hr) (by norm_num))
        (mul_le_mul_of_nonneg_left (r154_A_far r hr) (by norm_num))
    _ = _ := by ring

#print axioms r154_B_far
#print axioms r154_A_far
#print axioms r154_A_dilation_tail
end HBL.V7.Item50
end


/-! The product of the two actual inverse-square kernels is integrable
off coincidence. Haar scaling gives its exact decay along a physical ray. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace HBL.V7.Item50
open HBL.Modulation.Monopole

def r155RieszProduct (x y : Item14.X) : ℝ :=
  physicalHartreeKernel (x-y)*physicalHartreeKernel y

private theorem r155_kernel_comparison {x : Item14.X} (hx : 1/2 ≤ ‖x‖) :
    physicalHartreeKernel x ≤ 4 ∧ physicalHartreeKernel x ≤ 5*r78SmoothKernel x := by
  have hs : (1/2:ℝ)^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (by norm_num) hx 2
  have hp : 0 < ‖x‖^2 := by linarith
  unfold physicalHartreeKernel r78SmoothKernel
  constructor
  · rw [← one_div]
    apply (div_le_iff₀ hp).2
    nlinarith [sq_nonneg (‖x‖-1/2)]
  · rw [← one_div,← div_eq_mul_inv]
    apply (div_le_div_iff₀ hp (by positivity : 0 < 1+‖x‖^2)).2
    nlinarith [sq_nonneg (‖x‖-1/2)]

private theorem r155_kernel_nonneg (x : Item14.X) : 0 ≤ physicalHartreeKernel x := by
  unfold physicalHartreeKernel
  positivity

private theorem r155_smooth_nonneg (x : Item14.X) : 0 ≤ r78SmoothKernel x := by
  unfold r78SmoothKernel
  positivity

private theorem r155_near_nonneg (x : Item14.X) : 0 ≤ nearKernelRadial 1 ‖x‖ := by
  unfold nearKernelRadial
  split_ifs <;> positivity

private theorem r155_Riesz_unit_integrable (e : Item14.X) (he : ‖e‖ = 1) :
    Integrable (r155RieszProduct e) := by
  let n : Item14.X → ℝ := fun x => nearKernelRadial 1 ‖x‖
  let s := r78SmoothKernel
  let I : Measure Item14.X := volume
  have hn : Integrable n I := near_kernel_integrable 1 one_pos
  have hNe : Integrable (fun y => n (e-y)) I :=
    (I.measurePreserving_sub_left e).integrable_comp_of_integrable hn
  have hSe : MemLp (fun y => s (e-y)) 2 I :=
    r78_smoothKernel_memLp.comp_measurePreserving (I.measurePreserving_sub_left e)
  have hss : Integrable (fun y => s (e-y)*s y) I :=
    hSe.integrable_mul r78_smoothKernel_memLp
  have hM : Integrable (fun y => 4*n y+4*n (e-y)+25*(s (e-y)*s y)) I :=
    (((hn.const_mul 4).add (hNe.const_mul 4)).add (hss.const_mul 25))
  have hm : Measurable (r155RieszProduct e) := by
    unfold r155RieszProduct physicalHartreeKernel
    fun_prop
  refine hM.mono' hm.aestronglyMeasurable ?_
  filter_upwards with y
  have hpos : 0 ≤ r155RieszProduct e y := mul_nonneg (r155_kernel_nonneg _) (r155_kernel_nonneg _)
  rw [Real.norm_of_nonneg hpos,r155RieszProduct]
  have hn0 : 0 ≤ n y := r155_near_nonneg _
  have hnE : 0 ≤ n (e-y) := r155_near_nonneg _
  have hs0 : 0 ≤ s y := r155_smooth_nonneg _
  have hsE : 0 ≤ s (e-y) := r155_smooth_nonneg _
  have ha : 0 ≤ 25*(s (e-y)*s y) := by positivity
  have htri : 1 ≤ ‖e-y‖+‖y‖ := by
    rw [← he]
    simpa only [sub_add_cancel] using norm_add_le (e-y) y
  by_cases hy : 1/2 ≤ ‖y‖
  · by_cases hEy : 1/2 ≤ ‖e-y‖
    · have h1 := (r155_kernel_comparison hEy).2
      have h2 := (r155_kernel_comparison hy).2
      calc
        _ ≤ (5*s (e-y))*(5*s y) :=
          mul_le_mul h1 h2 (r155_kernel_nonneg _) (by positivity)
        _ ≤ _ := by linarith only [hn0,hnE]
    · have hh : ‖e-y‖ ≤ 1 := by linarith
      have heq : n (e-y) = physicalHartreeKernel (e-y) := by
        simp only [n,nearKernelRadial,ite_eq_left hh,physicalHartreeKernel]
      calc
        _ ≤ n (e-y)*4 := by
          rw [heq]
          exact mul_le_mul_of_nonneg_left (r155_kernel_comparison hy).1 (r155_kernel_nonneg _)
        _ ≤ _ := by linarith only [ha,hn0]
  · have hEy : 1/2 ≤ ‖e-y‖ := by linarith
    have hh : ‖y‖ ≤ 1 := by linarith
    have heq : n y = physicalHartreeKernel y := by
      simp only [n,nearKernelRadial,ite_eq_left hh,physicalHartreeKernel]
    calc
      _ ≤ 4*n y := by
        rw [heq]
        exact mul_le_mul_of_nonneg_right (r155_kernel_comparison hEy).1 (r155_kernel_nonneg _)
      _ ≤ _ := by linarith only [ha,hnE]

private theorem r155_kernel_scale (k : ℝ) (hk : 0 < k) (y : Item14.X) :
    physicalHartreeKernel y = k^2*physicalHartreeKernel (k • y) := by
  unfold physicalHartreeKernel
  rw [norm_smul,Real.norm_of_nonneg hk.le,mul_pow,mul_inv,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hk.ne'),one_mul]

theorem r155_riesz_product_ray (e : Item14.X) (he : ‖e‖ = 1) (r : ℝ) (hr : 0 < r) :
    Integrable (r155RieszProduct (r • e)) ∧
      (∫ y : Item14.X, r155RieszProduct (r • e) y) =
        (∫ y : Item14.X, r155RieszProduct e y)/r := by
  let k := r⁻¹
  have hk : 0 < k := inv_pos.mpr hr
  have hkr : k*r = 1 := inv_mul_cancel₀ hr.ne'
  have heq (y : Item14.X) : r155RieszProduct (r • e) y = k^4*r155RieszProduct e (k • y) := by
    unfold r155RieszProduct
    rw [r155_kernel_scale k hk (r • e-y),r155_kernel_scale k hk y,smul_sub,← mul_smul,hkr,one_smul]
    ring
  constructor
  · exact ((r155_Riesz_unit_integrable e he).comp_smul hk.ne' |>.const_mul (k^4)).congr
      (Eventually.of_forall fun y => (heq y).symm)
  · simp_rw [heq]
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg
      (volume : Measure Item14.X) (r155RieszProduct e) k (hR := hk.le),
      show Module.finrank ℝ Item14.X = 3 by simp [Item14.X],smul_eq_mul]
    dsimp [k]
    field_simp [hr.ne']

#print axioms r155_riesz_product_ray
end HBL.V7.Item50
end


/-! Match the same forced similarity primitive at both endpoints. The
matching constants are linear in the physical center parameter. -/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item50

private theorem r161_slope_linear (m y : ℝ) :
    r148SimilaritySlope m y = (m:ℂ)*r148SimilaritySlope 1 y := by
  unfold r148SimilaritySlope r148Numerator
  simp only [Complex.ofReal_one,one_mul,← mul_div_assoc]

theorem r161_primitive_linear (m : ℝ) (C : ℂ) (y : ℝ) :
    r148SimilarityPrimitive m ((m:ℂ)*C) y = (m:ℂ)*r148SimilarityPrimitive 1 C y := by
  unfold r148SimilarityPrimitive
  simp_rw [r161_slope_linear m]
  rw [intervalIntegral.integral_const_mul,mul_add]

/-- Fix the inner constant using the real monopole moment and read the
remote constant off this very same similarity primitive. -/
theorem r161_same_similarity_matching (k : ℝ) :
    ∃ (C L : ℂ) (D₀ Dinf a b : ℝ), 0 ≤ D₀ ∧ 0 ≤ Dinf ∧ 0 < a ∧ 1 ≤ b ∧
      (∀ m y : ℝ, 0 < y → y ≤ a →
        ‖r148SimilarityPrimitive m ((m:ℂ)*C) y-(m:ℂ)*(Real.log y:ℂ)-
          (m*k:ℝ)+(7*I/2)*(m:ℂ)*(y:ℂ)^2‖ ≤ |m| * D₀*y^4) ∧
      (∀ m y : ℝ, b ≤ y →
        ‖r148SimilarityPrimitive m ((m:ℂ)*C) y+(3*m:ℝ)*(Real.log y:ℂ)-(m:ℂ)*L‖ ≤
          |m| * Dinf/y^2) := by
  obtain ⟨C,D₀,a,hD₀,ha,h₀⟩ := r153_actual_inner_log_primitive 1 k
  obtain ⟨L,Dinf,b,hDinf,hb,hinf⟩ := r151_actual_remote_log_primitive 1 C
  refine ⟨C,L,D₀,Dinf,a,b,hD₀,hDinf,ha,hb,?_,?_⟩
  · intro m y hy hya
    have he :
        r148SimilarityPrimitive m ((m:ℂ)*C) y-(m:ℂ)*(Real.log y:ℂ)-
            (m*k:ℝ)+(7*I/2)*(m:ℂ)*(y:ℂ)^2 =
          (m:ℂ)*(r148SimilarityPrimitive 1 C y-(Real.log y:ℂ)-(k:ℂ)+(7*I/2)*(y:ℂ)^2) := by
      rw [r161_primitive_linear]
      push_cast
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hh := h₀ y hy hya
    norm_num at hh
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg m)).trans_eq (by ring)
  · intro m y hy
    have he :
        r148SimilarityPrimitive m ((m:ℂ)*C) y+(3*m:ℝ)*(Real.log y:ℂ)-(m:ℂ)*L =
          (m:ℂ)*(r148SimilarityPrimitive 1 C y+3*(Real.log y:ℂ)-L) := by
      rw [r161_primitive_linear]
      push_cast
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hh := hinf y hy
    norm_num at hh
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg m)).trans_eq (by ring)

#print axioms r161_same_similarity_matching
end HBL.V7.Item50
end


/-! The terminal radiation includes the coefficient determined by the
remote endpoint of the actual similarity solution. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation.Monopole HBL.Modulation.AffineTail

private def r162Cut (a r : ℝ) : ℝ := 1-cutoff (r/a)

private def r162Shape (A B : ℝ → ℂ) (a m r : ℝ) : ℂ :=
  (r*r162Cut a r) • (A r+m • B r)

def r162Radiation (A B : ℝ → ℂ) (a m : ℝ) (x : Item14.X) : ℂ :=
  r162Shape A B a m ‖x‖

private theorem r162_cut_bounds (a r : ℝ) : 0 ≤ r162Cut a r ∧ r162Cut a r ≤ 1 := by
  unfold r162Cut cutoff
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem r162_cut_core (a r : ℝ) (ha : 0 < a) (hr : r ≤ a) : r162Cut a r = 1 := by
  unfold r162Cut
  rw [cutoff_zero_of_le_one _ ((div_le_one ha).2 hr),sub_zero]

private theorem r162_cut_far (a r : ℝ) (ha : 0 < a) (hr : 2*a ≤ r) : r162Cut a r = 0 := by
  unfold r162Cut
  rw [cutoff_one_of_two_le _ ((le_div_iff₀ ha).2 hr),sub_self]

private theorem r162_shape_joint (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B) (a : ℝ) :
    Continuous (fun p : ℝ×ℝ => r162Shape A B a p.1 p.2) := by
  have hk : Continuous (r162Cut a) :=
    continuous_const.sub (cutoff_contDiff_infty.continuous.comp (continuous_id.div_const a))
  unfold r162Shape
  exact (continuous_snd.mul (hk.comp continuous_snd)).smul
    ((hA.comp continuous_snd).add (continuous_fst.smul (hB.comp continuous_snd)))

private def r162Center (A B : ℝ → ℂ) (a m : ℝ) : ℝ :=
  (4*Real.pi*hartreeKappa)*(∫ r in (0:ℝ)..(2*a), ‖r162Shape A B a m r‖^4)

private theorem r162_center_continuous (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B) (a : ℝ) :
    Continuous (r162Center A B a) := by
  have h : Continuous (fun p : ℝ × ℝ => ‖r162Shape A B a p.1 p.2‖^4) :=
    (r162_shape_joint A B hA hB a).norm.pow 4
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun m r => ‖r162Shape A B a m r‖^4) h 0 (2*a)).const_mul _

private theorem r162_center_representation (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B)
    (a m : ℝ) (ha : 0 < a) :
    r162Center A B a m = hartreeKappa*∫ y : Item14.X, Item14.densityRow (r162Radiation A B a m) 0 y := by
  let f : ℝ → ℝ := fun r => ‖r162Shape A B a m r‖^4
  have hf : Continuous f :=
    ((r162_shape_joint A B hA hB a).comp (continuous_const.prodMk continuous_id)).norm.pow 4
  have hi : IntegrableOn f (Ioc (0:ℝ) (2*a)) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hind : (Ioi (0:ℝ)).indicator f = (Ioc (0:ℝ) (2*a)).indicator f := by
    funext r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h : r ≤ 2*a
      · rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) (2*a) from ⟨hr,h⟩)]
      · rw [indicator_of_notMem (show r ∉ Ioc (0:ℝ) (2*a) from fun hh => h hh.2)]
        simp [f,r162Shape,r162_cut_far a r ha (le_of_lt (lt_of_not_ge h))]
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc (0:ℝ) (2*a) from fun hh => hr hh.1)]
  have hi' : IntegrableOn f (Ioi (0:ℝ)) := by
    rw [← integrable_indicator_iff measurableSet_Ioi,hind,integrable_indicator_iff measurableSet_Ioc]
    exact hi
  have hh := (r53_origin_density f hi').2
  have hI : (∫ r in Ioi (0:ℝ), f r) = ∫ r in (0:ℝ)..2*a, f r := by
    rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*a),
      ← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioc,hind]
  change _ = hartreeKappa*∫ y : Item14.X, physicalHartreeKernel (y-0)*f ‖y‖
  simp_rw [sub_zero,hh,hI]
  unfold r162Center
  ring

private theorem r162_center_zero_pos (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B)
    (a : ℝ) (ha : 0 < a) (hAz : ∀ r ∈ Ioo (a/2) a, ‖A r‖ > 1/4) :
    0 < r162Center A B a 0 := by
  let f : ℝ → ℝ := fun r => ‖r162Shape A B a 0 r‖^4
  have hf : Continuous f :=
    ((r162_shape_joint A B hA hB a).comp (continuous_const.prodMk continuous_id)).norm.pow 4
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) (2*a))
  have hi : Integrable f μ :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hs : MeasurableSet (Function.support f) :=
    (measurableSet_singleton (0:ℝ)).compl.preimage hf.measurable
  have hmass : 0 < μ (Function.support f) := by
    dsimp [μ]
    rw [Measure.restrict_apply hs]
    apply lt_of_lt_of_le (b := volume (Ioo (a/2) a))
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    · apply measure_mono
      intro r hr
      have hp : 0 < r := (by linarith : 0 < a/2).trans hr.1
      have hAne : A r ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/4).trans (hAz r hr))
      refine ⟨?_,⟨hp,by linarith [hr.2]⟩⟩
      change f r ≠ 0
      dsimp [f,r162Shape]
      simp only [r162_cut_core a r ha hr.2.le,mul_one,zero_mul,add_zero,norm_mul,
        Complex.norm_real,Real.norm_of_nonneg hp.le]
      exact pow_ne_zero _ (mul_ne_zero hp.ne' (norm_ne_zero_iff.mpr hAne))
  have hpos : 0 < ∫ r, f r ∂μ := by
    exact (integral_pos_iff_support_of_nonneg (fun r => by dsimp [f]; positivity) hi).2 hmass
  unfold r162Center
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*a)]
  have hk : 0 < hartreeKappa := by unfold hartreeKappa; positivity
  exact mul_pos (by positivity) hpos

private theorem r162_center_one_lt (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B)
    (a : ℝ) (ha : 0 < a) (ha' : 2*a ≤ 1/4)
    (hAb : ∀ r ∈ Icc (0:ℝ) (2*a), ‖A r‖+‖B r‖ ≤ 1) : r162Center A B a 1 < 1 := by
  have hf : Continuous (fun r => ‖r162Shape A B a 1 r‖^4) :=
    ((r162_shape_joint A B hA hB a).comp (continuous_const.prodMk continuous_id)).norm.pow 4
  have hb (r : ℝ) (hr : r ∈ Icc (0:ℝ) (2*a)) : ‖r162Shape A B a 1 r‖^4 ≤ (1/4:ℝ)^4 := by
    have hk := r162_cut_bounds a r
    apply pow_le_pow_left₀ (norm_nonneg _) _ 4
    rw [r162Shape,norm_smul,Real.norm_of_nonneg (mul_nonneg hr.1 hk.1),one_smul]
    calc
      _ ≤ (r*r162Cut a r)*1 :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (hAb r hr)) (mul_nonneg hr.1 hk.1)
      _ ≤ r := by rw [mul_one]; exact mul_le_of_le_one_right hr.1 hk.2
      _ ≤ 1/4 := hr.2.trans ha'
  have hI : (∫ r in (0:ℝ)..(2*a), ‖r162Shape A B a 1 r‖^4) ≤ (1/4:ℝ)^5 := by
    have h := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 2*a)
      (hf.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const hb
    apply h.trans
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ha' (by norm_num : 0 ≤ (1/4:ℝ)^4)]
  have hκ : (4*Real.pi*hartreeKappa) = 12/Real.pi := by
    unfold hartreeKappa
    field_simp [Real.pi_ne_zero]
    ring
  rw [r162Center,hκ]
  apply (mul_le_mul_of_nonneg_left hI (by positivity)).trans_lt
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ Real.pi_pos).2
  nlinarith [Real.pi_gt_three]

theorem r162_calibrate_affine_radiation (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B)
    (hA0 : ‖A 0‖ = 1/2) (hB0 : B 0 = 0) :
    ∃ a > 0, ∃ m ∈ Ioo (0:ℝ) 1,
      m = hartreeKappa*∫ y : Item14.X, Item14.densityRow (r162Radiation A B a m) 0 y ∧
      ∀ x : Item14.X, ‖x‖ ≤ a →
        r162Radiation A B a m x = ‖x‖ • (A ‖x‖+m • B ‖x‖) := by
  have hAn : ∀ᶠ r in 𝓝 (0:ℝ), ‖A r‖ ∈ Ioo (1/4:ℝ) (3/4) := by
    exact hA.norm.continuousAt.eventually
      (Ioo_mem_nhds (by change (1/4:ℝ) < ‖A 0‖; rw [hA0]; norm_num) (by change ‖A 0‖ < (3/4:ℝ); rw [hA0]; norm_num))
  have hBn : ∀ᶠ r in 𝓝 (0:ℝ), ‖B r‖ < 1/4 :=
    hB.norm.continuousAt.eventually (Iio_mem_nhds (by change ‖B 0‖ < (1/4:ℝ); rw [hB0,norm_zero]; norm_num))
  have h := hAn.and hBn
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.1 h
  let a := min (ε/4) (1/8)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha' : 2*a ≤ 1/4 := by have h := min_le_right (ε/4) (1/8:ℝ); dsimp [a]; linarith
  have hn (r : ℝ) (hr : r ∈ Icc (0:ℝ) (2*a)) : ‖A r‖ ∈ Ioo (1/4:ℝ) (3/4) ∧ ‖B r‖ < 1/4 := by
    apply he
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
    have hh : a ≤ ε/4 := min_le_left _ _
    linarith [hr.2]
  let g : ℝ → ℝ := fun m => m-r162Center A B a m
  have hc : Continuous g := continuous_id.sub (r162_center_continuous A B hA hB a)
  have h0 : g 0 < 0 := sub_neg.mpr (r162_center_zero_pos A B hA hB a ha (fun r hr =>
    (hn r ⟨by linarith [hr.1],by linarith [hr.2]⟩).1.1))
  have h1 : 0 < g 1 := sub_pos.mpr (r162_center_one_lt A B hA hB a ha ha' (fun r hr =>
    by have hn' := hn r hr; linarith [hn'.1.2,hn'.2]))
  obtain ⟨m,hm,hgm⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Icc (g 0) (g 1) from ⟨h0.le,h1.le⟩)
  have hm0 : 0 < m := lt_of_le_of_ne hm.1 (fun h => h0.ne (h.symm ▸ hgm))
  have hm1 : m < 1 := lt_of_le_of_ne hm.2 (fun h => h1.ne' (h ▸ hgm))
  refine ⟨a,ha,m,⟨hm0,hm1⟩,?_,?_⟩
  · exact (sub_eq_zero.mp hgm).trans (r162_center_representation A B hA hB a m ha)
  · intro x hx
    simp only [r162Radiation,r162Shape,r162_cut_core a ‖x‖ ha hx,mul_one]

private def r162Base (r : ℝ) : ℂ :=
  Complex.I*((1/2:ℝ)-r^2/32+(Real.pi/60)*r^3 : ℝ)

private def r162SimilarityRadiation (L : ℂ) (r : ℝ) : ℂ :=
  Complex.I*(-(Real.pi/8)*r/6+(3*Real.pi/1280)*r^3 : ℝ)+
    (r:ℂ)^4*(-(Complex.I/120)*L)+(Complex.I/40)*((r^3*(r*Real.log r):ℝ):ℂ)

theorem r162_calibrated_similarity_radiation (L : ℂ) :
    ∃ a > 0, ∃ m ∈ Ioo (0:ℝ) 1,
      m = hartreeKappa*∫ y : Item14.X,
        Item14.densityRow (r162Radiation r162Base (r162SimilarityRadiation L) a m) 0 y ∧
      ∀ x : Item14.X, ‖x‖ ≤ a →
        r162Radiation r162Base (r162SimilarityRadiation L) a m x =
          ‖x‖ • (r162Base ‖x‖+m • r162SimilarityRadiation L ‖x‖) := by
  apply r162_calibrate_affine_radiation
  · unfold r162Base
    fun_prop
  · have hlog := (continuous_id.pow 3).mul Real.continuous_mul_log
    unfold r162SimilarityRadiation
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))).add
      (((Complex.continuous_ofReal.comp continuous_id).pow 4).mul continuous_const)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hlog))
  · norm_num [r162Base,norm_mul,Complex.norm_I]
  · norm_num [r162SimilarityRadiation]

#print axioms r162_calibrated_similarity_radiation
end HBL.V7.Item50
end


/-! Exact physical logarithmic and polynomial jets on the outer side
of the similarity transition. -/
noncomputable section
open Complex
namespace HBL.V7.Item50

def r171RadialComplexLap (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv f) r+(2/(r:ℂ))*deriv f r

private def r171LogRow (n : ℕ) (D E : ℂ) (r : ℝ) : ℂ :=
  (r:ℂ)^n*(D*(Real.log r:ℂ)+E)

private def r171LogLinear (n : ℕ) (D E : ℂ) (r : ℝ) : ℂ :=
  (n:ℂ)*(D*(Real.log r:ℂ)+E)+D

private theorem r171_pow_div (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) :
    (r:ℂ)^(n-1) = (r:ℂ)^n/(r:ℂ) := by
  have h := Nat.sub_add_cancel hn
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hr.ne')).2
  rw [← pow_succ,h]

private theorem r171_log_coeff_deriv (D E : ℂ) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => D*(Real.log r:ℂ)+E) (D/(r:ℂ)) r := by
  simpa only [Complex.ofReal_inv,div_eq_mul_inv] using
    (((Real.hasDerivAt_log hr.ne').ofReal_comp).const_mul D).add_const E

private theorem r171_log_row_deriv (n : ℕ) (hn : 1 ≤ n) (D E : ℂ) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (r171LogRow n D E) ((r:ℂ)^n/(r:ℂ)*r171LogLinear n D E r) r := by
  unfold r171LogRow r171LogLinear
  apply ((r147_pow_deriv r n).mul (r171_log_coeff_deriv D E r hr)).congr_deriv
  rw [r171_pow_div n hn r hr]
  ring

private theorem r171_pow_div_deriv (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => (r:ℂ)^n/(r:ℂ)) (((n:ℂ)-1)*(r:ℂ)^n/(r:ℂ)^2) r := by
  have hz := Complex.ofReal_ne_zero.mpr hr.ne'
  apply ((r147_pow_deriv r n).div (r147_cast_deriv r) hz).congr_deriv
  rw [r171_pow_div n hn r hr]
  field_simp [hz]

private theorem r171_log_row_laplacian (n : ℕ) (hn : 1 ≤ n) (D E : ℂ) (r : ℝ) (hr : 0 < r) :
    r171RadialComplexLap (r171LogRow n D E) r =
      (r:ℂ)^n/(r:ℂ)^2*((n:ℂ)*((n:ℂ)+1)*(D*(Real.log r:ℂ)+E)+(2*(n:ℂ)+1)*D) := by
  have hz := Complex.ofReal_ne_zero.mpr hr.ne'
  have hA : HasDerivAt (r171LogLinear n D E) ((n:ℂ)*(D/(r:ℂ))) r := by
    unfold r171LogLinear
    exact ((r171_log_coeff_deriv D E r hr).const_mul (n:ℂ)).add_const D
  have hB := (r171_pow_div_deriv n hn r hr).mul hA
  have hEq : deriv (r171LogRow n D E) =ᶠ[nhds r]
      ((fun x : ℝ => (x:ℂ)^n/(x:ℂ)) * r171LogLinear n D E) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (r171_log_row_deriv n hn D E x hx).deriv
  have hB' := hB.congr_of_eventuallyEq hEq
  unfold r171RadialComplexLap
  rw [hB'.deriv,(r171_log_row_deriv n hn D E r hr).deriv]
  unfold r171LogLinear
  field_simp [hz]
  ring

def r171OuterW5 (m : ℝ) (B₅ : ℂ) : ℝ → ℂ :=
  r171LogRow 5 (I*(m:ℂ)/40) B₅

def r171OuterH3 (m : ℝ) (B₅ : ℂ) : ℝ → ℂ :=
  r171LogRow 3 (3*(m:ℂ)/4) (2*(m:ℂ)/5-30*I*B₅)

def r171OuterQ1 (m : ℝ) (B₅ : ℂ) : ℝ → ℂ :=
  r171LogRow 1 (-9*I*(m:ℂ)/2) (-103*I*(m:ℂ)/20-180*B₅)

theorem r171_outer_first_jet (m : ℝ) (B₅ : ℂ) (r : ℝ) (hr : 0 < r) :
    -I*r171RadialComplexLap (r171OuterW5 m B₅) r+(m:ℂ)*(r:ℂ)^3/8 =
      r171OuterH3 m B₅ r := by
  rw [r171OuterW5,r171_log_row_laplacian 5 (by decide) _ _ r hr]
  unfold r171OuterH3 r171LogRow
  norm_num
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  ring_nf
  simp [Complex.I_sq]
  ring

theorem r171_outer_second_jet (m : ℝ) (B₅ : ℂ) (r : ℝ) (hr : 0 < r) :
    (-I/2)*(r171RadialComplexLap (r171OuterH3 m B₅) r+(m:ℂ)*(r:ℂ)/4) =
      r171OuterQ1 m B₅ r := by
  rw [r171OuterH3,r171_log_row_laplacian 3 (by decide) _ _ r hr]
  unfold r171OuterQ1 r171LogRow
  norm_num
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  ring_nf
  simp [Complex.I_sq]
  ring

theorem r171_outer_laplacian_jet (m : ℝ) (B₅ : ℂ) (r : ℝ) (hr : 0 < r) :
    r171RadialComplexLap (r171OuterQ1 m B₅) r =
      (-9*I*(m:ℂ)*(Real.log r:ℂ)-119*I*(m:ℂ)/5-360*B₅)/(r:ℂ) := by
  rw [r171OuterQ1,r171_log_row_laplacian 1 (by decide) _ _ r hr]
  norm_num
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  ring

#print axioms r171_outer_first_jet
#print axioms r171_outer_second_jet
#print axioms r171_outer_laplacian_jet
end HBL.V7.Item50
end



/-! A derivative bound for the actual affine reconstruction from the
weighted integrability of its original-source equation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

set_option maxHeartbeats 1800000 in
theorem r175_second_profile_with_log_inputs (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0)
    (D : ℝ) (hD : 0 ≤ D) (hb : ∀ r > 0, |f r| ≤ D ∧ |f r| ≤ D/r) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = 0 ∧
      (∀ r > 0, DifferentiableAt ℝ q r ∧ DifferentiableAt ℝ (deriv q) r ∧
        hPlusApply q r = f r) ∧
      MemLp (fun r => weightedGreenDecay r*q r) 2 halfLineMeasure ∧
      (∃ a d C : ℝ, Tendsto (fun r => q r-r99SecondProfileModel f r-a*r) atTop (𝓝 d) ∧
        ∀ r > 2, |deriv q r-deriv (r99SecondProfileModel f) r| ≤ C) := by
  let p := r99SecondProfileModel f
  let g : ℝ → ℝ := fun r => 3*potential r*p r+nonlocalApply p r
  have he := r99_model_equation f hf
  have hp : Continuous p :=
    continuous_iff_continuousAt.mpr fun r => (he.2.1 r).continuousAt
  have hpw := r102_model_weighted_memLp f hf D hD (r99_model_bound f hf h0 D hD hb)
  have hg : Continuous g :=
    (((continuous_const.mul potential_continuous).mul hp).add
      (nonlocalApply_continuous_of_weighted_memLp p hpw))
  let σ : ℝ := 7/4
  have hlocal (v : ℝ → ℝ) (hv : Continuous v)
      (hvw : MemLp (fun r => weightedGreenDecay r*v r) 2 halfLineMeasure) :
      InWeightedL2 σ (fun r => 3*potential r*v r) := by
    have hi : MemLp (fun r => ‖9*(weightedGreenDecay r*v r)‖) 2 halfLineMeasure :=
      (hvw.const_mul (9:ℝ)).norm
    unfold InWeightedL2
    refine hi.mono' (((affineJapaneseWeight_continuous σ).mul
      ((continuous_const.mul potential_continuous).mul hv)).aestronglyMeasurable.restrict) ?_
    filter_upwards with r
    have hw : 0 ≤ affineJapaneseWeight σ r := by unfold affineJapaneseWeight; positivity
    have hwm : affineJapaneseWeight σ r ≤ 1+r^2 := by
      unfold affineJapaneseWeight σ
      calc
        _ ≤ (1+r^2)^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg r]) (by norm_num)
        _ = _ := Real.rpow_one _
    have hp0 : 0 ≤ potential r := by unfold potential; positivity
    change ‖affineJapaneseWeight σ r * (3*potential r*v r)‖ ≤
      ‖9*(weightedGreenDecay r*v r)‖
    rw [norm_mul,Real.norm_of_nonneg hw]
    calc
      _ ≤ (1+r^2)*‖3*potential r*v r‖ :=
        mul_le_mul_of_nonneg_right hwm (norm_nonneg _)
      _ = _ := by
        rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (by norm_num) hp0)]
        unfold potential weightedGreenDecay
        rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (9:ℝ)),
          Real.norm_of_nonneg (by positivity : 0 ≤ (1+r^2)⁻¹)]
        field_simp; ring
  have hgl := hlocal p hp hpw
  have hgn : InWeightedL2 σ (nonlocalApply p) :=
    general_nonlocal_source_weighted σ (by norm_num [σ]) p hpw
  have hgw : InWeightedL2 σ g := by
    unfold InWeightedL2 at *
    have heq : (fun r => affineJapaneseWeight σ r * g r) =
        (fun r => affineJapaneseWeight σ r*(3*potential r*p r)) +
          (fun r => affineJapaneseWeight σ r*nonlocalApply p r) := by
      funext r
      simp only [g,mul_add,Pi.add_apply]
    rw [heq]
    exact hgl.add hgn
  have hz : InWeightedL2 σ (fun _ : ℝ => (0:ℝ)) := by
    unfold InWeightedL2
    simp only [mul_zero]
    exact MemLp.zero
  obtain ⟨_,u,_,_,_,hu,_,hdu⟩ := exists_actualInner_classical_affine
    σ (by norm_num [σ]) (by norm_num [σ]) g (fun _ => 0)
    hgw hz hg continuous_const
  have huw := hu.2.2.1 2 (by norm_num)
  have hweight : affineJapaneseWeight (-2) = weightedGreenDecay := by
    funext r
    rw [affineJapaneseWeight,weightedGreenDecay,show (-2:ℝ)/2 = -1 by norm_num,
      Real.rpow_neg_one]
  unfold InWeightedL2 at huw
  rw [hweight] at huw
  let W : ℝ → ℝ := fun r => -(3*potential r*u r+nonlocalApply u r+g r)
  have hWu : InWeightedL2 σ W := by
    have h1 := hlocal u hu.1 huw
    have h2 := general_nonlocal_source_weighted σ (by norm_num [σ]) u huw
    unfold InWeightedL2 at h1 h2 hgw ⊢
    have hEq : (fun r => affineJapaneseWeight σ r*W r) =
      -((fun r => affineJapaneseWeight σ r*(3*potential r*u r))+
        (fun r => affineJapaneseWeight σ r*nonlocalApply u r)+
        (fun r => affineJapaneseWeight σ r*g r)) := by
      funext r
      simp only [W,Pi.add_apply,Pi.neg_apply]
      ring
    rw [hEq]
    exact ((h1.add h2).add hgw).neg
  have hWc : Continuous W :=
    (((continuous_const.mul potential_continuous).mul hu.1).add
      (nonlocalApply_continuous_of_weighted_memLp u huw) |>.add hg).neg
  have hWi : IntegrableOn W (Ioi (0:ℝ)) :=
    weightedSource_integrable σ (by norm_num [σ]) W hWu
  have hWDeriv (r : ℝ) (hr : 0 < r) : HasDerivAt (deriv u) (W r) r := by
    have e := (hdu r hr).2.2.2.2.1
    unfold hPlusApply at e
    apply (hdu r hr).2.1.hasDerivAt.congr_deriv
    change _ = -(3*potential r*u r+nonlocalApply u r+g r)
    linarith
  refine ⟨fun r => p r+u r,hp.add hu.1,?_,?_,?_,?_⟩
  · change p 0+u 0=0
    rw [show p 0=0 from he.1,hu.2.1,add_zero]
  · intro r hr
    have hu' := hdu r hr
    have hp' (y : ℝ) : DifferentiableAt ℝ p y := (he.2.1 y).differentiableAt
    have hpd (y : ℝ) : DifferentiableAt ℝ (deriv p) y := (he.2.2 y).differentiableAt
    have hd₁ := (hp' r).add hu'.1
    have hd₂ : DifferentiableAt ℝ (deriv (fun y => p y+u y)) r := by
      apply ((hpd r).add hu'.2.1).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact ((hp' y).hasDerivAt.add (hdu y hy).1.hasDerivAt).deriv
    refine ⟨hd₁,hd₂,?_⟩
    have hi := nonlocalApply_integrable_of_weighted_memLp p hpw hr.le
    have hj := nonlocalApply_integrable_of_weighted_memLp u huw hr.le
    rw [HBL.V7.Item19RadialReturn.hPlus_add_positive p u hr (fun y _ => hp' y)
      (fun y hy => (hdu y hy).1) (hpd r) hu'.2.1 hi hj,hu'.2.2.2.2.1]
    change -deriv (deriv p) r - 3*potential r*p r - nonlocalApply p r + g r = f r
    rw [(he.2.2 r).deriv]
    unfold g
    ring
  · have hs : (fun r => weightedGreenDecay r*(p r+u r)) =
        (fun r => weightedGreenDecay r*p r)+(fun r => weightedGreenDecay r*u r) := by
      funext r
      rw [Pi.add_apply,mul_add]
    rw [hs]
    exact hpw.add huw
  · obtain ⟨d,hd⟩ := hu.2.2.2
    let C := |deriv u 2|+(∫ r in Ioi (0:ℝ), |W r|)
    refine ⟨HBL.Profile.ActualInner.actualPlusCharge g,d,C,?_,?_⟩
    · apply hd.congr'
      filter_upwards with r
      change _ = (p r+u r)-p r-_
      ring
    · intro r hr
      have hp' (x : ℝ) : DifferentiableAt ℝ p x := (he.2.1 x).differentiableAt
      have hu' := (hdu r (by linarith)).1
      change |deriv (fun x => p x+u x) r-deriv p r| ≤ C
      rw [((hp' r).hasDerivAt.fun_add hu'.hasDerivAt).deriv,add_sub_cancel_left]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := deriv u) (f' := W) (a := (2:ℝ)) (b := r)
        (fun x hx => hWDeriv x (lt_of_lt_of_le (by norm_num) ((uIcc_of_le hr.le ▸ hx).1)))
        (hWc.intervalIntegrable 2 r)
      have hbd : |deriv u r-deriv u 2| ≤ ∫ x in Ioi (0:ℝ), |W x| := by
        rw [← hFTC,← Real.norm_eq_abs]
        apply (intervalIntegral.norm_integral_le_integral_norm hr.le).trans
        rw [intervalIntegral.integral_of_le hr.le]
        exact setIntegral_mono_set hWi.abs (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun _ hx => (by norm_num : (0:ℝ)<2).trans hx.1)
      have hs := abs_add_le (deriv u r-deriv u 2) (deriv u 2)
      rw [sub_add_cancel] at hs
      exact hs.trans ((add_le_add hbd le_rfl).trans_eq (add_comm _ _))

#print axioms r175_second_profile_with_log_inputs
end HBL.V7.Item50
end



/-! The free part of the real second profile grows logarithmically
after undoing the radial conjugation. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item50

private theorem r115_first_primitive_log_bound (f : ℝ → ℝ) (hf : Continuous f)
    (D : ℝ) (hD : 0 ≤ D) (hq : ∀ r ≥ 0, ‖f r‖ ≤ D)
    (ht : ∀r > 0, ‖f r‖ ≤ D/r) (s : ℝ) (hs : 0 ≤ s) :
    ‖r99Primitive f s‖ ≤ D*(1+Real.log (max 1 s)) := by
  have hsmall (r : ℝ) (hr : 0 ≤ r) : ‖r99Primitive f r‖ ≤ D*r := by
    have h := r52_outer_primitive_bound (ContinuousLinearMap.id ℝ ℝ) f r 0 D hr
      (by norm_num) (hf.intervalIntegrable _ _)
      (fun y hy => by simpa only [Real.rpow_zero,mul_one] using hq y hy.1)
    simpa only [r52OuterPrimitive,r99Primitive,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.norm_id,one_mul,zero_add,Real.rpow_one,div_one] using h
  by_cases hs1 : s ≤ 1
  · rw [max_eq_left hs1,Real.log_one,add_zero,mul_one]
    exact (hsmall s hs).trans (mul_le_of_le_one_right hD hs1)
  · have h1 : 1 ≤ s := (lt_of_not_ge hs1).le
    have h1s : IntervalIntegrable (fun x : ℝ => D/x) volume 1 s := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le h1]
      exact continuousOn_const.div continuousOn_id (fun x hx => (zero_lt_one.trans_le hx.1).ne')
    have htail : ‖∫ y in (1:ℝ)..s, f y‖ ≤ D*Real.log s := by
      calc
        _ ≤ ∫ y in (1:ℝ)..s, ‖f y‖ := intervalIntegral.norm_integral_le_integral_norm h1
        _ ≤ ∫ y in (1:ℝ)..s, D/y :=
          intervalIntegral.integral_mono_on h1 (hf.intervalIntegrable _ _).norm h1s
            (fun y hy => ht y (zero_lt_one.trans_le hy.1))
        _ = _ := by
          simp_rw [div_eq_mul_inv]
          rw [intervalIntegral.integral_const_mul,
            integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le h1),div_one]
    rw [max_eq_right h1, r99Primitive,
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (0:ℝ) 1)
        (hf.intervalIntegrable 1 s)]
    exact (norm_add_le _ _).trans
      ((add_le_add ((hsmall 1 zero_le_one).trans_eq (mul_one D)) htail).trans_eq (by ring))

theorem r115_second_model_log_bound (f : ℝ → ℝ) (hf : Continuous f)
    (D : ℝ) (hD : 0 ≤ D) (h0 : f 0 = 0)
    (hb : ∀ r > 0, |f r| ≤ D ∧ |f r| ≤ D/r) (r : ℝ) (hr : 1 ≤ r) :
    |r99SecondProfileModel f r| ≤ D*r*(1+Real.log r) := by
  have hq (s : ℝ) (hs : 0 ≤ s) : ‖f s‖ ≤ D := by
    rcases hs.eq_or_lt with hz | hs
    · simpa only [← hz,h0,norm_zero] using hD
    · rw [Real.norm_eq_abs]
      exact (hb s hs).1
  have ht (s : ℝ) (hs : 0 < s) : ‖f s‖ ≤ D/s := by
    rw [Real.norm_eq_abs]
    exact (hb s hs).2
  have hcont : Continuous (r99Primitive f) :=
    continuous_iff_continuousAt.mpr (fun s => (r99_primitive_deriv f hf s).continuousAt)
  have hbound (s : ℝ) (hs : s ∈ Icc (0:ℝ) r) :
      ‖r99Primitive f s‖ ≤ D*(1+Real.log r) := by
    refine (r115_first_primitive_log_bound f hf D hD hq ht s hs.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ hD
    exact add_le_add le_rfl
      (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le hr hs.2))
  have hi := hcont.intervalIntegrable (μ := volume) (0:ℝ) r
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [r99SecondProfileModel,r99Primitive,abs_neg,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ s in (0:ℝ)..r, ‖r99Primitive f s‖ := intervalIntegral.norm_integral_le_integral_norm hr0
    _ ≤ ∫ _ : ℝ in (0:ℝ)..r, D*(1+Real.log r) :=
      intervalIntegral.integral_mono_on hr0 hi.norm intervalIntegrable_const hbound
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]; ring

#print axioms r115_second_model_log_bound
end HBL.V7.Item50
end


/-! The real quadratic profile from the actual nonlocal source has a
logarithmic far-field envelope and a matching first derivative bound. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole

set_option maxHeartbeats 1500000 in
theorem r116_actual_second_profile_log :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = 0 ∧
      (∀ r > 0, DifferentiableAt ℝ q r ∧ DifferentiableAt ℝ (deriv q) r ∧
        hPlusApply q r = r95SecondProfileSource r) ∧
      MemLp (fun r => weightedGreenDecay r*q r) 2 halfLineMeasure ∧
      ∃ K > 0, ∀ r ≥ 3, |q r/r| ≤ K*(1+Real.log r) ∧
        |deriv q r| ≤ K*(1+Real.log r) := by
  let f := r103SecondSourceExtension
  let p := r99SecondProfileModel f
  have hf : Continuous f := r103_secondSource_continuous
  have h0 : f 0 = 0 := by simp [f,r103SecondSourceExtension]
  obtain ⟨D,hD,hb⟩ := r95_second_profile_source_bound
  have hb' (r : ℝ) (hr : 0 < r) : |f r| ≤ D ∧ |f r| ≤ D/r := by
    simpa only [f,r103SecondSourceExtension,ite_eq_left hr] using ⟨(hb r hr).1,(hb r hr).2.1⟩
  have hqsrc (r : ℝ) (hr : 0 ≤ r) : ‖f r‖ ≤ D := by
    rcases hr.eq_or_lt with h | hp
    · rw [← h,h0,norm_zero]
      exact hD.le
    · rw [Real.norm_eq_abs]
      exact (hb' r hp).1
  have htsrc (r : ℝ) (hr : 0 < r) : ‖f r‖ ≤ D/r := by
    rw [Real.norm_eq_abs]
    exact (hb' r hr).2
  obtain ⟨q,hqc,hq0,hq,hw,a,d,C,ht,hd⟩ :=
    r175_second_profile_with_log_inputs f hf h0 D hD.le hb'
  let e : ℝ → ℝ := fun r => q r-p r-a*r
  have hpe := r99_model_equation f hf
  have hp : Continuous p :=
    continuous_iff_continuousAt.mpr fun r => (hpe.2.1 r).continuousAt
  have he : Continuous e := (hqc.sub hp).sub (continuous_const.mul continuous_id)
  obtain ⟨R,hR⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (3:ℝ) (max 3 R)) he.continuousOn
  let U := |M|+|d|+1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hu (r : ℝ) (hr : 3 ≤ r) : |e r| ≤ U := by
    by_cases h : r ≤ max 3 R
    · have hh := hM r ⟨hr,h⟩
      rw [← Real.norm_eq_abs]
      exact hh.trans (by dsimp [U]; linarith [le_abs_self M,abs_nonneg d])
    · have hh := hR r ((le_max_right 3 R).trans (le_of_lt (lt_of_not_ge h)))
      change dist (e r) d < 1 at hh
      rw [Real.dist_eq] at hh
      have hq : |e r| ≤ |e r-d|+|d| := by simpa only [sub_add_cancel] using abs_add_le (e r-d) d
      exact hq.trans (by dsimp [U]; linarith [abs_nonneg M])
  let K := D+|a|+U+|C|+1
  refine ⟨q,hqc,hq0,fun r hr => ?_,hw,K,by dsimp [K]; positivity,fun r hr => ?_⟩
  · simpa only [f,r103SecondSourceExtension,ite_eq_left hr] using hq r hr
  · have hr1 : 1 ≤ r := (by norm_num : (1:ℝ) ≤ 3).trans hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hl : 1 ≤ 1+Real.log r := by linarith [Real.log_nonneg hr1]
    have hpb : |p r| ≤ D*r*(1+Real.log r) := r115_second_model_log_bound f hf D hD.le h0 hb' r hr1
    have hp' : |deriv p r| ≤ D*(1+Real.log r) := by
      rw [(hpe.2.1 r).deriv,abs_neg]
      rw [← Real.norm_eq_abs]
      simpa only [max_eq_right hr1] using r115_first_primitive_log_bound f hf D hD.le hqsrc htsrc r hr0.le
    have hqa : |q r| ≤ |p r|+|a| * r+|e r| := by
      rw [show q r = p r+a*r+e r by dsimp [e]; ring]
      exact (abs_add_le _ _).trans (add_le_add
        (by simpa only [abs_mul,abs_of_pos hr0] using abs_add_le (p r) (a*r)) le_rfl)
    have hda : |deriv q r-deriv p r| ≤ |C| :=
      (hd r (lt_of_lt_of_le (by norm_num : (2:ℝ)<3) hr)).trans (le_abs_self _)
    have hq' : |deriv q r| ≤ |deriv p r|+|a|+|C| := by
      have hcomb := abs_add_le (deriv p r) (deriv q r-deriv p r)
      rw [show deriv p r+(deriv q r-deriv p r) = deriv q r by ring] at hcomb
      exact (hcomb.trans (add_le_add le_rfl hda)).trans (by linarith [abs_nonneg a])
    constructor
    · rw [abs_div,abs_of_pos hr0]
      apply (div_le_iff₀ hr0).2
      have hAU : |a| * r ≤ |a| * (1+Real.log r)*r :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) hl) hr0.le
      have hUr : U ≤ U*(1+Real.log r)*r :=
        (le_mul_of_one_le_right hU hl).trans
          (le_mul_of_one_le_right (by positivity : 0 ≤ U*(1+Real.log r)) hr1)
      have hrest : 0 ≤ (|C|+1)*(1+Real.log r)*r := by positivity
      calc
        _ ≤ D*r*(1+Real.log r)+|a| * r+U := hqa.trans (add_le_add (add_le_add hpb le_rfl) (hu r hr))
        _ ≤ K*(1+Real.log r)*r := by dsimp [K]; linarith only [hAU,hUr,hrest]
    · have hrest : |a|+|C| ≤ (|a|+U+|C|+1)*(1+Real.log r) :=
        (by linarith : |a|+|C| ≤ (|a|+U+|C|+1)).trans
          (le_mul_of_one_le_right (by positivity) hl)
      calc
        _ ≤ D*(1+Real.log r)+|a|+|C| := hq'.trans (add_le_add (add_le_add hp' le_rfl) le_rfl)
        _ ≤ K*(1+Real.log r) := by dsimp [K]; linarith only [hrest]

#print axioms r116_actual_second_profile_log
end HBL.V7.Item50
end



/-! The phase source from the actual monopole, the actual first Hartree
potential, and the explicit scaling profile. The potential is extended at
the origin by its Cartesian integral. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole

private def r119DilationA (r : ℝ) : ℝ :=
  deriv monopoleLogModel r + monopoleAffineSlope * deriv model r +
    halfLineGreenTail monopoleRemainderSource r - r92A r / 2

private theorem r119_dilationA_eq {r : ℝ} (hr : 0 < r) :
    r119DilationA r = dilationGenerator r92A r := by
  have he := (r92_A_eventuallyEq hr).deriv_eq
  unfold r119DilationA
  rw [r92_A_eq hr.ne',← monopoleRadialProfile_dilation_green_eq hr]
  unfold dilationGenerator
  rw [he,r92_A_eq hr.ne']

private theorem r119_dilationA_continuousOn : ContinuousOn r119DilationA (Ici 0) := by
  have hlog : Continuous (deriv monopoleLogModel) :=
    (contDiff_infty_iff_deriv.mp monopoleLogModel_contDiff_infty).2.continuous
  have hm : Continuous (deriv model) :=
    (contDiff_infty_iff_deriv.mp model_contDiff_infty).2.continuous
  have ht : ContinuousOn (halfLineGreenTail monopoleRemainderSource) (Ici 0) := by
    intro r hr
    rcases (show 0 ≤ r from hr).eq_or_lt with h0 | hp
    · rw [← h0]
      exact (halfLineGreenTail_hasDerivWithinAt_zero
        monopoleRemainderSource_continuous monopoleRemainderSource_integrable).continuousWithinAt
    · exact (halfLineGreenTail_hasDerivAt
        monopoleRemainderSource_continuous monopoleRemainderSource_integrable hp).continuousAt.continuousWithinAt
  exact ((hlog.continuousOn.add (hm.const_mul _).continuousOn).add ht).sub
    (r92_A_continuousOn.div_const 2)

private def r119FirstDensity (r : ℝ) : ℝ := 4*bubble r^3*r92A r

private def r119FirstPotential (r : ℝ) : ℝ :=
  hartreeKappa * ∫ y : Item14.X, physicalHartreeKernel (r • HBL.V7.Spherical.axis-y) *
    r119FirstDensity ‖y‖

private theorem r119_firstDensity_bounds :
    Measurable r119FirstDensity ∧ ContinuousOn r119FirstDensity (Ici 0) ∧
      ∀ r ≥ 0, |r119FirstDensity r| ≤ (4*(monopoleRadialBoundConstant+|r92A 0|))*bubble r^2 := by
  have hm := bubble_contDiff_infty.continuous.measurable
  have hc := bubble_contDiff_infty.continuous.continuousOn (s := Ici (0:ℝ))
  refine ⟨(measurable_const.mul (hm.pow_const (3:ℕ))).mul r92_A_measurable,
    ((hc.pow 3).const_mul 4).mul r92_A_continuousOn,?_⟩
  intro r hr
  have hA : |r92A r| ≤ monopoleRadialBoundConstant+|r92A 0| := by
    rcases hr.eq_or_lt with h0 | hp
    · rw [← h0]
      exact le_add_of_nonneg_left monopoleRadialBoundConstant_pos.le
    · exact (r92_A_bound r hp).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hW : bubble r^3 ≤ bubble r^2 := by
    simpa only [pow_succ] using mul_le_of_le_one_right (sq_nonneg (bubble r)) (bubble_le_one r)
  have hM : 0 ≤ monopoleRadialBoundConstant+|r92A 0| :=
    add_nonneg monopoleRadialBoundConstant_pos.le (abs_nonneg _)
  unfold r119FirstDensity
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (bubble_nonneg r) 3))]
  calc
    _ ≤ 4*bubble r^2*(monopoleRadialBoundConstant+|r92A 0|) := by gcongr
    _ = _ := by ring

private theorem r119_firstPotential_eq {r : ℝ} (hr : 0 < r) :
    r119FirstPotential r = r95FirstPotential r := by
  let e : Item14.X := HBL.V7.Spherical.axis
  have hn : ‖r • e‖ = r := by
    rw [norm_smul,HBL.V7.Spherical.axis_norm,Real.norm_of_nonneg hr.le,mul_one]
  have hz : r • e ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact hr)
  obtain ⟨hm,_,hb⟩ := r119_firstDensity_bounds
  let M := 4*(monopoleRadialBoundConstant+|r92A 0|)
  have hM : 0 ≤ M := mul_nonneg (by norm_num)
    (add_nonneg monopoleRadialBoundConstant_pos.le (abs_nonneg _))
  have hrow := (r95_radial_potential_bound r119FirstDensity hm M r hM hr
    (fun x hx => hb x hx.le)).1
  have hh := (HBL.V7.Item19PhysicalRieszRow.physical_riesz_row
    (r • e) hz r119FirstDensity hm (by rwa [hn])).2
  rw [hn] at hh
  change r119FirstPotential r = radialHartreePotential r119FirstDensity r
  rw [← hh]
  unfold r119FirstPotential physicalHartreeKernel
  simp only [norm_sub_rev,e]

private theorem r119_firstPotential_continuous : Continuous r119FirstPotential := by
  let ρ : Item14.X → ℝ := fun x => r119FirstDensity ‖x‖
  let M := 4*(monopoleRadialBoundConstant+|r92A 0|)
  have hM : 0 ≤ M := mul_nonneg (by norm_num)
    (add_nonneg monopoleRadialBoundConstant_pos.le (abs_nonneg _))
  obtain ⟨_,hc,hb⟩ := r119_firstDensity_bounds
  have hρ : Continuous ρ := hc.comp_continuous continuous_norm (fun _ => norm_nonneg _)
  have hbs (x : Item14.X) : |ρ x| ≤ M*r78SmoothKernel x := by
    have he : bubble ‖x‖^2 = r78SmoothKernel x := by
      rw [bubble,r78SmoothKernel,inv_pow,Real.sq_sqrt (by positivity)]
    simpa only [ρ,he] using hb ‖x‖ (norm_nonneg x)
  exact ((r98_cartesian_potential_continuous ρ hρ M hM hbs).const_mul hartreeKappa).comp
    (continuous_id.smul continuous_const)

private def r119PhaseSourceOnRay (m r : ℝ) : ℝ :=
  m*(2*(r119DilationA r-r92A r) +
    3*r97B r*bubble r^2*(1+r119FirstPotential r+6*bubble r*r92A r))

/-- The coefficient of the normalized imaginary residual at order five,
continued through the origin with its actual Hartree potential. -/
def r119PhaseSource (m r : ℝ) : ℝ := r119PhaseSourceOnRay m (max r 0)

private theorem r119_phaseSource_continuous (m : ℝ) : Continuous (r119PhaseSource m) := by
  have hW := bubble_contDiff_infty.continuous.continuousOn (s := Ici (0:ℝ))
  have h1 := (r119_dilationA_continuousOn.sub r92_A_continuousOn).const_mul 2
  have h2 := (((continuousOn_const : ContinuousOn (fun _ : ℝ => (1:ℝ)) (Ici 0)).add r119_firstPotential_continuous.continuousOn).add
    ((hW.mul r92_A_continuousOn).const_mul (6:ℝ)))
  have h3 := (((r108_B_continuous.continuousOn.const_mul (3:ℝ)).mul (hW.pow 2)).mul h2)
  have hc : ContinuousOn (r119PhaseSourceOnRay m) (Ici 0) := by
    unfold r119PhaseSourceOnRay
    convert (h1.add h3).const_mul m using 2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  exact hc.comp_continuous (continuous_id.max continuous_const) (fun r => le_max_right r 0)

private theorem r119_phaseSource_bounded (m : ℝ) :
    ∃ K ≥ 0, ∀ r ≥ 0, |r119PhaseSource m r| ≤ K := by
  obtain ⟨D,hD,hd⟩ := r92_A_dilation_bound
  let M := monopoleRadialBoundConstant
  let Mp := 4*(M+|r92A 0|)
  let P := 2*Real.pi*hartreeKappa*Mp*radialHartreeBubbleBoundConstant
  let K := |m| * (2*(D+M)+12*(1+P+6*M))
  have hM : 0 ≤ M := monopoleRadialBoundConstant_pos.le
  have hMp : 0 ≤ Mp := mul_nonneg (by norm_num) (add_nonneg hM (abs_nonneg _))
  have hP : 0 ≤ P := by
    dsimp [P]
    have hk : 0 ≤ hartreeKappa := by unfold hartreeKappa; positivity
    have hr := radialHartreeBubbleBoundConstant_pos
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb (r : ℝ) (hr : 0 < r) : |r119PhaseSource m r| ≤ K := by
    obtain ⟨hm,_,hρ⟩ := r119_firstDensity_bounds
    have hp : |r119FirstPotential r| ≤ P := by
      rw [r119_firstPotential_eq hr]
      exact (r95_radial_potential_bound r119FirstDensity hm Mp r hMp hr
        (fun x hx => hρ x hx.le)).2
    have hA := r92_A_bound r hr
    have hδ : |r119DilationA r-r92A r| ≤ D+M := by
      exact (abs_sub _ _).trans (add_le_add (by rw [r119_dilationA_eq hr]; exact hd r hr) hA)
    have hWB : |r97B r| * bubble r^2 ≤ 4 := by
      have hwb : (1+r)*bubble r^2 ≤ 2 := by
        rw [bubble,inv_pow,Real.sq_sqrt (by positivity),← div_eq_mul_inv]
        apply (div_le_iff₀ (by positivity : 0 < 1+r^2)).2
        nlinarith [sq_nonneg (r-1)]
      calc
        _ ≤ (2*(1+r))*bubble r^2 :=
          mul_le_mul_of_nonneg_right (r108_B_linear_bound r hr.le) (sq_nonneg _)
        _ = 2*((1+r)*bubble r^2) := by ring
        _ ≤ _ := by linarith
    have hWA : |6*bubble r*r92A r| ≤ 6*M := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (bubble_nonneg r))]
      calc
        _ ≤ (6*1)*M := by gcongr; exact bubble_le_one r
        _ = _ := by ring
    have hs : |1+r119FirstPotential r+6*bubble r*r92A r| ≤ 1+P+6*M := by
      apply (abs_add_le _ _).trans
      exact add_le_add ((abs_add_le _ _).trans (by simpa using add_le_add_left hp (1:ℝ))) hWA
    rw [r119PhaseSource,max_eq_left hr.le,r119PhaseSourceOnRay,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_add_le _ _).trans
    have hterm : |3*r97B r*bubble r^2*(1+r119FirstPotential r+6*bubble r*r92A r)| ≤
        12*(1+P+6*M) := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),
        abs_of_nonneg (sq_nonneg (bubble r)),mul_assoc (3:ℝ) |r97B r| (bubble r^2)]
      have hcoef : 3*(|r97B r| * bubble r^2) ≤ 12 := by linarith
      exact mul_le_mul hcoef hs (abs_nonneg _) (by norm_num)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hδ (by norm_num)) hterm
  refine ⟨K,hK,fun r hr => ?_⟩
  rcases hr.eq_or_lt with h0 | hp
  · rw [← h0]
    have ht : Tendsto (fun x => |r119PhaseSource m x|) (𝓝[>] (0:ℝ))
        (𝓝 |r119PhaseSource m 0|) :=
      ((r119_phaseSource_continuous m).abs.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with x hx
      exact hb x hx)
  · exact hb r hp

/-- Actual positive-radius phase-channel correction. The normalization is
the zero primitive used by the inverse, with the free resonance fixed. -/
theorem r119_actual_third_phase (m : ℝ) :
    let q := r107PhaseCorrection (r119PhaseSource m)
    Continuous q ∧ q 0 = 0 ∧ ∀ r > 0,
      DifferentiableAt ℝ q r ∧ DifferentiableAt ℝ (deriv q) r ∧
      hMinusApply q r = r*(m*(2*(dilationGenerator r92A r-r92A r)+
        3*r97B r*bubble r^2*(1+r95FirstPotential r+6*bubble r*r92A r))) := by
  obtain ⟨M,hM,hb⟩ := r119_phaseSource_bounded m
  obtain ⟨hc,h0,hq⟩ := r107_actual_phase_inverse _ (r119_phaseSource_continuous m) M hM hb
  refine ⟨hc,h0,fun r hr => ?_⟩
  obtain ⟨hd,hd2,he⟩ := hq r hr
  refine ⟨hd,hd2,?_⟩
  simpa only [r119PhaseSource,max_eq_left hr.le,r119PhaseSourceOnRay,
    r119_dilationA_eq hr,r119_firstPotential_eq hr] using he

#print axioms r119_actual_third_phase
end HBL.V7.Item50
end



/-! The first nonlocal correction has the actual inverse-radius bound.
This fixes the logarithmic far-field coefficient of the third phase
source without changing the Hartree polynomial. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private theorem r156_actual_firstPotential_decay :
    ∃ P ≥ 0, ∀ r > 0, |r119FirstPotential r| ≤ P/r := by
  let e : Item14.X := HBL.V7.Spherical.axis
  let M := 4*(monopoleRadialBoundConstant+|r92A 0|)
  let P := hartreeKappa*M*(∫ y : Item14.X, r155RieszProduct e y)
  have hκ : 0 ≤ hartreeKappa := by unfold hartreeKappa; positivity
  have hM : 0 ≤ M := by
    dsimp [M]
    have h := monopoleRadialBoundConstant_pos
    positivity
  have hProd (x y : Item14.X) : 0 ≤ r155RieszProduct x y :=
    mul_nonneg (r155_kernel_nonneg _) (r155_kernel_nonneg _)
  have hp : 0 ≤ P := mul_nonneg (mul_nonneg hκ hM) (integral_nonneg (hProd e))
  refine ⟨P,hp,?_⟩
  intro r hr
  let ρ : Item14.X → ℝ := fun y => physicalHartreeKernel (r • e-y)*r119FirstDensity ‖y‖
  have ⟨hρm,_,hρb⟩ := r119_firstDensity_bounds
  have hm : Measurable ρ := by
    unfold ρ physicalHartreeKernel
    fun_prop
  obtain ⟨hprod,heq⟩ := r155_riesz_product_ray e HBL.V7.Spherical.axis_norm r hr
  have hb : ∀ᵐ y : Item14.X ∂volume, ‖ρ y‖ ≤ M*r155RieszProduct (r • e) y := by
    filter_upwards [(volume : Measure Item14.X).ae_ne (0:Item14.X)] with y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hK : bubble ‖y‖^2 ≤ physicalHartreeKernel y := by
      unfold bubble physicalHartreeKernel
      rw [inv_pow,Real.sq_sqrt (by positivity)]
      exact inv_anti₀ (by positivity) (le_add_of_nonneg_left zero_le_one)
    dsimp [ρ]
    rw [abs_mul,abs_of_nonneg (r155_kernel_nonneg _),r155RieszProduct]
    calc
      _ ≤ physicalHartreeKernel (r • e-y)*(M*bubble ‖y‖^2) :=
        mul_le_mul_of_nonneg_left (hρb _ hy0.le) (r155_kernel_nonneg _)
      _ ≤ _ := by
        rw [mul_left_comm M (physicalHartreeKernel (r • e-y))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hM)
          (r155_kernel_nonneg _)
  have hmaj := hprod.const_mul M
  have hi := hmaj.mono' hm.aestronglyMeasurable hb
  change |hartreeKappa*(∫ y : Item14.X, ρ y)| ≤ P/r
  rw [abs_mul,abs_of_nonneg hκ]
  calc
    _ ≤ hartreeKappa*(∫ y : Item14.X, ‖ρ y‖) := mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm ρ) hκ
    _ ≤ hartreeKappa*(∫ y : Item14.X, M*r155RieszProduct (r • e) y) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hi.norm hmaj hb) hκ
    _ = _ := by rw [integral_const_mul,heq]; dsimp [P]; ring

private theorem r156_B_offset_bounded :
    ∃ D ≥ 0, ∀ r ≥ 3, |r97B r-r/6| ≤ D := by
  let D := Real.pi/3+4/3+1/12+32/3
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hlog0 := Real.log_nonneg hr1
  have hlog := Real.log_le_self hr0.le
  have hthird : |(4*Real.log r/3-1/12)/r| ≤ 4/3+1/12 := by
    rw [abs_div,abs_of_pos hr0]
    apply (div_le_iff₀ hr0).2
    have h := abs_sub (4*Real.log r/3) (1/12:ℝ)
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*Real.log r/3),abs_of_pos (by norm_num : (0:ℝ)<1/12)] at h
    exact h.trans (by linarith)
  have htail : 32/(3*r^2) ≤ (32/3:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 3*r^2)).2
    nlinarith [sq_nonneg (r-1)]
  have he : r97B r-r/6 =
      (r97B r-(r/6-Real.pi/3+(4*Real.log r/3-1/12)/r))+
        (-Real.pi/3+(4*Real.log r/3-1/12)/r) := by ring
  rw [he]
  have hsmall : |-Real.pi/3+(4*Real.log r/3-1/12)/r| ≤ Real.pi/3+(4/3+1/12) := by
    apply (abs_add_le _ _).trans
    have hπ : |-Real.pi/3| = Real.pi/3 := by rw [neg_div,abs_neg,abs_of_nonneg (by positivity)]
    rw [hπ]
    exact add_le_add le_rfl hthird
  calc
    _ ≤ 32/3+(Real.pi/3+(4/3+1/12)) := (abs_add_le _ _).trans
      (add_le_add ((r154_B_far r hr1).trans htail) hsmall)
    _ = _ := by dsimp [D]; ring

private theorem r156_actual_BW_tail :
    ∃ D ≥ 0, ∀ r ≥ 3, |3*r97B r*bubble r^2-1/(2*r)| ≤ D/r^2 := by
  obtain ⟨D,hD,hb⟩ := r156_B_offset_bounded
  refine ⟨3*D+1/2,by positivity,?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith
  have hW : bubble r^2 = (1+r^2)⁻¹ := by unfold bubble; rw [inv_pow,Real.sq_sqrt (by positivity)]
  have he : 3*r97B r*bubble r^2-1/(2*r) =
      3*(r97B r-r/6)/(1+r^2)-1/(2*r*(1+r^2)) := by
    rw [hW]
    field_simp [hr0.ne']
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_nonneg (by positivity : 0 ≤ 1+r^2),abs_of_nonneg (by positivity : 0 ≤ 1/(2*r*(1+r^2)))]
  have h1 : 3*|r97B r-r/6|/(1+r^2) ≤ 3*D/r^2 := by
    calc
      _ ≤ 3*D/(1+r^2) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb r hr) (by norm_num)) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_add_of_nonneg_left zero_le_one)
  have h2 : 1/(2*r*(1+r^2)) ≤ (1/2:ℝ)/r^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ r-1)]
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem r156_actual_phase_source_tail (m : ℝ) :
    ∃ D ≥ 0, ∀ r ≥ 3,
      |r119PhaseSource m r-
        m*(-monopoleAffineSlope+(5/2-3*monopoleTailConstant-3*Real.log r)/r)| ≤ D/r^2 := by
  obtain ⟨P,hP,hPdef⟩ := r156_actual_firstPotential_decay
  obtain ⟨D,hD,hBd⟩ := r156_actual_BW_tail
  let A := monopoleRadialBoundConstant
  let C := monopoleSourceDecayConstant
  let K := |m| * (4*C+D+(D+1/2)*(P+6*A))
  have hA : 0 ≤ A := monopoleRadialBoundConstant_pos.le
  have hC : 0 ≤ C := monopoleSourceDecayConstant_nonneg
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  let a := 2*(dilationGenerator r92A r-r92A r)
  let a₀ := -monopoleAffineSlope+(2-3*(Real.log r+monopoleTailConstant))/r
  let b := 3*r97B r*bubble r^2
  let b₀ := 1/(2*r)
  let c := r119FirstPotential r+6*bubble r*r92A r
  have hAerr : |a-a₀| ≤ 4*C/r^2 := r154_A_dilation_tail r (by linarith)
  have hBerr : |b-b₀| ≤ D/r^2 := hBd r hr
  have hBsize : |b| ≤ (D+1/2)/r := by
    have hdiv : D/r^2 ≤ D/r :=
      div_le_div_of_nonneg_left hD hr0 (by nlinarith [sq_nonneg (r-1)])
    have h := abs_add_le (b-b₀) b₀
    have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
    rw [sub_add_cancel,abs_of_nonneg hb₀] at h
    exact h.trans ((add_le_add (hBerr.trans hdiv) le_rfl).trans_eq (by dsimp [b₀]; ring))
  have hCsize : |c| ≤ (P+6*A)/r := by
    have hW : bubble r ≤ r⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hr0).2 (by simpa only [mul_comm] using radius_mul_bubble_le_one hr0.le)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (6:ℝ)),
      abs_of_nonneg (bubble_nonneg r)]
    calc
      _ ≤ P/r+(6*r⁻¹)*A := add_le_add (hPdef r hr0)
        (mul_le_mul (mul_le_mul_of_nonneg_left hW (by norm_num)) (r92_A_bound r hr0)
          (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have he : r119PhaseSource m r-
      m*(-monopoleAffineSlope+(5/2-3*monopoleTailConstant-3*Real.log r)/r) =
        m*((a-a₀)+(b-b₀)+b*c) := by
    rw [r119PhaseSource,max_eq_left hr0.le,r119PhaseSourceOnRay,r119_dilationA_eq hr0]
    dsimp [a,a₀,b,b₀,c]
    ring
  rw [he,abs_mul]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans
  rw [abs_mul]
  calc
    _ ≤ |m| * (4*C/r^2+D/r^2+((D+1/2)/r)*((P+6*A)/r)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add ((abs_add_le _ _).trans (add_le_add hAerr hBerr))
          (mul_le_mul hBsize hCsize (abs_nonneg _) (by positivity)))
        (abs_nonneg _)
    _ = _ := by dsimp [K]; ring

#print axioms r156_actual_phase_source_tail
end HBL.V7.Item50
end


/-! Carry the actual phase source asymptotic through the first primitive
of the zero-energy phase inverse. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private theorem r157_resonance_near_one (r : ℝ) (hr : 1 ≤ r) :
    |resonanceMinus r-1| ≤ 1/r^2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let R := Real.sqrt (1+r^2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hRs : R^2=1+r^2 := Real.sq_sqrt (by positivity)
  have hRr : r ≤ R := by
    by_contra! h
    have hp := mul_neg_of_neg_of_pos (sub_neg.mpr h) (add_pos hR hr0)
    nlinarith only [hRs,hp]
  have he : resonanceMinus r = r/R := by
    simp only [resonanceMinus_def,bubble,div_eq_mul_inv,R]
  rw [he,abs_of_nonpos (sub_nonpos.mpr ((div_le_one hR).2 hRr))]
  have heq : -(r/R-1) = 1/(R*(R+r)) := by
    have hp : 0 < R+r := add_pos hR hr0
    field_simp [hR.ne',hp.ne']
    nlinarith
  rw [heq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hp : 0 ≤ R*r := mul_nonneg hR.le hr0.le
  nlinarith only [hp,hRs]

private theorem r157_primitive_comparison (f p p' g : ℝ → ℝ) (a r : ℝ) (har : a ≤ r)
    (hf : Continuous f) (hp : ∀ x ∈ [[a,r]], HasDerivAt p (p' x) x)
    (hp' : IntervalIntegrable p' volume a r) (hg : IntervalIntegrable g volume a r)
    (hle : ∀ x ∈ Icc a r, |f x-p' x| ≤ g x) :
    |r99Primitive f r-p r| ≤ |r99Primitive f a-p a|+∫ x in a..r, g x := by
  have hAdj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a r)
  have hP := intervalIntegral.integral_eq_sub_of_hasDerivAt hp hp'
  have hEq : r99Primitive f r-p r =
      (r99Primitive f a-p a)+(∫ x in a..r, f x-p' x) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable a r) hp',hP]
    unfold r99Primitive
    rw [← hAdj]
    ring
  rw [hEq]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le har
    (Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact hle x (Ioc_subset_Icc_self hx)) hg

private def r157LeadA (m : ℝ) : ℝ := -m*monopoleAffineSlope
private def r157LeadB (m : ℝ) : ℝ := m*(5/2-3*monopoleTailConstant)
private def r157LeadC (m : ℝ) : ℝ := -3*m

private def r157PhaseRow (m r : ℝ) : ℝ :=
  resonanceMinus r*r*r119PhaseSource m r

private def r157AccumModel (m r : ℝ) : ℝ :=
  (r157LeadA m/2)*r^2+(r157LeadB m-r157LeadC m)*r+r157LeadC m*r*Real.log r

private def r157AccumModelSlope (m r : ℝ) : ℝ :=
  r157LeadA m*r+r157LeadB m+r157LeadC m*Real.log r

private theorem r157_accum_model_deriv (m r : ℝ) (hr : 0 < r) :
    HasDerivAt (r157AccumModel m) (r157AccumModelSlope m r) r := by
  unfold r157AccumModel r157AccumModelSlope
  have h1 := ((hasDerivAt_id' r).pow 2).const_mul (r157LeadA m/2)
  have h2 := (hasDerivAt_id' r).const_mul (r157LeadB m-r157LeadC m)
  have h3 := ((hasDerivAt_id' r).const_mul (r157LeadC m)).mul (Real.hasDerivAt_log hr.ne')
  apply ((h1.add h2).add h3).congr_deriv
  norm_num
  field_simp [hr.ne']
  ring

private theorem r157_phase_row_continuous (m : ℝ) : Continuous (r157PhaseRow m) := by
  have hq : Continuous resonanceMinus := by
    change Continuous (id*bubble : ℝ → ℝ)
    exact continuous_id.mul bubble_contDiff_infty.continuous
  exact ((hq.mul continuous_id).mul (r119_phaseSource_continuous m))

private theorem r157_phase_row_approximation (m : ℝ) :
    ∃ C ≥ 0, ∀ r ≥ 3, |r157PhaseRow m r-r157AccumModelSlope m r| ≤ C/r := by
  obtain ⟨M,hM,hb⟩ := r119_phaseSource_bounded m
  obtain ⟨D,hD,hd⟩ := r156_actual_phase_source_tail m
  refine ⟨M+D,add_nonneg hM hD,?_⟩
  intro r hr
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let v := m*(-monopoleAffineSlope+(5/2-3*monopoleTailConstant-3*Real.log r)/r)
  have he : r157PhaseRow m r-r157AccumModelSlope m r =
      (resonanceMinus r-1)*r*r119PhaseSource m r+r*(r119PhaseSource m r-v) := by
    unfold r157PhaseRow r157AccumModelSlope r157LeadA r157LeadB r157LeadC
    dsimp [v]
    field_simp [hr0.ne']
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hr0]
  calc
    _ ≤ (1/r^2)*r*M+r*(D/r^2) := add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_right (r157_resonance_near_one r hr1) hr0.le)
        (hb r hr0.le) (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (hd r hr) hr0.le)
    _ = _ := by field_simp [hr0.ne']

theorem r157_actual_phase_accum_tail (m : ℝ) :
    ∃ D ≥ 0, ∀ r ≥ 3,
      |r107PhaseAccum (r119PhaseSource m) r-r157AccumModel m r| ≤ D*(1+Real.log r) := by
  obtain ⟨C,hC,hrow⟩ := r157_phase_row_approximation m
  let D := |r99Primitive (r157PhaseRow m) 3-r157AccumModel m 3|+C
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro r hr
  have hpos (x : ℝ) (hx : x ∈ [[(3:ℝ),r]]) : 0 < x := by
    rw [uIcc_of_le hr] at hx
    exact (by norm_num : (0:ℝ)<3).trans_le hx.1
  have hp : ContinuousOn (r157AccumModelSlope m) [[(3:ℝ),r]] := by
    unfold r157AccumModelSlope
    have hlog : ContinuousOn Real.log [[(3:ℝ),r]] :=
      Real.continuousOn_log.mono (fun x hx => (hpos x hx).ne')
    change ContinuousOn (fun x => (r157LeadA m*x+r157LeadB m)+r157LeadC m*Real.log x) _
    exact (((continuous_id.const_mul (r157LeadA m)).add_const (r157LeadB m)).continuousOn).add
      (hlog.const_mul (r157LeadC m))
  have hg : ContinuousOn (fun x : ℝ => C/x) [[(3:ℝ),r]] :=
    continuousOn_const.div continuousOn_id (fun x hx => (hpos x hx).ne')
  have hb := r157_primitive_comparison (r157PhaseRow m) (r157AccumModel m)
    (r157AccumModelSlope m) (fun x => C/x) 3 r hr (r157_phase_row_continuous m)
    (fun x hx => r157_accum_model_deriv m x (hpos x hx))
    hp.intervalIntegrable hg.intervalIntegrable (fun x hx => hrow x hx.1)
  have hlog (x : ℝ) (hx : x ∈ [[(3:ℝ),r]]) :
      HasDerivAt (fun x => C*Real.log x) (C/x) x := by
    simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log (hpos x hx).ne').const_mul C
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hg.intervalIntegrable] at hb
  change |r99Primitive (r157PhaseRow m) r-r157AccumModel m r| ≤ _
  refine hb.trans ?_
  have hr1 : 1 ≤ r := by linarith
  have hl := Real.log_nonneg hr1
  have h3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  dsimp [D]
  nlinarith only [mul_nonneg hC h3,
    mul_nonneg (abs_nonneg (r99Primitive (r157PhaseRow m) 3-r157AccumModel m 3)) hl,hC]

#print axioms r157_actual_phase_accum_tail
end HBL.V7.Item50
end


/-! The actual third phase agrees with the two leading matching terms
and the monopole moment, with a quantitative logarithmic remainder. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

private def r158PhaseModel (m r : ℝ) : ℝ :=
  -(r157LeadA m/6)*r^3-(r157LeadC m/2)*r^2*Real.log r+
    (3*r157LeadC m/4-r157LeadB m/2)*r^2

private theorem r158_model_deriv (m r : ℝ) (hr : 0 < r) :
    HasDerivAt (r158PhaseModel m) (-r157AccumModel m r) r := by
  unfold r158PhaseModel r157AccumModel
  have h1 := ((hasDerivAt_id' r).pow 3).const_mul (-(r157LeadA m/6))
  have h2 := (((hasDerivAt_id' r).pow 2).const_mul (r157LeadC m/2)).mul
    (Real.hasDerivAt_log hr.ne')
  have h3 := ((hasDerivAt_id' r).pow 2).const_mul (3*r157LeadC m/4-r157LeadB m/2)
  apply ((h1.sub h2).add h3).congr_deriv
  norm_num
  field_simp [hr.ne']
  ring

private theorem r158_phase_slope_tail (m : ℝ) :
    ∃ D ≥ 0, ∀ r ≥ 3,
      |r107PhaseSlope (r119PhaseSource m) r- -r157AccumModel m r| ≤ D*(1+Real.log r) := by
  obtain ⟨D,hD,hbd⟩ := r157_actual_phase_accum_tail m
  let H := 2*D+|r157LeadA m/2|+|r157LeadB m-r157LeadC m|+|r157LeadC m|
  refine ⟨H,by dsimp [H]; positivity,?_⟩
  intro r hr
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hl := Real.log_nonneg hr1
  have hQi : ((resonanceMinus r)^2)⁻¹ = 1+(r^2)⁻¹ := by
    rw [resonanceMinus_def,bubble,mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
    field_simp [hr0.ne']
    ring
  let E := r107PhaseAccum (r119PhaseSource m) r-r157AccumModel m r
  have he : r107PhaseSlope (r119PhaseSource m) r- -r157AccumModel m r =
      -E*(1+(r^2)⁻¹)-r157AccumModel m r*(r^2)⁻¹ := by
    rw [r107PhaseSlope,ite_eq_left hr0,div_eq_mul_inv,hQi]
    dsimp [E]
    ring
  have hr2 : 0 < r^2 := sq_pos_of_pos hr0
  have hinv : (r^2)⁻¹ ≤ 1 := (inv_le_one₀ hr2).2 (by nlinarith [sq_nonneg (r-1)])
  have hir : r⁻¹ ≤ 1 := (inv_le_one₀ hr0).2 hr1
  have hEd : |E| ≤ D*(1+Real.log r) := hbd r hr
  have hA :
      |r157AccumModel m r*(r^2)⁻¹| ≤
        (|r157LeadA m/2|+|r157LeadB m-r157LeadC m|+|r157LeadC m|)*(1+Real.log r) := by
    have hEq : r157AccumModel m r*(r^2)⁻¹ =
        r157LeadA m/2+(r157LeadB m-r157LeadC m)*r⁻¹+r157LeadC m*Real.log r*r⁻¹ := by
      unfold r157AccumModel
      field_simp [hr0.ne']
    rw [hEq]
    have h1 : |(r157LeadB m-r157LeadC m)*r⁻¹| ≤ |r157LeadB m-r157LeadC m| := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hr0)]
      exact mul_le_of_le_one_right (abs_nonneg _) hir
    have h2 : |r157LeadC m*Real.log r*r⁻¹| ≤ |r157LeadC m| * Real.log r := by
      rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_pos (inv_pos.mpr hr0)]
      exact mul_le_of_le_one_right (by positivity) hir
    apply (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl h1)) h2).trans ?_)
    nlinarith only [mul_nonneg (abs_nonneg (r157LeadA m/2)) hl,
      mul_nonneg (abs_nonneg (r157LeadB m-r157LeadC m)) hl,abs_nonneg (r157LeadC m)]
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1+(r^2)⁻¹)]
  calc
    _ ≤ D*(1+Real.log r)*2+
        (|r157LeadA m/2|+|r157LeadB m-r157LeadC m|+|r157LeadC m|)*(1+Real.log r) :=
      add_le_add (mul_le_mul hEd (by linarith) (by positivity) (by positivity)) hA
    _ = _ := by dsimp [H]; ring

private theorem r158_actual_phase_primitive_tail (m : ℝ) :
    ∃ D ≥ 0, ∀ r ≥ 3,
      |r99Primitive (r107PhaseSlope (r119PhaseSource m)) r-r158PhaseModel m r| ≤
        D*r*(1+Real.log r) := by
  let f := r107PhaseSlope (r119PhaseSource m)
  obtain ⟨D,hD,hrow⟩ := r158_phase_slope_tail m
  obtain ⟨M,hM,hf⟩ := r119_phaseSource_bounded m
  have hc : Continuous f :=
    r107_phaseSlope_continuous _ (r119_phaseSource_continuous m) M hM hf
  let C := |r99Primitive f 3-r158PhaseModel m 3|+D
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro r hr
  have hr1 : 1 ≤ r := by linarith
  have hl := Real.log_nonneg hr1
  have hpos (x : ℝ) (hx : x ∈ [[(3:ℝ),r]]) : 0 < x := by
    rw [uIcc_of_le hr] at hx
    exact (by norm_num : (0:ℝ)<3).trans_le hx.1
  have hp : ContinuousOn (fun x => -r157AccumModel m x) [[(3:ℝ),r]] := by
    intro x hx
    exact (r157_accum_model_deriv m x (hpos x hx)).continuousAt.neg.continuousWithinAt
  let k := D*(1+Real.log r)
  have hcomp := r157_primitive_comparison f (r158PhaseModel m) (fun x => -r157AccumModel m x)
    (fun _ => k) 3 r hr hc (fun x hx => r158_model_deriv m x (hpos x hx))
    hp.intervalIntegrable intervalIntegrable_const (fun x hx =>
      (hrow x hx.1).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.log_le_log (by linarith [hx.1] : 0 < x) hx.2)) hD))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hcomp
  refine hcomp.trans ?_
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hlead : 1 ≤ r*(1+Real.log r) :=
    one_le_mul_of_one_le_of_one_le hr1 (by linarith)
  dsimp [C]
  calc
    _ ≤ |r99Primitive f 3-r158PhaseModel m 3|+r*k := by linarith
    _ ≤ |r99Primitive f 3-r158PhaseModel m 3| * (r*(1+Real.log r))+r*k :=
      add_le_add (le_mul_of_one_le_right (abs_nonneg _) hlead) le_rfl
    _ = _ := by dsimp [k]; ring

/-- The actual third phase has the quadratic and logarithmic terms
required by the fixed-scale similarity matching. -/
theorem r158_actual_third_phase_tail (m : ℝ) :
    ∃ D ≥ 0, ∀ r ≥ 3,
      |r107PhaseCorrection (r119PhaseSource m) r/r-
        (m*monopoleAffineSlope*r^2/6+3*m*r*Real.log r/2+
          m*(3*monopoleTailConstant-7)*r/2)| ≤ D*(1+Real.log r) := by
  obtain ⟨D,hD,hbd⟩ := r158_actual_phase_primitive_tail m
  let M := |r157LeadA m/6|+|r157LeadC m/2|+
    |3*r157LeadC m/4-r157LeadB m/2|
  refine ⟨D+M,by dsimp [M]; positivity,?_⟩
  intro r hr
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hl := Real.log_nonneg hr1
  have hQ : 0 ≤ resonanceMinus r ∧ resonanceMinus r ≤ 1 := by
    rw [resonanceMinus_def]
    exact ⟨mul_nonneg hr0.le (bubble_nonneg r),radius_mul_bubble_le_one hr0.le⟩
  have hm : |r158PhaseModel m r| ≤ M*r^3*(1+Real.log r) := by
    have hsq : r^2 ≤ r^3 := by
      exact (le_mul_of_one_le_right (sq_nonneg r) hr1).trans_eq (by ring)
    let A := r157LeadA m/6
    let B := r157LeadC m/2
    let C := 3*r157LeadC m/4-r157LeadB m/2
    change |-A*r^3-B*r^2*Real.log r+C*r^2| ≤ (|A|+|B|+|C|)*r^3*(1+Real.log r)
    calc
      _ ≤ (|-A*r^3|+|B*r^2*Real.log r|)+|C*r^2| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = |A| * r^3+|B| * r^2*Real.log r+|C| * r^2 := by
        simp only [abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hr0.le 3),
          abs_of_nonneg (sq_nonneg r), abs_of_nonneg hl]
      _ ≤ _ := by
        nlinarith only [mul_nonneg (abs_nonneg A) (mul_nonneg (pow_nonneg hr0.le 3) hl),
          mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.mpr hsq) hl),
          mul_nonneg (abs_nonneg B) (pow_nonneg hr0.le 3),
          mul_nonneg (abs_nonneg C) (sub_nonneg.mpr hsq),
          mul_nonneg (abs_nonneg C) (mul_nonneg (pow_nonneg hr0.le 3) hl)]
  let E := r99Primitive (r107PhaseSlope (r119PhaseSource m)) r-r158PhaseModel m r
  have he : r107PhaseCorrection (r119PhaseSource m) r/r-
      (m*monopoleAffineSlope*r^2/6+3*m*r*Real.log r/2+m*(3*monopoleTailConstant-7)*r/2) =
      (resonanceMinus r*E+(resonanceMinus r-1)*r158PhaseModel m r)/r := by
    unfold r107PhaseCorrection
    dsimp [E]
    unfold r158PhaseModel r157LeadA r157LeadB r157LeadC
    field_simp [hr0.ne']
    ring
  rw [he,abs_div,abs_of_pos hr0]
  apply (div_le_iff₀ hr0).2
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hQ.1]
  calc
    _ ≤ 1*(D*r*(1+Real.log r))+(1/r^2)*(M*r^3*(1+Real.log r)) :=
      add_le_add (mul_le_mul hQ.2 (hbd r hr) (abs_nonneg _) zero_le_one)
        (mul_le_mul (r157_resonance_near_one r hr1) hm (abs_nonneg _) (by positivity))
    _ = _ := by field_simp [hr0.ne']

#print axioms r158_actual_third_phase_tail
end HBL.V7.Item50
end


/-! Positive-radius cancellation for the same actual second and third
profiles selected by their quantitative tails. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def r168ActualC₃ (m r : ℝ) : ℝ := r107PhaseCorrection (r119PhaseSource m) r/r

theorem r168_actual_third_phase_radial (m r : ℝ) (hr : 0 < r) :
    radialLaplacian (r168ActualC₃ m) r+3*bubble r^4*r168ActualC₃ m r+
      r119PhaseSource m r = 0 := by
  let p := r107PhaseCorrection (r119PhaseSource m)
  obtain ⟨M,hM,hs⟩ := r119_phaseSource_bounded m
  obtain ⟨_,_,h⟩ := r107_actual_phase_inverse _ (r119_phaseSource_continuous m) M hM hs
  have hD (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ p x := (h x hx).1
  have e := (h r hr).2.2
  have hV : potential r = 3*bubble r^4 := by
    unfold potential
    rw [show bubble r^4 = (bubble r^2)^2 by ring,bubble_sq,inv_pow]
    ring
  rw [hMinusApply,hV] at e
  unfold r168ActualC₃
  rw [radialLaplacian_div_radius p hD hr (h r hr).2.1]
  change deriv (deriv p) r/r+3*bubble r^4*(p r/r)+r119PhaseSource m r = 0
  field_simp [hr.ne']
  linear_combination -e

private theorem r168_actual_first_phase_radial (r : ℝ) (hr : 0 < r) :
    radialLaplacian r97B r+3*bubble r^4*r97B r+
      (2/3)*dilationGenerator bubble r = 0 := by
  let p := fun x : ℝ => x*r97B x
  let Q := resonanceMinus
  let S := r97BShape
  have hp : p = fun x => Q x*S x := by
    funext x
    change x*r97B x = Q x*S x
    by_cases hx : x = 0
    · simp [hx,Q,resonanceMinus_def]
    · change x*r97B x = resonanceMinus x*r97BShape x
      rw [r97B,Function.update_of_ne hx,resonanceMinus_def]
      ring
  have hQ (x : ℝ) : DifferentiableAt ℝ Q x :=
    differentiableAt_id.mul (bubble_differentiable x)
  have hQd : HasDerivAt (deriv Q) (deriv (deriv Q) r) r := by
    change HasDerivAt (deriv resonanceMinus) (deriv (deriv resonanceMinus) r) r
    rw [resonanceMinus_second_deriv_closed,show deriv resonanceMinus = bubbleRadialEnergyDerivative
      from funext r97_resonanceMinus_deriv]
    exact bubbleRadialEnergyDerivative_hasDerivAt_closed r
  have hD (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ p x := by
    rw [hp]
    exact ((hQ x).hasDerivAt.mul (r97_BShape_hasDerivAt x hx)).differentiableAt
  have hD₂ : DifferentiableAt ℝ (deriv p) r := by
    have hd := (hQd.mul (r97_BShape_hasDerivAt r hr)).add
      ((hQ r).hasDerivAt.mul (r97_BShapeDeriv_hasDerivAt r hr))
    apply hd.differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [hp]
    exact ((hQ x).hasDerivAt.mul (r97_BShape_hasDerivAt x hx)).deriv
  have he : r97B = fun x => p x/x := by
    funext x
    by_cases hx : x = 0
    · simp [hx,r97B]
    · dsimp [p]
      field_simp [hx]
  have h := r97_B_equation r hr
  change hMinusApply p r = _ at h
  have hV : potential r = 3*bubble r^4 := by
    unfold potential
    rw [show bubble r^4 = (bubble r^2)^2 by ring,bubble_sq,inv_pow]
    ring
  rw [hMinusApply,hV,resonancePlus_def] at h
  rw [he,radialLaplacian_div_radius p hD hr hD₂]
  change deriv (deriv p) r/r+3*bubble r^4*(p r/r)+(2/3)*dilationGenerator bubble r = 0
  have hz : deriv (deriv p) r+3*bubble r^4*p r+
      (2/3)*(r*dilationGenerator bubble r) = 0 := by
    linear_combination -h
  calc
    _ = (deriv (deriv p) r+3*bubble r^4*p r+
        (2/3)*(r*dilationGenerator bubble r))/r := by
      field_simp [hr.ne']
    _ = 0 := by rw [hz,zero_div]

theorem r168_actual_inner_phase_cancellation (m t r : ℝ) (hr : 0 < r) :
    3*t^3*(radialLaplacian r97B r+3*bubble r^4*r97B r)+
      2*t^3*dilationGenerator bubble r+
      t^5*(radialLaplacian (r168ActualC₃ m) r+3*bubble r^4*r168ActualC₃ m r)+
        t^5*r119PhaseSource m r = 0 := by
  linear_combination 3*t^3*(r168_actual_first_phase_radial r hr)+
    t^5*(r168_actual_third_phase_radial m r hr)

theorem r169_actual_second_profile_log_and_cancellation :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = 0 ∧
      (∀ r > 0, DifferentiableAt ℝ q r ∧ DifferentiableAt ℝ (deriv q) r) ∧
      (∃ K > 0, ∀ r ≥ 3, |q r/r| ≤ K*(1+Real.log r) ∧
        |deriv q r| ≤ K*(1+Real.log r)) ∧
      ∀ r > 0,
        radialLaplacian (fun y => q y/y) r + 9*bubble r^4*(q r/r) +
          r105LinearPotential (fun y => q y/y) r*bubble r^3 +
          bubble r^2*(3*r92A r + 3*r95FirstPotential r*r92A r +
            bubble r*r95QuadraticPotential r + 9*bubble r*r92A r^2) = 0 := by
  obtain ⟨q,hq,hq0,he,_,hb⟩ := r116_actual_second_profile_log
  refine ⟨q,hq,hq0,fun r hr => ⟨(he r hr).1,(he r hr).2.1⟩,hb,?_⟩
  intro r hr
  have hqeq := HBL.V7.Item19RadialReturn.radial_real_operator_conjugacy q
    (fun y hy => (he y hy).1) hr (he r hr).2.1
  rw [(he r hr).2.2,HBL.V7.Item19RadialReturn.radialRealOperator,
    radialHartreePotential_bubble_four hr] at hqeq
  rw [r105_linear_potential]
  have hR : r95SecondProfileSource r/r =
      bubble r^2*(3*r92A r + 3*r95FirstPotential r*r92A r +
        bubble r*r95QuadraticPotential r + 9*bubble r*r92A r^2) := by
    unfold r95SecondProfileSource
    field_simp [hr.ne']
  rw [hR] at hqeq
  linear_combination -hqeq

#print axioms r168_actual_inner_phase_cancellation
#print axioms r169_actual_second_profile_log_and_cancellation
end HBL.V7.Item50
end

noncomputable section
open MeasureTheory Filter
open scoped BoundedContinuousFunction
namespace HBL.V7.Item50

set_option maxHeartbeats 1700000 in
private theorem r131_potential_of_density (g : H2) (l : R77FrequencyL1)
    (hl : (l : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous g)
    (x : Item14.X) :
    r77PhysicalContinuous
      (r84ConvolutionCLM r86NearKernel g + r84ConvolutionCLM l r86SmoothKernel) x =
        HBL.RegularRadiation.potential (r77PhysicalContinuous g) x := by
  let ρ := r77PhysicalContinuous g
  let K₁ : Item14.X → ℂ := fun y => Complex.ofReal (r78IntegrableKernel y)
  let K₂ : Item14.X → ℂ := fun y => Complex.ofReal (r78SmoothKernel y)
  have hnear : (∫ y : Item14.X, r86NearKernel y * ρ (x-y)) = ∫ y, K₁ (x-y) * ρ y := by
    calc
      _ = ∫ y, K₁ y * ρ (x-y) := by
        apply integral_congr_ae
        filter_upwards [r86_nearKernel_ae] with y hy
        rw [hy]
      _ = _ := by
        have h := integral_sub_left_eq_self (fun y => K₁ y * ρ (x-y))
          (volume : Measure Item14.X) x
        simpa only [sub_sub_cancel] using h.symm
  have hfar : (∫ y : Item14.X, l y * r77PhysicalContinuous r86SmoothKernel (x-y)) =
      ∫ y, K₂ (x-y) * ρ y := by
    apply integral_congr_ae
    filter_upwards [hl] with y hy
    rw [hy,r86_smoothKernel_realizes,mul_comm]
  have hn : Integrable (fun y => K₁ (x-y) * ρ y) := by
    let hsub := (volume : Measure Item14.X).measurePreserving_sub_left x
    have hi := hsub.integrable_comp_of_integrable (r86_row_integrable r86NearKernel ρ x)
    refine hi.congr ?_
    filter_upwards [hsub.quasiMeasurePreserving.ae_eq_comp r86_nearKernel_ae] with y hy
    change r86NearKernel (x-y) = K₁ (x-y) at hy
    change r86NearKernel (x-y) * ρ (x-(x-y)) = _
    rw [sub_sub_cancel,hy]
  have hf : Integrable (fun y => K₂ (x-y) * ρ y) := by
    refine (r86_row_integrable l (r77PhysicalContinuous r86SmoothKernel) x).congr ?_
    filter_upwards [hl] with y hy
    rw [hy,r86_smoothKernel_realizes,mul_comm]
  rw [map_add,BoundedContinuousFunction.add_apply,
    r84_convolution_realizes,r84_convolution_realizes,hnear,hfar,← integral_add hn hf]
  unfold HBL.RegularRadiation.potential
  apply integral_congr_ae
  filter_upwards with y
  change K₁ (x-y) * ρ y + K₂ (x-y) * ρ y = _
  rw [← add_mul]
  unfold K₁ K₂ HBL.RegularRadiation.kernel
  rw [← Complex.ofReal_add,r78_kernel_split]
  rfl

end HBL.V7.Item50
end

/-! Continuous Frechet derivative of the actual Hartree potential energy
on H². The two density components describe the same Cartesian density,
in H² and in L¹. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction
namespace HBL.V7.Item50
open HBL.Modulation.AffineTail (hartreeKappa)

private abbrev R132Density := H2 × R77FrequencyL1

private def r132ProductL1 : H2 →L[ℝ] H2 →L[ℝ] R77FrequencyL1 :=
  (r86L1Product.bilinearComp r86PhysicalL2CLM r86PhysicalL2CLM).bilinearRestrictScalars ℝ

private theorem r132_product_density_ae (u v : H2) :
    (r132ProductL1 u v : Item14.X → ℂ) =ᵐ[volume]
      r77PhysicalContinuous (r86Product u v) := by
  let U := r86PhysicalL2CLM u
  let V := r86PhysicalL2CLM v
  have hU : (U : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous u := by
    simpa only [U,r86_physicalL2CLM_eq] using (r77_physicalContinuous_ae u).symm
  have hV : (V : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous v := by
    simpa only [V,r86_physicalL2CLM_eq] using (r77_physicalContinuous_ae v).symm
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) U V,hU,hV] with x h hu hv
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 1 U V) x = _
  rw [h]
  change U x*V x = _
  rw [hu,hv,r86_product_realizes]

private def r132SquareDeriv (u : H2) : H2 →L[ℝ] H2 :=
  r86Product.precompR H2 u r85ConjugateCLM +
    r86Product.precompL H2 (ContinuousLinearMap.id ℝ H2) (r85ConjugateCLM u)

private theorem r132_square_deriv (u : H2) :
    HasFDerivAt r86Square (r132SquareDeriv u) u :=
  r86Product.hasFDerivAt_of_bilinear (hasFDerivAt_id u) r85ConjugateCLM.hasFDerivAt

private def r132Density (u : H2) : R132Density := (r86Density u,r86DensityL1 u)

private def r132DensityDeriv (u : H2) : H2 →L[ℝ] R132Density :=
  (r86Product.precompR H2 (r86Square u) (r132SquareDeriv u) +
    r86Product.precompL H2 (r132SquareDeriv u) (r86Square u)).prod
  (r132ProductL1.precompR H2 (r86Square u) (r132SquareDeriv u) +
    r132ProductL1.precompL H2 (r132SquareDeriv u) (r86Square u))

private theorem r132_density_deriv (u : H2) :
    HasFDerivAt r132Density (r132DensityDeriv u) u :=
  (r86Product.hasFDerivAt_of_bilinear (r132_square_deriv u) (r132_square_deriv u)).prodMk
    (r132ProductL1.hasFDerivAt_of_bilinear (r132_square_deriv u) (r132_square_deriv u))

set_option maxHeartbeats 1700000 in
private theorem r132_deriv_density_ae (u h : H2) :
    ((r132DensityDeriv u h).2 : Item14.X → ℂ) =ᵐ[volume]
      r77PhysicalContinuous (r132DensityDeriv u h).1 := by
  let a := r86Square u
  let b := r132SquareDeriv u h
  change (r132ProductL1 a b+r132ProductL1 b a : R77FrequencyL1) =ᵐ[volume]
    r77PhysicalContinuous (r86Product a b+r86Product b a)
  filter_upwards [r132_product_density_ae a b,r132_product_density_ae b a,
    Lp.coeFn_add (r132ProductL1 a b) (r132ProductL1 b a)] with y h₁ h₂ h₃
  rw [h₃,Pi.add_apply,map_add,BoundedContinuousFunction.add_apply,h₁,h₂]

set_option maxHeartbeats 1700000 in
private def r132Potential : R132Density →L[ℝ] H2 :=
  ((r84ConvolutionCLM r86NearKernel).restrictScalars ℝ).comp
    (ContinuousLinearMap.fst ℝ H2 R77FrequencyL1) +
  (((ContinuousLinearMap.apply ℂ H2 r86SmoothKernel).comp r84ConvolutionCLM).restrictScalars ℝ).comp
    (ContinuousLinearMap.snd ℝ H2 R77FrequencyL1)

private theorem r132_potential_realizes (d : R132Density)
    (hd : (d.2 : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous d.1) (x : Item14.X) :
    r77PhysicalContinuous (r132Potential d) x =
      HBL.RegularRadiation.potential (r77PhysicalContinuous d.1) x :=
  r131_potential_of_density d.1 d.2 hd x

private def r132IntegralReal : R77FrequencyL1 →L[ℝ] ℝ :=
  Complex.reCLM.comp MeasureTheory.L1.integralCLM

private def r132Interaction : R132Density →L[ℝ] R132Density →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ R132Density R77FrequencyL1 ℝ r132IntegralReal).comp
    (r132ProductL1.bilinearComp (ContinuousLinearMap.fst ℝ H2 R77FrequencyL1) r132Potential)

private theorem r132_interaction_realizes (d e : R132Density)
    (he : (e.2 : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous e.1) :
    r132Interaction d e =
      (∫ x : Item14.X, r77PhysicalContinuous d.1 x *
        HBL.RegularRadiation.potential (r77PhysicalContinuous e.1) x).re := by
  have h := r132_product_density_ae d.1 (r132Potential e)
  change (MeasureTheory.L1.integralCLM (r132ProductL1 d.1 (r132Potential e))).re = _
  rw [← MeasureTheory.L1.integral_eq,MeasureTheory.L1.integral_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx,r86_product_realizes,r132_potential_realizes e he x]

private theorem r132_interaction_symm (d e : R132Density)
    (hd : (d.2 : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous d.1)
    (he : (e.2 : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous e.1) :
    r132Interaction d e = r132Interaction e d := by
  rw [r132_interaction_realizes d e he,r132_interaction_realizes e d hd]
  congr 1
  exact r120_hartree_pair_symmetry _ _
    ((L1.integrable_coeFn d.2).congr hd) ((L1.integrable_coeFn e.2).congr he)

def r132ActualPotentialEnergy (u : H2) : ℝ :=
  (hartreeKappa/8)*r132Interaction (r132Density u) (r132Density u)

def r132ActualPotentialEnergyDeriv (u : H2) : H2 →L[ℝ] ℝ :=
  (hartreeKappa/4) •
    r132Interaction.precompL H2 (r132DensityDeriv u) (r132Density u)

theorem r132_actual_potential_energy_deriv (u : H2) :
    HasFDerivAt r132ActualPotentialEnergy (r132ActualPotentialEnergyDeriv u) u := by
  have h := (r132Interaction.hasFDerivAt_of_bilinear
    (r132_density_deriv u) (r132_density_deriv u)).const_mul (hartreeKappa/8)
  change HasFDerivAt r132ActualPotentialEnergy _ u at h
  apply h.congr_fderiv
  ext v
  change (hartreeKappa/8) * (r132Interaction (r132Density u) (r132DensityDeriv u v) +
    r132Interaction (r132DensityDeriv u v) (r132Density u)) =
      (hartreeKappa/4)*r132Interaction (r132DensityDeriv u v) (r132Density u)
  rw [r132_interaction_symm (r132Density u) (r132DensityDeriv u v)
    (r86_densityL1_realizes u) (r132_deriv_density_ae u v)]
  ring

#print axioms r132_actual_potential_energy_deriv
end HBL.V7.Item50
end

/-! The H² Frechet derivative of the true potential energy is the
physical L² pairing with the actual Hartree nonlinearity. -/
noncomputable section
open MeasureTheory Filter
open scoped BoundedContinuousFunction
namespace HBL.V7.Item50
open HBL.Modulation.AffineTail (hartreeKappa)

private theorem r133_square_deriv_realizes (u v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r132SquareDeriv u v) x =
      Complex.ofReal (2*((starRingEnd ℂ (r77PhysicalContinuous u x))*
        r77PhysicalContinuous v x).re) := by
  change r77PhysicalContinuous
    (r86Product u (r85ConjugateCLM v)+r86Product v (r85ConjugateCLM u)) x = _
  rw [map_add,BoundedContinuousFunction.add_apply,r86_product_realizes,r86_product_realizes,
    r85_conjugateCLM_realizes,r85_conjugateCLM_realizes]
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring

private theorem r133_density_deriv_realizes (u v : H2) (x : Item14.X) :
    r77PhysicalContinuous (r132DensityDeriv u v).1 x =
      Complex.ofReal (4*‖r77PhysicalContinuous u x‖^2*
        ((starRingEnd ℂ (r77PhysicalContinuous u x))*r77PhysicalContinuous v x).re) := by
  change r77PhysicalContinuous (r86Product (r86Square u) (r132SquareDeriv u v)+
    r86Product (r132SquareDeriv u v) (r86Square u)) x = _
  rw [map_add,BoundedContinuousFunction.add_apply,r86_product_realizes,r86_product_realizes,
    r86_square_realizes,r133_square_deriv_realizes]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_add]
  congr 1
  ring

private theorem r133_interaction_integrable (d e : R132Density)
    (he : (e.2 : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous e.1) :
    Integrable (fun x : Item14.X => r77PhysicalContinuous d.1 x *
      HBL.RegularRadiation.potential (r77PhysicalContinuous e.1) x) := by
  apply (L1.integrable_coeFn (r132ProductL1 d.1 (r132Potential e))).congr
  filter_upwards [r132_product_density_ae d.1 (r132Potential e)] with x hx
  rw [hx,r86_product_realizes,r132_potential_realizes e he x]

private theorem r133_potential_real (u : Item14.Field) (x : Item14.X) :
    HBL.RegularRadiation.potential (HBL.RegularRadiation.quarticDensity u) x =
      Complex.ofReal (∫ y : Item14.X, Item14.densityRow u x y) := by
  rw [HBL.RegularRadiation.potential,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with y
  simp only [HBL.RegularRadiation.quarticDensity,HBL.RegularRadiation.kernel,
    Item14.densityRow,HBL.Modulation.Monopole.physicalHartreeKernel,← Complex.ofReal_mul,norm_sub_rev]

set_option maxHeartbeats 1600000 in
theorem r133_actual_potential_energy_pairing (u v : H2) :
    r132ActualPotentialEnergyDeriv u v =
      (inner ℂ (r76PhysicalL2 (r86Hartree u)) (r76PhysicalL2 v)).re := by
  let d := r132DensityDeriv u v
  let e := r132Density u
  let a := r76PhysicalL2 (r86Hartree u)
  let b := r76PhysicalL2 v
  let f : Item14.Field := r77PhysicalContinuous u
  have he : (e.2 : Item14.X → ℂ) =ᵐ[volume] r77PhysicalContinuous e.1 :=
    r86_densityL1_realizes u
  have hi := r133_interaction_integrable d e he
  change (hartreeKappa/4)*r132Interaction d e = (inner ℂ a b).re
  rw [r132_interaction_realizes d e he,L2.inner_def]
  change (hartreeKappa/4)*Complex.reCLM (∫ x : Item14.X,
    r77PhysicalContinuous d.1 x*HBL.RegularRadiation.potential (r77PhysicalContinuous e.1) x) =
    Complex.reCLM (∫ x : Item14.X, inner ℂ (a x) (b x))
  rw [← Complex.reCLM.integral_comp_comm hi,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner a b),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [r88_physical_hartreeL2_ae u,(r77_physicalContinuous_ae v).symm] with x h₁ h₂
  change r76PhysicalL2 (r86Hartree u) x = Item14.hartree f x at h₁
  change r76PhysicalL2 v x = r77PhysicalContinuous v x at h₂
  have hρ : (r77PhysicalContinuous e.1 : Item14.X → ℂ) =
      HBL.RegularRadiation.quarticDensity f := funext (r86_density_realizes u)
  change (hartreeKappa/4)*
      (r77PhysicalContinuous (r132DensityDeriv u v).1 x*
        HBL.RegularRadiation.potential (r77PhysicalContinuous e.1) x).re =
    (inner ℂ (r76PhysicalL2 (r86Hartree u) x) (r76PhysicalL2 v x)).re
  rw [h₁,h₂,hρ,r133_potential_real,r133_density_deriv_realizes]
  unfold Item14.hartree
  dsimp [f]
  simp [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  have hreal : (((‖r77PhysicalContinuous u x‖:ℝ):ℂ)^2).im = 0 := by
    rw [← Complex.ofReal_pow,Complex.ofReal_im]
  rw [hreal]
  ring

#print axioms r133_actual_potential_energy_pairing
end HBL.V7.Item50
end

/-! The physical kinetic energy is differentiated on the H² graph.
The Laplacian may be moved to either argument in the true L² pairing. -/
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped ENNReal RealInnerProductSpace Topology
namespace HBL.V7.Item50

private theorem r134_real_pairing (u v : H2) :
    inner ℝ u v = (inner ℂ u v).re := by
  rw [L2.inner_def,L2.inner_def,← RCLike.re_eq_complex_re,← integral_re (L2.integrable_inner u v)]
  rfl

private def r134LaplacianCLM : H2 →L[ℂ] H2 :=
  (fourierInvCLM ℂ H2).comp
    ((ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure Item14.X) ∞ 2 2
      (r76_laplacianWeight_top.toLp r76LaplacianWeight))

private theorem r134_laplacianCLM_eq (v : H2) : r134LaplacianCLM v = r76LaplacianL2 v := by
  unfold r134LaplacianCLM r76LaplacianL2 r76WeightedInverse
  let b := r76_laplacianWeight_top.toLp r76LaplacianWeight
  change 𝓕⁻ ((ContinuousLinearMap.lsmul ℂ ℂ).holder 2 b v) = 𝓕⁻ (b • v : H2)
  rfl

private theorem r134_frequency_multiplier_ae {g : Item14.X → ℂ}
    (hg : MemLp g ∞ (volume : Measure Item14.X)) (v : H2) :
    ((hg.toLp g • v : H2) : Item14.X → ℂ) =ᵐ[volume] fun x => g x*v x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (hg.toLp g) v,
    hg.coeFn_toLp] with x hx hq
  change ((ContinuousLinearMap.lsmul ℂ ℂ).holder 2 (hg.toLp g) v) x = g x*v x
  rw [hx]
  change hg.toLp g x*v x = _
  rw [hq]

theorem r134_laplacian_pairing_symm (u v : H2) :
    inner ℂ (r76LaplacianL2 u) (r76PhysicalL2 v) =
      inner ℂ (r76PhysicalL2 u) (r76LaplacianL2 v) := by
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  let a := r76_laplacianWeight_top.toLp r76LaplacianWeight
  let b := r76_besselWeight_top.toLp r76BesselWeight
  change inner ℂ (F.symm (a • u : H2)) (F.symm (b • v : H2)) =
    inner ℂ (F.symm (b • u : H2)) (F.symm (a • v : H2))
  rw [F.symm.inner_map_map,F.symm.inner_map_map,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [r134_frequency_multiplier_ae r76_laplacianWeight_top u,
    r134_frequency_multiplier_ae r76_besselWeight_top v,
    r134_frequency_multiplier_ae r76_besselWeight_top u,
    r134_frequency_multiplier_ae r76_laplacianWeight_top v] with x ha hb hc hd
  change inner ℂ ((a • u : H2) x) ((b • v : H2) x) =
      inner ℂ ((b • u : H2) x) ((a • v : H2) x)
  rw [ha,hb,hc,hd]
  simp only [RCLike.inner_apply',r76LaplacianWeight,r76BesselWeight,map_mul,Complex.conj_ofReal]
  ring

def r134PhysicalKineticEnergy (u : H2) : ℝ :=
  -(1/2:ℝ)*inner ℝ (r76LaplacianL2 u) (r76PhysicalL2 u)

theorem r134_kinetic_energy_derivative (u : H2) :
    HasFDerivAt r134PhysicalKineticEnergy
      ((innerSL ℝ (-r76LaplacianL2 u)).comp (r86PhysicalL2CLM.restrictScalars ℝ)) u := by
  let A := r134LaplacianCLM.restrictScalars ℝ
  let B := r86PhysicalL2CLM.restrictScalars ℝ
  have h := (A.hasFDerivAt.inner ℝ B.hasFDerivAt (x := u)).const_mul (-(1/2:ℝ))
  have hval : (fun v => -(1/2:ℝ)*inner ℝ (A v) (B v)) = r134PhysicalKineticEnergy := by
    funext v
    change -(1/2:ℝ)*inner ℝ (r134LaplacianCLM v) (r86PhysicalL2CLM v) = _
    rw [r134_laplacianCLM_eq,r86_physicalL2CLM_eq]
    rfl
  have hEq : r134PhysicalKineticEnergy =ᶠ[𝓝 u]
      (fun v => -(1/2:ℝ)*inner ℝ (A v) (B v)) :=
    Eventually.of_forall (congrFun hval.symm)
  have h' := h.congr_of_eventuallyEq hEq
  apply h'.congr_fderiv
  ext v
  change -(1/2:ℝ)*(inner ℝ (A u) (B v)+inner ℝ (A v) (B u)) =
    inner ℝ (-r76LaplacianL2 u) (B v)
  have hs : inner ℝ (A v) (B u) = inner ℝ (A u) (B v) := by
    change inner ℝ (r134LaplacianCLM v) (r86PhysicalL2CLM u) =
      inner ℝ (r134LaplacianCLM u) (r86PhysicalL2CLM v)
    simp only [r134_laplacianCLM_eq,r86_physicalL2CLM_eq,r134_real_pairing]
    rw [r134_laplacian_pairing_symm v u]
    rw [← r134_real_pairing,← r134_real_pairing]
    exact real_inner_comm _ _
  rw [hs,inner_neg_left]
  change -(1/2:ℝ)*(inner ℝ (r134LaplacianCLM u) (B v) +
    inner ℝ (r134LaplacianCLM u) (B v)) = -inner ℝ (r76LaplacianL2 u) (B v)
  rw [r134_laplacianCLM_eq]
  ring

#print axioms r134_laplacian_pairing_symm
#print axioms r134_kinetic_energy_derivative
end HBL.V7.Item50
end

/-! Conservation of the true Cartesian Hartree energy on finite H²
orbits with only the physical L² strong time derivative. -/
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace HBL.V7.Item50

def r135ActualEnergy (u : H2) : ℝ :=
  r134PhysicalKineticEnergy u-r132ActualPotentialEnergy u

private def r135ActualEnergyGradient (u : H2) : H2 :=
  -(r76LaplacianL2 u+r76PhysicalL2 (r86Hartree u))

private theorem r135_gradient_continuous : Continuous r135ActualEnergyGradient := by
  have hm : Continuous (fun u : H2 => Complex.I • r89TimeDerivative u) := by
    change Continuous ((fun _ : H2 => Complex.I) • r89TimeDerivative)
    exact continuous_const.smul r89_timeDerivative_continuous
  apply hm.congr
  intro u
  unfold r135ActualEnergyGradient r89TimeDerivative
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

theorem r135_actual_energy_fderiv (u : H2) :
    HasFDerivAt r135ActualEnergy
      ((innerSL ℝ (r135ActualEnergyGradient u)).comp (r86PhysicalL2CLM.restrictScalars ℝ)) u := by
  let L := r86PhysicalL2CLM.restrictScalars ℝ
  have hP : HasFDerivAt r132ActualPotentialEnergy
      ((innerSL ℝ (r76PhysicalL2 (r86Hartree u))).comp L) u := by
    apply (r132_actual_potential_energy_deriv u).congr_fderiv
    ext v
    change r132ActualPotentialEnergyDeriv u v =
      inner ℝ (r76PhysicalL2 (r86Hartree u)) (r86PhysicalL2CLM v)
    rw [r134_real_pairing,r86_physicalL2CLM_eq,r133_actual_potential_energy_pairing]
  apply ((r134_kinetic_energy_derivative u).sub hP).congr_fderiv
  ext v
  rw [sub_apply]
  change inner ℝ (-r76LaplacianL2 u) (L v)-inner ℝ (r76PhysicalL2 (r86Hartree u)) (L v) =
    inner ℝ (r135ActualEnergyGradient u) (L v)
  simp only [r135ActualEnergyGradient,inner_neg_left,inner_add_left]
  ring

theorem r135_actual_energy_time_deriv (u : ℝ → H2) (t : ℝ) (hu : ContinuousAt u t)
    (h : HasDerivAt (fun s => r76PhysicalL2 (u s)) (r89TimeDerivative (u t)) t) :
    HasDerivAt (fun s => r135ActualEnergy (u s)) 0 t := by
  let L := r86PhysicalL2CLM.restrictScalars ℝ
  have hd : HasDerivAt (fun s => L (u s)) (r89TimeDerivative (u t)) t := by
    have he : (fun s => L (u s)) = fun s => r76PhysicalL2 (u s) := by
      funext s
      exact r86_physicalL2CLM_eq _
    rw [he]
    exact h
  have he := r118_energy_chain_of_physical_derivative L r135ActualEnergy r135ActualEnergyGradient
    r135_gradient_continuous r135_actual_energy_fderiv u t _ hu hd
  have h0 : inner ℝ (r135ActualEnergyGradient (u t)) (r89TimeDerivative (u t)) = 0 := by
    let w := r76LaplacianL2 (u t)+r76PhysicalL2 (r86Hartree (u t))
    have hzero : (inner ℂ w (Complex.I • w)).re = 0 := real_inner_I_smul_self ℂ w
    rw [r134_real_pairing]
    change (inner ℂ (-w) (Complex.I • w)).re = 0
    rw [inner_neg_left,Complex.neg_re,hzero,neg_zero]
  exact he.congr_deriv h0

theorem r135_local_energy_conserved (d : ℝ) (hd : 0 < d) (v : H2) (u : ℝ → H2)
    (hc : ContinuousOn u (Icc (-d) d))
    (hu : ∀ t ∈ Icc (-d) d,
      u t = r74Free t v + ∫ s in (0:ℝ)..t, r74Free (t-s) (r87HartreeRhs (u s))) :
    ∀ t ∈ Icc (-d) d, r135ActualEnergy (u t) = r135ActualEnergy v := by
  let I := Icc (-d) d
  let m : ℝ → ℝ := fun t => r135ActualEnergy (u t)
  have hEc : Continuous r135ActualEnergy :=
    continuous_iff_continuousAt.mpr fun x => (r135_actual_energy_fderiv x).continuousAt
  have hm : ContinuousOn m I := hEc.comp_continuousOn hc
  have hder (t : ℝ) (ht : t ∈ Ioo (-d) d) : HasDerivAt m 0 t :=
    r135_actual_energy_time_deriv u t (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))
      (r89_strong_of_mild d hd v u hc hu t ht)
  have hconst (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) : m a = m b := by
    have hc' : ContinuousOn m (Icc a b) := hm.mono (Icc_subset_Icc ha.1 hb.2)
    obtain ⟨c,hc'',he⟩ := exists_hasDerivAt_eq_slope m (fun _ => 0) hab hc'
      (fun t ht => hder t ⟨lt_of_le_of_lt ha.1 ht.1,lt_of_lt_of_le ht.2 hb.2⟩)
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hab.ne'))).symm
  have h0 : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr hd.le,hd.le⟩
  have hu0 : u 0 = v := by
    simpa only [r74_free_zero,intervalIntegral.integral_same,add_zero] using hu 0 h0
  intro t ht
  change m t = r135ActualEnergy v
  rw [← hu0]
  change m t = m 0
  rcases lt_trichotomy t 0 with h|rfl|h
  · exact hconst t 0 ht h0 h
  · rfl
  · exact (hconst 0 t h0 ht h).symm

#print axioms r135_actual_energy_fderiv
#print axioms r135_local_energy_conserved
end HBL.V7.Item50
end

/-! The Hessian of the actual Hartree energy is symmetric in the
physical L² pairing. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace ContDiff
namespace HBL.V7.Item50

private abbrev r165Phys := r86PhysicalL2CLM.restrictScalars ℝ

private theorem r165_square_smooth : ContDiff ℝ ∞ r86Square := by
  exact r86Product.contDiff.clm_apply (r85ConjugateCLM.contDiff)

private theorem r165_density_smooth : ContDiff ℝ ∞ r86Density :=
  (r86Product.contDiff.comp r165_square_smooth).clm_apply r165_square_smooth

private theorem r165_cube_smooth : ContDiff ℝ ∞ r86Cube :=
  (r86Product.contDiff.comp r165_square_smooth).clm_apply contDiff_id

private theorem r165_densityL1_smooth : ContDiff ℝ ∞ r86DensityL1 := by
  let L := r132ProductL1
  exact (L.contDiff.comp r165_square_smooth).clm_apply r165_square_smooth

private theorem r165_potential_smooth : ContDiff ℝ ∞ r86Potential := by
  let A := (r84ConvolutionCLM r86NearKernel).restrictScalars ℝ
  let B := ((ContinuousLinearMap.apply ℂ H2 r86SmoothKernel).comp r84ConvolutionCLM).restrictScalars ℝ
  exact (A.contDiff.comp r165_density_smooth).add (B.contDiff.comp r165_densityL1_smooth)

theorem r165_hartree_smooth : ContDiff ℝ ∞ r86Hartree :=
  ((r86Product.contDiff.comp r165_potential_smooth).clm_apply r165_cube_smooth).const_smul _

theorem r165_actual_gradient_smooth : ContDiff ℝ ∞ r135ActualEnergyGradient := by
  let A := r134LaplacianCLM.restrictScalars ℝ
  have he : r135ActualEnergyGradient =
      fun u => -(A u+r165Phys (r86Hartree u)) := by
    funext u
    unfold r135ActualEnergyGradient
    change -(r76LaplacianL2 u+r76PhysicalL2 (r86Hartree u)) =
      -(r134LaplacianCLM u+r86PhysicalL2CLM (r86Hartree u))
    rw [r134_laplacianCLM_eq,r86_physicalL2CLM_eq]
  rw [he]
  exact (A.contDiff.add (r165Phys.contDiff.comp r165_hartree_smooth)).neg

private def r165Pullback : H2 →L[ℝ] H2 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ H2 H2 ℝ).flip r165Phys).comp (innerSL ℝ)

private theorem r165_energy_fderiv_eq :
    fderiv ℝ r135ActualEnergy = r165Pullback ∘ r135ActualEnergyGradient := by
  funext u
  exact (r135_actual_energy_fderiv u).fderiv

private theorem r165_energy_smooth : ContDiff ℝ ∞ r135ActualEnergy := by
  apply contDiff_infty_iff_fderiv.2
  refine ⟨fun u => (r135_actual_energy_fderiv u).differentiableAt,?_⟩
  rw [r165_energy_fderiv_eq]
  exact r165Pullback.contDiff.comp r165_actual_gradient_smooth

/-- Symmetry of the actual (H^2)-to-physical-(L^2) Hessian, in the
physical real pairing used in the relative energy. -/
theorem r165_actual_hessian_symmetry (u v w : H2) :
    inner ℝ (fderiv ℝ r135ActualEnergyGradient u v) (r165Phys w) =
      inner ℝ (fderiv ℝ r135ActualEnergyGradient u w) (r165Phys v) := by
  have hsymm := (r165_energy_smooth.contDiffAt (x := u)).isSymmSndFDerivAt (by simp)
  have hD := (r165_actual_gradient_smooth.differentiable (by simp) u).hasFDerivAt
  have hD' := (r165Pullback.hasFDerivAt (x := r135ActualEnergyGradient u)).comp u hD
  have he : fderiv ℝ (fderiv ℝ r135ActualEnergy) u =
      r165Pullback.comp (fderiv ℝ r135ActualEnergyGradient u) := by
    rw [r165_energy_fderiv_eq]
    exact hD'.fderiv
  have h := hsymm v w
  rw [he] at h
  exact h

#print axioms r165_hartree_smooth
#print axioms r165_actual_hessian_symmetry
end HBL.V7.Item50
end

/-! Differentiate the genuine relative Hartree energy using the
physical (L^2) velocity of the exact solution. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50

def r166RelativeEnergy (u v : H2) : ℝ :=
  r135ActualEnergy u-r135ActualEnergy v-
    inner ℝ (r135ActualEnergyGradient v) (r165Phys (u-v))

theorem r166_actual_relative_energy_deriv (u v : ℝ → H2) (t : ℝ) (d : H2)
    (hu : ContinuousAt u t)
    (hdu : HasDerivAt (fun s => r76PhysicalL2 (u s)) (r89TimeDerivative (u t)) t)
    (hdv : HasDerivAt v d t) :
    let G := r135ActualEnergyGradient
    let δ := G (u t)-G (v t)
    HasDerivAt (fun s => r166RelativeEnergy (u s) (v s))
      (inner ℝ (δ-fderiv ℝ G (v t) (u t-v t)) (r165Phys d)-
        inner ℝ δ (r165Phys d+Complex.I • G (v t))) t := by
  let L := r165Phys
  let G := r135ActualEnergyGradient
  let q := u t-v t
  let δ := G (u t)-G (v t)
  let H := fderiv ℝ G (v t)
  let U := r89TimeDerivative (u t)
  let V := L d
  have hUa : HasDerivAt (fun s => L (u s)) U t := by
    have he : (fun s => L (u s)) = fun s => r76PhysicalL2 (u s) := by
      funext s
      exact r86_physicalL2CLM_eq _
    rw [he]
    exact hdu
  have hVa : HasDerivAt (fun s => L (v s)) V t :=
    L.hasFDerivAt.comp_hasDerivAt t hdv
  have hE₁ := r118_energy_chain_of_physical_derivative L r135ActualEnergy G
    r135_gradient_continuous r135_actual_energy_fderiv u t U hu hUa
  have hE₂ := r118_energy_chain_of_physical_derivative L r135ActualEnergy G
    r135_gradient_continuous r135_actual_energy_fderiv v t V hdv.continuousAt hVa
  have hG : HasDerivAt (fun s => G (v s)) (H d) t :=
    ((r165_actual_gradient_smooth.differentiable (by simp) (v t)).hasFDerivAt.comp_hasDerivAt t hdv)
  have hQ : HasDerivAt (fun s => L (u s-v s)) (U-V) t := by
    simpa only [map_sub] using hUa.fun_sub hVa
  have hB := (hE₁.fun_sub hE₂).fun_sub (hG.inner ℝ hQ)
  change HasDerivAt (fun s => r166RelativeEnergy (u s) (v s))
    (inner ℝ (δ-H q) V-inner ℝ δ (V+Complex.I • G (v t))) t
  unfold r166RelativeEnergy
  apply hB.congr_deriv
  change inner ℝ (G (u t)) U-inner ℝ (G (v t)) V-
      (inner ℝ (G (v t)) (U-V)+inner ℝ (H d) (L q)) =
    inner ℝ (δ-H q) V-inner ℝ δ (V+Complex.I • G (v t))
  have hs : inner ℝ (H d) (L q) = inner ℝ (H q) V :=
    r165_actual_hessian_symmetry (v t) d q
  have hU : U = -(Complex.I • G (u t)) := by
    unfold U G r89TimeDerivative r135ActualEnergyGradient
    rw [smul_neg,neg_neg]
  have hd : inner ℝ δ U = -inner ℝ δ (Complex.I • G (v t)) := by
    rw [hU,show G (u t) = δ+G (v t) by dsimp [δ]; abel,smul_add,inner_neg_right,inner_add_right,
      show inner ℝ δ (Complex.I • δ) = 0 by rw [r134_real_pairing]; exact real_inner_I_smul_self ℂ δ,
      zero_add]
  rw [hs,inner_sub_right,inner_sub_left,inner_add_right]
  unfold δ at hd
  rw [inner_sub_left] at hd
  linarith

#print axioms r166_actual_relative_energy_deriv
end HBL.V7.Item50
end

/-!
Li, Liu, Tang and Xu, *Dynamics of radial threshold solutions for
generalized energy-critical Hartree equation*, Forum Math. 37 (2025),
1469–1502. See Proposition 2.14, Corollary 2.17, and equations
(2.8)–(2.10) and (2.18)–(2.19) in
https://arxiv.org/pdf/2310.14646v2.

Here N = 3, λ = 2, and p = 4. The paper's Riesz normalization is
1/(2π²). Its stationary representative of width one is 6^(1/6) W,
where W is the repository's width-one bubble. The amplitude factor is
required by the stationary equation. The following Lean calculations
transfer the two Hessian entries to the repository's normalization.
-/
noncomputable section
open MeasureTheory Filter
open scoped SchwartzMap Laplacian Topology
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole

private def r182Bubble (x : Item14.X) : ℝ := bubble ‖x‖

private def r182Amplitude : ℝ := (6:ℝ) ^ (1/6:ℝ)

private def r182PublishedBubble (x : Item14.X) : ℝ :=
  r182Amplitude * r182Bubble x

private def r182Riesz (f : Item14.X → ℝ) (x : Item14.X) : ℝ :=
  ∫ y : Item14.X, physicalHartreeKernel (x-y)*f y

private def r182PublishedNormalization : ℝ := (2*Real.pi^2)⁻¹

private def r182PhaseHessian (k : ℝ) (w : Item14.X → ℝ)
    (f : 𝓢(Item14.X, ℝ)) (x : Item14.X) : ℝ :=
  -(Δ f) x-k*r182Riesz (fun y => w y^4) x*w x^2*f x

private def r182RealHessian (k : ℝ) (w : Item14.X → ℝ)
    (f : 𝓢(Item14.X, ℝ)) (x : Item14.X) : ℝ :=
  -(Δ f) x-3*k*r182Riesz (fun y => w y^4) x*w x^2*f x-
    4*k*w x^3*r182Riesz (fun y => w y^3*f y) x

def r182ActualHminus := r182PhaseHessian hartreeKappa r182Bubble

def r182ActualHplus := r182RealHessian hartreeKappa r182Bubble

private def r182Radial (f : 𝓢(Item14.X, ℝ)) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → f x = f y

private def r182SignedForm (k : ℝ) (w : Item14.X → ℝ) (ε : ℝ)
    (a b f g : 𝓢(Item14.X, ℝ)) : ℝ :=
  (1/2)*(∫ x : Item14.X,
    r182RealHessian k w a x*f x+ε*r182PhaseHessian k w b x*g x)

private def r182GradientBubble (x : Item14.X) : Item14.X :=
  (-(r182Bubble x)^3) • x

private def r182GradientScaleBubble (x : Item14.X) : Item14.X :=
  (-(5/2)*(r182Bubble x)^3+3*‖x‖^2*(r182Bubble x)^5) • x

private def r182GradientTest (h : Item14.X → Item14.X) (f : 𝓢(Item14.X, ℝ)) : ℝ :=
  ∫ x : Item14.X, fderiv ℝ (f : Item14.X → ℝ) x (h x)

private def r182GradientSquare (f : 𝓢(Item14.X, ℝ)) : ℝ :=
  ∫ x : Item14.X, ‖fderiv ℝ (f : Item14.X → ℝ) x‖^2

/-- Proposition 2.14(a,b) and Corollary 2.17, restricted to radial
Schwartz test functions in the coercivity row. The sign convention
is equation (2.8). The two gradient tests against the normalized
symmetries are divided by the nonzero constant amplitude. -/
axiom r182_li_liu_tang_xu_prop_2_14_and_cor_2_17 :
    ∃ (e : ℝ) (a b : 𝓢(Item14.X, ℝ)), 0 < e ∧
      r182Radial a ∧ r182Radial b ∧ (a,b) ≠ 0 ∧
      (∀ᵐ x : Item14.X ∂volume,
        -r182PhaseHessian r182PublishedNormalization r182PublishedBubble b x = e*a x) ∧
      (∀ᵐ x : Item14.X ∂volume,
        r182RealHessian r182PublishedNormalization r182PublishedBubble a x = e*b x) ∧
      r182SignedForm r182PublishedNormalization r182PublishedBubble (-1) a b a b ≠ 0 ∧
      (∃ c > 0, ∀ f g : 𝓢(Item14.X, ℝ), r182Radial f → r182Radial g →
        r182GradientTest r182GradientBubble g = 0 →
        r182GradientTest r182GradientScaleBubble f = 0 →
        r182SignedForm r182PublishedNormalization r182PublishedBubble 1 a b f g = 0 →
        r182SignedForm r182PublishedNormalization r182PublishedBubble (-1) a b f g = 0 →
        c*(r182GradientSquare f+r182GradientSquare g) ≤
          r182SignedForm r182PublishedNormalization r182PublishedBubble 1 f g f g)

private theorem r182_amplitude_pow : r182Amplitude^6 = 6 := by
  rw [r182Amplitude,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]
  norm_num

private theorem r182_kappa : r182PublishedNormalization*r182Amplitude^6 = hartreeKappa := by
  rw [r182_amplitude_pow]
  unfold r182PublishedNormalization hartreeKappa
  field_simp [Real.pi_ne_zero]
  norm_num

private theorem r182_riesz_mul (c : ℝ) (f : Item14.X → ℝ) (x : Item14.X) :
    r182Riesz (fun y => c*f y) x = c*r182Riesz f x := by
  unfold r182Riesz
  simp_rw [mul_left_comm _ c]
  exact integral_const_mul c _

private theorem r182_riesz_quartic (x : Item14.X) :
    r182Riesz (fun y => r182PublishedBubble y^4) x =
      r182Amplitude^4*r182Riesz (fun y => r182Bubble y^4) x := by
  simp only [r182PublishedBubble,mul_pow,r182_riesz_mul]

private theorem r182_riesz_cubic (a : Item14.X → ℝ) (x : Item14.X) :
    r182Riesz (fun y => r182PublishedBubble y^3*a y) x =
      r182Amplitude^3*r182Riesz (fun y => r182Bubble y^3*a y) x := by
  simp only [r182PublishedBubble,mul_pow,mul_assoc,r182_riesz_mul]

theorem r182_published_phase_eq_actual (f : 𝓢(Item14.X, ℝ)) (x : Item14.X) :
    r182PhaseHessian r182PublishedNormalization r182PublishedBubble f x =
      r182ActualHminus f x := by
  unfold r182ActualHminus r182PhaseHessian
  rw [r182_riesz_quartic,← r182_kappa]
  unfold r182PublishedBubble
  ring

theorem r182_published_real_eq_actual (f : 𝓢(Item14.X, ℝ)) (x : Item14.X) :
    r182RealHessian r182PublishedNormalization r182PublishedBubble f x =
      r182ActualHplus f x := by
  unfold r182ActualHplus r182RealHessian
  rw [r182_riesz_quartic,r182_riesz_cubic,← r182_kappa]
  unfold r182PublishedBubble
  ring

def r182ActualSignedForm := r182SignedForm hartreeKappa r182Bubble

private theorem r182_published_form_eq_actual (ε : ℝ) (a b f g : 𝓢(Item14.X, ℝ)) :
    r182SignedForm r182PublishedNormalization r182PublishedBubble ε a b f g =
      r182ActualSignedForm ε a b f g := by
  unfold r182SignedForm r182ActualSignedForm
  change (1/2)*(∫ x : Item14.X,
    r182RealHessian r182PublishedNormalization r182PublishedBubble a x*f x+
      ε*r182PhaseHessian r182PublishedNormalization r182PublishedBubble b x*g x) =
    (1/2)*(∫ x : Item14.X, r182ActualHplus a x*f x+ε*r182ActualHminus b x*g x)
  simp_rw [r182_published_real_eq_actual,r182_published_phase_eq_actual]

/-- Coercivity and the nonzero symplectic pairing refer to the same
eigenmode of the actual Hartree Hessian. -/
theorem r182_actual_radial_spectral_data :
    ∃ (e : ℝ) (a b : 𝓢(Item14.X, ℝ)), 0 < e ∧
      r182Radial a ∧ r182Radial b ∧ (a,b) ≠ 0 ∧
      (∀ᵐ x : Item14.X ∂volume, -r182ActualHminus b x = e*a x) ∧
      (∀ᵐ x : Item14.X ∂volume, r182ActualHplus a x = e*b x) ∧
      (∫ x : Item14.X, a x*b x) ≠ 0 ∧
      (∃ c > 0, ∀ f g : 𝓢(Item14.X, ℝ), r182Radial f → r182Radial g →
        r182GradientTest r182GradientBubble g = 0 →
        r182GradientTest r182GradientScaleBubble f = 0 →
        r182ActualSignedForm 1 a b f g = 0 →
        r182ActualSignedForm (-1) a b f g = 0 →
        c*(r182GradientSquare f+r182GradientSquare g) ≤ r182ActualSignedForm 1 f g f g) := by
  obtain ⟨e,a,b,he,ha,hb,hn,h₁,h₂,hcross,hpos⟩ :=
    r182_li_liu_tang_xu_prop_2_14_and_cor_2_17
  simp_rw [r182_published_phase_eq_actual] at h₁
  simp_rw [r182_published_real_eq_actual] at h₂
  simp_rw [r182_published_form_eq_actual] at hcross hpos
  refine ⟨e,a,b,he,ha,hb,hn,h₁,h₂,?_,hpos⟩
  have hcross_eq : r182ActualSignedForm (-1) a b a b = e*(∫ x : Item14.X, a x*b x) := by
    unfold r182ActualSignedForm r182SignedForm
    change (1/2)*(∫ x : Item14.X,
      r182ActualHplus a x*a x+(-1)*r182ActualHminus b x*b x) = _
    have hint : (∫ x : Item14.X, r182ActualHplus a x*a x+(-1)*r182ActualHminus b x*b x) =
        ∫ x : Item14.X, (2*e)*(a x*b x) := by
      apply integral_congr_ae
      filter_upwards [h₁,h₂] with x hx hy
      have hn' : r182ActualHminus b x = -(e*a x) := by linarith
      rw [hy,hn']
      ring
    rw [hint,integral_const_mul]
    ring
  intro h
  apply hcross
  rw [hcross_eq,h,mul_zero]

/-- The same real pair provides both signs for the physical Hessian,
whose potential contains the actual inverse-square convolution. -/
theorem r182_actual_radial_hyperbolic_pair :
    ∃ (e : ℝ) (a b : 𝓢(Item14.X, ℝ)), 0 < e ∧
      r182Radial a ∧ r182Radial b ∧ (a,b) ≠ 0 ∧
      (∀ᵐ x : Item14.X ∂volume, -r182ActualHminus b x = e*a x) ∧
      (∀ᵐ x : Item14.X ∂volume, r182ActualHplus a x = e*b x) ∧
      (∀ᵐ x : Item14.X ∂volume, r182ActualHminus b x = -e*a x) ∧
      (∀ᵐ x : Item14.X ∂volume, r182ActualHplus a x = (-e)*(-b x)) := by
  obtain ⟨e,a,b,he,ha,hb,hn,h₁,h₂,_,_⟩ := r182_actual_radial_spectral_data
  refine ⟨e,a,b,he,ha,hb,hn,h₁,h₂,?_,?_⟩
  · filter_upwards [h₁] with x hx
    linarith
  · simpa only [neg_mul_neg] using h₂

#print axioms r182_published_phase_eq_actual
#print axioms r182_published_real_eq_actual
#print axioms r182_actual_radial_spectral_data
#print axioms r182_actual_radial_hyperbolic_pair
end HBL.V7.Item50
end

/-! The physical representatives of Schwartz functions in the Bessel
coordinates of the exact Hartree flow. -/
noncomputable section
open MeasureTheory Filter TemperedDistribution
open scoped ENNReal SchwartzMap Laplacian
namespace HBL.V7.Item50

private theorem r183_L2_distribution_injective :
    Function.Injective
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure Item14.X) 2) := by
  exact LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (p := 2) (μ := (volume : Measure Item14.X)))

theorem r183_schwartz_actual_coordinate (f : 𝓢(Item14.X, ℂ)) :
    ∃ v : H2,
      (∀ x, r77PhysicalContinuous v x = f x) ∧
      r76LaplacianL2 v = (Δ f).toLp 2 (volume : Measure Item14.X) := by
  obtain ⟨v,hv⟩ := r74_physical_zero_surjective (f : 𝓢'(Item14.X, ℂ)) f.memSobolev
  have h₀ := r76_physicalL2_toDistr 0 v
  rw [r74_free_zero,hv] at h₀
  have hPhys : r76PhysicalL2 v = f.toLp 2 (volume : Measure Item14.X) := by
    apply r183_L2_distribution_injective
    change (r76PhysicalL2 v : 𝓢'(Item14.X, ℂ)) =
      ((f.toLp 2 (volume : Measure Item14.X)) : 𝓢'(Item14.X, ℂ))
    rw [Lp.toTemperedDistribution_toLp_eq]
    exact h₀
  refine ⟨v,?_,?_⟩
  · have h₁ := r77_physicalContinuous_ae v
    rw [hPhys] at h₁
    have he := Measure.eq_of_ae_eq (h₁.trans (f.coeFn_toLp 2 volume))
      (r77PhysicalContinuous v).continuous f.continuous
    exact congrFun he
  · have hΔ := r76_laplacianL2_toDistr 0 v
    rw [r74_free_zero,hv,TemperedDistribution.laplacian_toTemperedDistributionCLM_eq] at hΔ
    apply r183_L2_distribution_injective
    change (r76LaplacianL2 v : 𝓢'(Item14.X, ℂ)) =
      (((Δ f).toLp 2 (volume : Measure Item14.X)) : 𝓢'(Item14.X, ℂ))
    rw [Lp.toTemperedDistribution_toLp_eq]
    exact hΔ

private def r183Complexification (f : 𝓢(Item14.X, ℝ)) : 𝓢(Item14.X, ℂ) :=
  f.postcompCLM Complex.ofRealCLM

private theorem r183_complexification_lap (f : 𝓢(Item14.X, ℝ)) (x : Item14.X) :
    (Δ (r183Complexification f)) x = ((Δ f) x:ℂ) := by
  rw [SchwartzMap.laplacian_apply,SchwartzMap.laplacian_apply]
  change Δ (Complex.ofRealCLM ∘ (f : Item14.X → ℝ)) x =
    (Complex.ofRealCLM ∘ Δ (f : Item14.X → ℝ)) x
  have hf : ContDiff ℝ 2 (f : Item14.X → ℝ) :=
    f.smooth'.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  exact hf.contDiffAt.laplacian_CLM_comp_left

theorem r183_real_schwartz_actual_coordinate (f : 𝓢(Item14.X, ℝ)) :
    ∃ v : H2, (∀ x, r77PhysicalContinuous v x = (f x:ℂ)) ∧
      (r76LaplacianL2 v : Item14.X → ℂ) =ᵐ[volume] fun x => ((Δ f) x:ℂ) := by
  obtain ⟨v,hv,hΔ⟩ := r183_schwartz_actual_coordinate (r183Complexification f)
  refine ⟨v,hv,?_⟩
  rw [hΔ]
  filter_upwards [(Δ (r183Complexification f)).coeFn_toLp 2 volume] with x hx
  exact hx.trans (r183_complexification_lap f x)

/-- The published radial eigenmode can be used as true H² terminal data.
Both its physical values and its distributional Laplacians agree with
the same Schwartz representatives supplied by the spectral theorem. -/
theorem r183_actual_hyperbolic_mode_in_H2 :
    ∃ (e : ℝ) (a b : 𝓢(Item14.X, ℝ)) (u v : H2), 0 < e ∧
      r182Radial a ∧ r182Radial b ∧ (u,v) ≠ 0 ∧
      (∀ x, r77PhysicalContinuous u x = (a x:ℂ) ∧ r77PhysicalContinuous v x = (b x:ℂ)) ∧
      ((r76LaplacianL2 u : Item14.X → ℂ) =ᵐ[volume] fun x => ((Δ a) x:ℂ)) ∧
      ((r76LaplacianL2 v : Item14.X → ℂ) =ᵐ[volume] fun x => ((Δ b) x:ℂ)) ∧
      (∀ᵐ x : Item14.X ∂volume, -r182ActualHminus b x = e*a x) ∧
      (∀ᵐ x : Item14.X ∂volume, r182ActualHplus a x = e*b x) := by
  obtain ⟨e,a,b,he,ha,hb,hn,h₁,h₂,_,_⟩ := r182_actual_radial_hyperbolic_pair
  obtain ⟨u,hu,huΔ⟩ := r183_real_schwartz_actual_coordinate a
  obtain ⟨v,hv,hvΔ⟩ := r183_real_schwartz_actual_coordinate b
  refine ⟨e,a,b,u,v,he,ha,hb,?_,fun x => ⟨hu x,hv x⟩,huΔ,hvΔ,h₁,h₂⟩
  intro h
  have hu₀ := congrArg Prod.fst h
  have hv₀ := congrArg Prod.snd h
  have ha₀ : a = 0 := by
    ext x
    have hx := hu x
    rw [show u = 0 from hu₀,map_zero] at hx
    change (0:ℂ) = (a x:ℂ) at hx
    exact Complex.ofReal_eq_zero.mp hx.symm
  have hb₀ : b = 0 := by
    ext x
    have hx := hv x
    rw [show v = 0 from hv₀,map_zero] at hx
    change (0:ℂ) = (b x:ℂ) at hx
    exact Complex.ofReal_eq_zero.mp hx.symm
  apply hn
  rw [ha₀,hb₀]
  rfl

#print axioms r183_schwartz_actual_coordinate
#print axioms r183_real_schwartz_actual_coordinate
#print axioms r183_actual_hyperbolic_mode_in_H2
end HBL.V7.Item50
end

/-!
The classical Hardy–Littlewood–Sobolev bound for the inverse-square
kernel, in the form used by Lieb, *Sharp constants in the
Hardy–Littlewood–Sobolev and related inequalities*, Ann. Math. 118
(1983), 349–374, (1.1) and (1.2).
https://annals.math.princeton.edu/1983/119-2/p05

The imported bound is the linear L^(3/2) to L³ inequality. Hölder
on the actual quartic and cubic rows gives the critical bound for
the seventh-degree nonlinearity of the exact Hartree flow.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace HBL.V7.Item50
open HBL.Modulation.AffineTail HBL.RegularRadiation

private def r185DensityExponent : ℝ≥0∞ := 6/4
private def r185DualExponent : ℝ≥0∞ := ((3:ℝ≥0∞)⁻¹+(2:ℝ≥0∞)⁻¹)⁻¹

/-- Classical fractional integration on Cartesian ℝ³, with Riesz
order one and the repository's unnormalized kernel. -/
axiom r185_lieb_inverse_square_HLS :
    ∃ C : ℝ≥0, ∀ f : Item14.X → ℂ,
      MemLp f r185DensityExponent volume →
      MemLp (potential f) 3 volume ∧
        eLpNorm (potential f) 3 volume ≤ C*eLpNorm f r185DensityExponent volume

private def r185Cubic (f : Item14.X → ℂ) (x : Item14.X) : ℂ :=
  ((‖f x‖^2:ℝ):ℂ)*f x

private theorem r185_power_data (f : Item14.X → ℂ) (hf : MemLp f 6 volume)
    (n : ℕ) (hn : n ≠ 0) :
    MemLp (fun x => ‖f x‖^n) ((6:ℝ≥0∞)/n) volume ∧
      eLpNorm (fun x => ‖f x‖^n) ((6:ℝ≥0∞)/n) volume =
        eLpNorm f 6 volume ^ n := by
  constructor
  · simpa only [ENNReal.toReal_natCast,Real.rpow_natCast] using
      hf.norm_rpow_div (n:ℝ≥0∞)
  · have h := eLpNorm_norm_rpow (p := (6:ℝ≥0∞)/n) f hf.aestronglyMeasurable
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : (0:ℝ)<n)
    simpa only [Real.rpow_natCast,ENNReal.ofReal_natCast,ENNReal.rpow_natCast,
      ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)] using h

private theorem r185_quartic_data (f : Item14.X → ℂ) (hf : MemLp f 6 volume) :
    MemLp (quarticDensity f) r185DensityExponent volume ∧
      eLpNorm (quarticDensity f) r185DensityExponent volume = eLpNorm f 6 volume ^ 4 := by
  have ⟨hm,hq⟩ := r185_power_data f hf 4 (by decide)
  have ha : AEStronglyMeasurable (quarticDensity f) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hm.aestronglyMeasurable
  have he (x : Item14.X) : ‖quarticDensity f x‖ = ‖f x‖^4 := by
    simp [quarticDensity,Complex.norm_real]
  refine ⟨(memLp_norm_iff ha).mp ?_,?_⟩
  · simpa only [he,r185DensityExponent,Nat.cast_ofNat] using hm
  · rw [← eLpNorm_norm _ ha]
    simpa only [he,r185DensityExponent,Nat.cast_ofNat] using hq

private theorem r185_cubic_data (f : Item14.X → ℂ) (hf : MemLp f 6 volume) :
    MemLp (r185Cubic f) 2 volume ∧
      eLpNorm (r185Cubic f) 2 volume = eLpNorm f 6 volume ^ 3 := by
  have ⟨hm,hq⟩ := r185_power_data f hf 3 (by decide)
  have hp : ((6:ℝ≥0∞)/(3:ℕ)) = 2 := by
    rw [show (6:ℝ≥0∞) = 2*3 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by simp)
  rw [hp] at hm hq
  have ha : AEStronglyMeasurable (r185Cubic f) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.norm.pow 2)).mul hf.aestronglyMeasurable
  have he (x : Item14.X) : ‖r185Cubic f x‖ = ‖f x‖^3 := by
    rw [r185Cubic,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    ring
  refine ⟨(memLp_norm_iff ha).mp ?_,?_⟩
  · simpa only [he] using hm
  · rw [← eLpNorm_norm _ ha]
    simpa only [he] using hq

theorem r185_actual_Hartree_critical_dual_bound :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : Item14.X → ℂ, MemLp f 6 volume →
      MemLp (hartreeNonlinearity hartreeKappa f) r185DualExponent volume ∧
      eLpNorm (hartreeNonlinearity hartreeKappa f) r185DualExponent volume ≤
        C*(eLpNorm f 6 volume)^7 := by
  obtain ⟨C,hC⟩ := r185_lieb_inverse_square_HLS
  let k : ℂ := hartreeKappa
  refine ⟨‖k‖ₑ*C,ENNReal.mul_lt_top enorm_lt_top ENNReal.coe_lt_top,?_⟩
  intro f hf
  obtain ⟨hd,hdn⟩ := r185_quartic_data f hf
  obtain ⟨hc,hcn⟩ := r185_cubic_data f hf
  obtain ⟨hp,hpn⟩ := hC _ hd
  let : ENNReal.HolderTriple 3 2 r185DualExponent := ENNReal.HolderTriple.of 3 2
  let P : Item14.X → ℂ := potential (quarticDensity f)
  let Q := r185Cubic f
  have hL : hartreeNonlinearity hartreeKappa f = k • (P • Q) := by
    funext x
    change k*P x*Q x = k*(P x*Q x)
    exact mul_assoc _ _ _
  rw [hL]
  refine ⟨(hp.smul hc).const_smul k,?_⟩
  rw [eLpNorm_const_smul]
  calc
    _ ≤ ‖k‖ₑ*(eLpNorm P 3 volume*eLpNorm Q 2 volume) := by
      gcongr
      exact eLpNorm_smul_le_mul_eLpNorm hp.aestronglyMeasurable hc.aestronglyMeasurable
    _ ≤ ‖k‖ₑ*(C*eLpNorm (quarticDensity f) r185DensityExponent volume*eLpNorm Q 2 volume) := by
      gcongr
    _ = _ := by
      rw [hdn,show eLpNorm Q 2 volume = _ from hcn,mul_assoc,← pow_add]
      ac_rfl

private theorem r185_actual_H2_in_L6 (v : H2) :
    MemLp (r77PhysicalContinuous v : Item14.X → ℂ) 6 volume := by
  let f := r77PhysicalContinuous v
  have hf₂ : MemLp (f : Item14.X → ℂ) 2 volume :=
    MemLp.ae_eq (r77_physicalContinuous_ae v).symm (Lp.memLp (r76PhysicalL2 v))
  apply (integrable_norm_rpow_iff (p := (6:ℝ≥0∞)) f.continuous.aestronglyMeasurable
    (by norm_num) (by simp)).1
  simp only [show (6:ℝ≥0∞).toReal = 6 by norm_num,Real.rpow_ofNat]
  have hi₂ := (memLp_two_iff_integrable_sq_norm hf₂.aestronglyMeasurable).1 hf₂
  apply (hi₂.const_mul (‖f‖^4)).mono'
    (f.continuous.norm.pow 6).aestronglyMeasurable
  filter_upwards with x
  change ‖‖f x‖^(6:ℕ)‖ ≤ ‖f‖^4*‖f x‖^2
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),show 6 = 4+2 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm f x) 4)
    (sq_nonneg _)

/-- The dual bound uses the same Hartree map as the exact Duhamel equation. -/
theorem r185_actual_H2_Hartree_critical_dual_bound :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ v : H2,
      MemLp (r76PhysicalL2 (r86Hartree v) : Item14.X → ℂ) r185DualExponent volume ∧
      eLpNorm (r76PhysicalL2 (r86Hartree v) : Item14.X → ℂ) r185DualExponent volume ≤
        C*(eLpNorm (r77PhysicalContinuous v : Item14.X → ℂ) 6 volume)^7 := by
  obtain ⟨C,hC,h⟩ := r185_actual_Hartree_critical_dual_bound
  refine ⟨C,hC,?_⟩
  intro v
  obtain ⟨hm,hh⟩ := h _ (r185_actual_H2_in_L6 v)
  have he := r77_physicalContinuous_ae (r86Hartree v)
  have hEq : (r76PhysicalL2 (r86Hartree v) : Item14.X → ℂ) =ᵐ[volume]
      hartreeNonlinearity hartreeKappa (r77PhysicalContinuous v) :=
    he.symm.trans (Eventually.of_forall (fun x =>
      (r86_hartree_realizes v x).trans (r78_hartree_formula _ x).symm))
  exact ⟨MemLp.ae_eq hEq.symm hm,(eLpNorm_congr_ae hEq).trans_le hh⟩

#print axioms r185_actual_Hartree_critical_dual_bound
#print axioms r185_actual_H2_Hartree_critical_dual_bound
end HBL.V7.Item50
end

/-! The singular part of the width-one Hessian pairs symmetrically against
the physical modes. The state and the test function may have only the
bounded continuous representative and L² regularity furnished by H². -/
noncomputable section
open MeasureTheory Filter
open scoped BoundedContinuousFunction
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole

private def r197Complexify (f : Item14.X →ᵇ ℝ) : Item14.X →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    (2*‖f‖) (fun x y => by
      change dist (f x : ℂ) (f y : ℂ) ≤ 2*‖f‖
      rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real]
      have h := (norm_sub_le (f x) (f y)).trans
        (add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm y))
      simpa only [two_mul] using h)

private theorem r197_complexify_apply (f : Item14.X →ᵇ ℝ) (x : Item14.X) :
    r197Complexify f x = (f x:ℂ) := rfl

private theorem r197_real_potential_complexify (f : Item14.X →ᵇ ℝ) (x : Item14.X) :
    HBL.RegularRadiation.potential (r197Complexify f) x = (r182Riesz f x : ℂ) := by
  unfold HBL.RegularRadiation.potential r182Riesz
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with y
  change (physicalHartreeKernel (x-y) : ℂ)*(f y : ℂ) =
    ((physicalHartreeKernel (x-y)*f y : ℝ) : ℂ)
  exact (Complex.ofReal_mul _ _).symm

theorem r197_actual_real_riesz_pairing (f g : Item14.X →ᵇ ℝ)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x : Item14.X, f x*r182Riesz g x) = ∫ x : Item14.X, g x*r182Riesz f x := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  have h := r120_hartree_pair_symmetry (r197Complexify f) (r197Complexify g)
    (show Integrable (r197Complexify f) from hf.ofReal)
    (show Integrable (r197Complexify g) from hg.ofReal)
  simp_rw [r197_real_potential_complexify] at h
  simpa only [Complex.ofReal_mul,r197_complexify_apply] using h

private def r197BubbleCube : Item14.X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => r182Bubble x^3, by
      change Continuous (fun x : Item14.X => ((Real.sqrt (1+‖x‖^2))⁻¹)^3)
      apply (Continuous.inv₀ (by fun_prop) (fun x => ?_)).pow
      exact (Real.sqrt_pos.2 (by positivity)).ne'⟩ 2 (fun x y => by
      change dist (r182Bubble x^3) (r182Bubble y^3) ≤ 2
      rw [dist_eq_norm]
      have h (z : Item14.X) : ‖r182Bubble z^3‖ ≤ 1 := by
        change ‖bubble ‖z‖^3‖ ≤ 1
        rw [Real.norm_of_nonneg (pow_nonneg (bubble_nonneg _) _)]
        exact pow_le_one₀ (bubble_nonneg _) (bubble_le_one _)
      exact (norm_sub_le _ _).trans (by linarith [h x,h y]))

private theorem r197_bubble_cube_memLp : MemLp r197BubbleCube 2 (volume : Measure Item14.X) := by
  apply r78_smoothKernel_memLp.mono' r197BubbleCube.continuous.aestronglyMeasurable
  filter_upwards with x
  change ‖bubble ‖x‖^3‖ ≤ r78SmoothKernel x
  rw [Real.norm_of_nonneg (pow_nonneg (bubble_nonneg _) _)]
  calc
    r182Bubble x^3 = r182Bubble x^2*r182Bubble x := by ring
    _ ≤ r182Bubble x^2*1 := mul_le_mul_of_nonneg_left (bubble_le_one _) (sq_nonneg _)
    _ = r78SmoothKernel x := by
      rw [mul_one]
      change ((Real.sqrt (1+‖x‖^2))⁻¹)^2 = (1+‖x‖^2)⁻¹
      rw [inv_pow,Real.sq_sqrt (by positivity)]

/-- Fubini for the nonlocal term of the actual real Hessian on its
physical L² domain, including the uncut width-one bubble weights. -/
theorem r197_actual_Hessian_nonlocal_pairing (f g : Item14.X →ᵇ ℝ)
    (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ x : Item14.X, f x*(r182Bubble x^3 * r182Riesz (fun y => r182Bubble y^3*g y) x)) =
      ∫ x : Item14.X, g x*(r182Bubble x^3 * r182Riesz (fun y => r182Bubble y^3*f y) x) := by
  have hfi : Integrable (r197BubbleCube*f : Item14.X →ᵇ ℝ) := r197_bubble_cube_memLp.integrable_mul hf
  have hgi : Integrable (r197BubbleCube*g : Item14.X →ᵇ ℝ) := r197_bubble_cube_memLp.integrable_mul hg
  have h := r197_actual_real_riesz_pairing (r197BubbleCube*f) (r197BubbleCube*g) hfi hgi
  change (∫ x : Item14.X, r182Bubble x^3*f x*r182Riesz (fun y => r182Bubble y^3*g y) x) =
    ∫ x : Item14.X, r182Bubble x^3*g x*r182Riesz (fun y => r182Bubble y^3*f y) x at h
  calc
    _ = ∫ x : Item14.X, r182Bubble x^3*f x*r182Riesz (fun y => r182Bubble y^3*g y) x := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = ∫ x : Item14.X, r182Bubble x^3*g x*r182Riesz (fun y => r182Bubble y^3*f y) x := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      ring

#print axioms r197_actual_real_riesz_pairing
#print axioms r197_actual_Hessian_nonlocal_pairing
end HBL.V7.Item50
end

/-! The inner Hartree profile in fixed-radius coordinates and its
exact time and dilation jets. -/
noncomputable section
open Complex
namespace HBL.V7.Item50

private def r163InnerReal (W A A₂ z : ℝ → ℝ) (t r : ℝ) : ℝ :=
  W r+t^2*z t*A r+t^4*(z t)^2*A₂ r+(Real.pi/3)*t^6*r^2

private def r163InnerImag (B C₃ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  3*t^3*B r+t^5*C₃ r

def r163Inner (W A A₂ B C₃ z : ℝ → ℝ) (t r : ℝ) : ℂ :=
  (r163InnerReal W A A₂ z t r:ℂ)+I*(r163InnerImag B C₃ t r:ℂ)

private def r163Dilation (f : ℝ → ℝ) (r : ℝ) : ℝ := f r/2+r*deriv f r

private def r163TimeReal (A A₂ z : ℝ → ℝ) (d t r : ℝ) : ℝ :=
  (2*t*z t+t^2*d)*A r+(4*t^3*(z t)^2+2*t^4*z t*d)*A₂ r+2*Real.pi*t^5*r^2

private def r163TimeImag (B C₃ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  9*t^2*B r+5*t^4*C₃ r

private theorem r163_real_time_deriv (W A A₂ z : ℝ → ℝ) (d t r : ℝ)
    (hz : HasDerivAt z d t) :
    HasDerivAt (fun s => r163InnerReal W A A₂ z s r) (r163TimeReal A A₂ z d t r) t := by
  unfold r163InnerReal r163TimeReal
  have h1 := (((hasDerivAt_id' t).pow 2).mul hz).mul_const (A r)
  have h2 := (((hasDerivAt_id' t).pow 4).mul (hz.pow 2)).mul_const (A₂ r)
  have h3 := (((hasDerivAt_id' t).pow 6).const_mul (Real.pi/3)).mul_const (r^2)
  apply ((h1.const_add (W r) |>.add h2).add h3).congr_deriv
  norm_num
  ring

private theorem r163_imag_time_deriv (B C₃ : ℝ → ℝ) (t r : ℝ) :
    HasDerivAt (fun s => r163InnerImag B C₃ s r) (r163TimeImag B C₃ t r) t := by
  unfold r163InnerImag r163TimeImag
  have h1 := (((hasDerivAt_id' t).pow 3).const_mul (3:ℝ)).mul_const (B r)
  have h2 := ((hasDerivAt_id' t).pow 5).mul_const (C₃ r)
  apply (h1.add h2).congr_deriv
  norm_num [Pi.pow_apply,id_eq]
  all_goals ring_nf
  all_goals simp

theorem r163_inner_time_deriv (W A A₂ B C₃ z : ℝ → ℝ) (d t r : ℝ)
    (hz : HasDerivAt z d t) :
    HasDerivAt (fun s => r163Inner W A A₂ B C₃ z s r)
      ((r163TimeReal A A₂ z d t r:ℂ)+I*(r163TimeImag B C₃ t r:ℂ)) t :=
  (r163_real_time_deriv W A A₂ z d t r hz).ofReal_comp.fun_add
    ((r163_imag_time_deriv B C₃ t r).ofReal_comp.const_mul I)

private def r163DilationReal (W A A₂ z : ℝ → ℝ) (t r : ℝ) : ℝ :=
  r163Dilation W r+t^2*z t*r163Dilation A r+t^4*(z t)^2*r163Dilation A₂ r+
    (5*Real.pi/6)*t^6*r^2

private def r163DilationImag (B C₃ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  3*t^3*r163Dilation B r+t^5*r163Dilation C₃ r

private theorem r163_inner_space_deriv (W A A₂ B C₃ z : ℝ → ℝ) (t r : ℝ)
    (hW : DifferentiableAt ℝ W r) (hA : DifferentiableAt ℝ A r)
    (hA₂ : DifferentiableAt ℝ A₂ r) (hB : DifferentiableAt ℝ B r)
    (hC₃ : DifferentiableAt ℝ C₃ r) :
    HasDerivAt (r163Inner W A A₂ B C₃ z t)
      ((deriv W r+t^2*z t*deriv A r+t^4*(z t)^2*deriv A₂ r+
        (2*Real.pi/3)*t^6*r : ℝ)+I*(3*t^3*deriv B r+t^5*deriv C₃ r : ℝ)) r := by
  have h1 := (hW.hasDerivAt.add (hA.hasDerivAt.const_mul (t^2*z t))).add
    (hA₂.hasDerivAt.const_mul (t^4*(z t)^2))
  have h2 := ((hasDerivAt_id' r).pow 2).const_mul ((Real.pi/3)*t^6)
  have h3 := (hB.hasDerivAt.const_mul (3*t^3)).add (hC₃.hasDerivAt.const_mul (t^5))
  have h := (h1.add h2).ofReal_comp.fun_add (h3.ofReal_comp.const_mul I)
  unfold r163Inner r163InnerReal r163InnerImag
  apply h.congr_deriv
  push_cast
  norm_num
  ring

theorem r163_inner_dilation (W A A₂ B C₃ z : ℝ → ℝ) (t r : ℝ)
    (hW : DifferentiableAt ℝ W r) (hA : DifferentiableAt ℝ A r)
    (hA₂ : DifferentiableAt ℝ A₂ r) (hB : DifferentiableAt ℝ B r)
    (hC₃ : DifferentiableAt ℝ C₃ r) :
    r163Inner W A A₂ B C₃ z t r/2+(r:ℂ)*deriv (r163Inner W A A₂ B C₃ z t) r =
      (r163DilationReal W A A₂ z t r:ℂ)+I*(r163DilationImag B C₃ t r:ℂ) := by
  rw [(r163_inner_space_deriv W A A₂ B C₃ z t r hW hA hA₂ hB hC₃).deriv]
  unfold r163Inner r163InnerReal r163InnerImag r163DilationReal r163DilationImag r163Dilation
  push_cast
  ring

/-- The exact imaginary time and scaling contribution to the
renormalized physical residual, retaining the genuine calibration
derivative and the order-six real forcing. -/
theorem r163_inner_time_scaling_residual (W A A₂ B C₃ z : ℝ → ℝ) (d t r : ℝ)
    (hz : HasDerivAt z d t) (hW : DifferentiableAt ℝ W r) (hA : DifferentiableAt ℝ A r)
    (hA₂ : DifferentiableAt ℝ A₂ r) (hB : DifferentiableAt ℝ B r)
    (hC₃ : DifferentiableAt ℝ C₃ r) :
    I*(2*(t:ℂ)^3*(r163Inner W A A₂ B C₃ z t r/2+(r:ℂ)*deriv (r163Inner W A A₂ B C₃ z t) r)-
      (t:ℂ)^4*deriv (fun s => r163Inner W A A₂ B C₃ z s r) t) =
      ((3*t^6*(3*B r-2*r163Dilation B r)+t^8*(5*C₃ r-2*r163Dilation C₃ r):ℝ):ℂ)+
      I*(2*t^3*r163Dilation W r+2*t^5*z t*(r163Dilation A r-A r)-t^6*d*A r+
        2*t^7*(z t)^2*(r163Dilation A₂ r-2*A₂ r)-2*t^8*z t*d*A₂ r-
        (Real.pi/3)*t^9*r^2 : ℝ) := by
  rw [r163_inner_dilation W A A₂ B C₃ z t r hW hA hA₂ hB hC₃,
    (r163_inner_time_deriv W A A₂ B C₃ z d t r hz).deriv]
  unfold r163DilationReal r163DilationImag r163TimeReal r163TimeImag
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

#print axioms r163_inner_time_deriv
#print axioms r163_inner_dilation
#print axioms r163_inner_time_scaling_residual
end HBL.V7.Item50
end

/-! The constructed Fresnel row, expressed in physical space and time
at the prescribed transition scale. -/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace HBL.V7.Item50

def r184PhysicalLinear (u : ℝ → ℝ → ℂ) (t r : ℝ) : ℂ :=
  -I*deriv (fun s => u s r) t+deriv (deriv (u t)) r+(2/(r:ℂ))*deriv (u t) r

private def r184Scale (f : ℝ → ℂ) (t r : ℝ) : ℂ :=
  (t:ℂ)^2*(Real.sqrt t:ℂ)*f (r/Real.sqrt t)

private theorem r184_radius_time_deriv (t r : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => r/Real.sqrt s) (-(r/Real.sqrt t)/(2*t)) t := by
  let s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs₂ : s^2 = t := Real.sq_sqrt ht.le
  apply ((hasDerivAt_const t r).div (Real.hasDerivAt_sqrt ht.ne') hs.ne').congr_deriv
  change (0*s-r*(1/(2*s)))/s^2 = -(r/s)/(2*t)
  rw [← hs₂]
  field_simp [hs.ne']; ring

private theorem r184_amplitude_time_deriv (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^2*(Real.sqrt t:ℂ))
      ((5/2)*(t:ℂ)*(Real.sqrt t:ℂ)) t := by
  let s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs₂ : (s:ℂ)^2 = (t:ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h := (r147_pow_deriv t 2).mul (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  apply h.congr_deriv
  push_cast
  norm_num
  change 2*(t:ℂ)*(s:ℂ)+(t:ℂ)^2*((s:ℂ)⁻¹*(1/2)) = (5/2)*(t:ℂ)*(s:ℂ)
  rw [← hs₂]
  field_simp [hsc]; ring

private theorem r184_time_deriv (f : ℝ → ℂ) (t r : ℝ) (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (r/Real.sqrt t)) :
    HasDerivAt (fun s => r184Scale f s r)
      ((t:ℂ)*(Real.sqrt t:ℂ)*
        ((5/2)*f (r/Real.sqrt t)-((r/Real.sqrt t:ℝ):ℂ)/2*deriv f (r/Real.sqrt t))) t := by
  let y := r/Real.sqrt t
  have h := (r184_amplitude_time_deriv t ht).mul
    (hf.hasDerivAt.scomp t (r184_radius_time_deriv t r ht))
  apply h.congr_deriv
  change (5/2)*(t:ℂ)*(Real.sqrt t:ℂ)*f y+
      (t:ℂ)^2*(Real.sqrt t:ℂ)*((-(y:ℝ)/(2*t)) • deriv f y) =
    (t:ℂ)*(Real.sqrt t:ℂ)*((5/2)*f y-(y:ℂ)/2*deriv f y)
  rw [Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']; ring

private theorem r184_space_first (f : ℝ → ℂ) (t r : ℝ) (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (r/Real.sqrt t)) :
    HasDerivAt (r184Scale f t) ((t:ℂ)^2*deriv f (r/Real.sqrt t)) r := by
  have hs : (Real.sqrt t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ht).ne'
  have hr := (hasDerivAt_id' r).div_const (Real.sqrt t)
  have h := (hf.hasDerivAt.scomp r hr).const_mul ((t:ℂ)^2*(Real.sqrt t:ℂ))
  apply h.congr_deriv
  rw [Complex.real_smul,one_div,Complex.ofReal_inv]
  field_simp [hs]

private theorem r184_space_second (f : ℝ → ℂ) (t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (hf : ∀ x > 0, DifferentiableAt ℝ f x)
    (hf₂ : DifferentiableAt ℝ (deriv f) (r/Real.sqrt t)) :
    HasDerivAt (deriv (r184Scale f t))
      ((t:ℂ)*(Real.sqrt t:ℂ)*deriv (deriv f) (r/Real.sqrt t)) r := by
  let s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs₂ : (s:ℂ)^2 = (t:ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h := (hf₂.hasDerivAt.scomp r ((hasDerivAt_id' r).div_const s)).const_mul ((t:ℂ)^2)
  have he : HasDerivAt (fun x => (t:ℂ)^2*deriv f (x/s))
      ((t:ℂ)*(s:ℂ)*deriv (deriv f) (r/s)) r := by
    apply h.congr_deriv
    rw [one_div,Complex.real_smul,Complex.ofReal_inv,← hs₂]
    field_simp [hsc]; ring
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact (r184_space_first f t x ht (hf _ (div_pos hx hs))).deriv

private theorem r184_similarity_physical (f : ℝ → ℂ) (t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (hf : ∀ x > 0, DifferentiableAt ℝ f x)
    (hf₂ : DifferentiableAt ℝ (deriv f) (r/Real.sqrt t)) :
    r184PhysicalLinear (r184Scale f) t r =
      (t:ℂ)*(Real.sqrt t:ℂ)*r147SimilarityOp f (r/Real.sqrt t) := by
  let s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs₂ : (s:ℂ)^2 = (t:ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hrc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hD := hf (r/s) (div_pos hr hs)
  unfold r184PhysicalLinear r147SimilarityOp
  rw [(r184_time_deriv f t r ht hD).deriv,(r184_space_second f t r ht hr hf hf₂).deriv,
    (r184_space_first f t r ht hD).deriv]
  change -I*((t:ℂ)*(s:ℂ)*((5/2)*f (r/s)-((r/s:ℝ):ℂ)/2*deriv f (r/s)))+
      (t:ℂ)*(s:ℂ)*deriv (deriv f) (r/s)+(2/(r:ℂ))*((t:ℂ)^2*deriv f (r/s)) =
    (t:ℂ)*(s:ℂ)*
      (deriv (deriv f) (r/s)+(2/((r/s:ℝ):ℂ)+I*((r/s:ℝ):ℂ)/2)*deriv f (r/s)-
        (5*I/2)*f (r/s))
  rw [Complex.ofReal_div,← hs₂]
  field_simp [hsc,hrc]; ring

def r184PhysicalFresnelCorrection (m : ℝ) (C : ℂ) : ℝ → ℝ → ℂ :=
  r184Scale (r148SimilarityCorrection m C)

theorem r184_physical_fresnel_forcing (m : ℝ) (C : ℂ) (t r : ℝ)
    (ht : 0 < t) (hr : 0 < r) :
    r184PhysicalLinear (r184PhysicalFresnelCorrection m C) t r =
      (t:ℂ)*(Real.sqrt t:ℂ)*(m:ℂ)*r147SimilarityG (r/Real.sqrt t) := by
  have h (x : ℝ) (hx : 0 < x) := r148_actual_similarity_equation m C x hx
  have hy := div_pos hr (Real.sqrt_pos.2 ht)
  unfold r184PhysicalFresnelCorrection
  rw [r184_similarity_physical _ t r ht hr (fun x hx => (h x hx).1) (h _ hy).2.1,
    (h _ hy).2.2]
  ring

#print axioms r184_physical_fresnel_forcing
end HBL.V7.Item50
end

/-! Phase tuning of the physical quartic center, with the actual
radial Schrödinger Laplacian. -/
noncomputable section
open Complex Set Filter
open scoped Topology ComplexConjugate
namespace HBL.V7.Item50

private def r186Phase (α : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℂ :=
  Complex.exp (I*(α:ℂ)*(g r:ℂ))

def r186TunedRadiation (w : ℝ → ℂ) (α : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℂ :=
  r186Phase α g r*w r

private theorem r186_phase_norm (α : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    ‖r186Phase α g r‖ = 1 := by
  simp [r186Phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem r186_tuned_quartic (w : ℝ → ℂ) (α : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    ‖r186TunedRadiation w α g r‖^4 = ‖w r‖^4 := by
  rw [r186TunedRadiation,norm_mul,r186_phase_norm,one_mul]

private theorem r186_phase_unit (α : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    conj (r186Phase α g r)*r186Phase α g r = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,r186_phase_norm,one_pow,Complex.ofReal_one]

private theorem r186_phase_deriv (α : ℝ) (g : ℝ → ℝ) (r : ℝ)
    (hg : DifferentiableAt ℝ g r) :
    HasDerivAt (r186Phase α g) (I*(α:ℂ)*((deriv g r:ℝ):ℂ)*r186Phase α g r) r := by
  unfold r186Phase
  have h := ((hg.hasDerivAt.ofReal_comp).const_mul (I*(α:ℂ))).cexp
  apply h.congr_deriv
  ring

private theorem r186_tuned_deriv (w : ℝ → ℂ) (α : ℝ) (g : ℝ → ℝ)
    (r : ℝ) (hw : DifferentiableAt ℝ w r) (hg : DifferentiableAt ℝ g r) :
    HasDerivAt (r186TunedRadiation w α g)
      (r186Phase α g r*(deriv w r+I*(α:ℂ)*((deriv g r:ℝ):ℂ)*w r)) r := by
  apply ((r186_phase_deriv α g r hg).mul hw.hasDerivAt).congr_deriv
  ring

private theorem r186_tuned_second (w : ℝ → ℂ) (α : ℝ) (g : ℝ → ℝ) (r : ℝ)
    (hr : 0 < r)
    (hw : ∀ s > 0, DifferentiableAt ℝ w s) (hg : ∀ s > 0, DifferentiableAt ℝ g s)
    (hw₂ : DifferentiableAt ℝ (deriv w) r) (hg₂ : DifferentiableAt ℝ (deriv g) r) :
    HasDerivAt (deriv (r186TunedRadiation w α g))
      (r186Phase α g r*(deriv (deriv w) r+
        2*I*(α:ℂ)*((deriv g r:ℝ):ℂ)*deriv w r+
        (I*(α:ℂ)*((deriv (deriv g) r:ℝ):ℂ)-(α:ℂ)^2*((deriv g r:ℝ):ℂ)^2)*w r)) r := by
  have h := (r186_phase_deriv α g r (hg r hr)).mul
    (hw₂.hasDerivAt.add (((hg₂.hasDerivAt.ofReal_comp).const_mul
      (I*(α:ℂ))).mul (hw r hr).hasDerivAt))
  have h' := h.congr_deriv (show _ = r186Phase α g r*(deriv (deriv w) r+
    2*I*(α:ℂ)*((deriv g r:ℝ):ℂ)*deriv w r+
    (I*(α:ℂ)*((deriv (deriv g) r:ℝ):ℂ)-(α:ℂ)^2*((deriv g r:ℝ):ℂ)^2)*w r) by
      simp only [Pi.add_apply,Pi.mul_apply]
      ring_nf
      rw [Complex.I_sq]
      ring)
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact (r186_tuned_deriv w α g x (hw x hx) (hg x hx)).deriv

private theorem r186_tuned_laplacian (w : ℝ → ℂ) (α : ℝ) (g : ℝ → ℝ) (r : ℝ)
    (hr : 0 < r)
    (hw : ∀ s > 0, DifferentiableAt ℝ w s) (hg : ∀ s > 0, DifferentiableAt ℝ g s)
    (hw₂ : DifferentiableAt ℝ (deriv w) r) (hg₂ : DifferentiableAt ℝ (deriv g) r) :
    r171RadialComplexLap (r186TunedRadiation w α g) r =
      r186Phase α g r*(r171RadialComplexLap w r+
        2*I*(α:ℂ)*((deriv g r:ℝ):ℂ)*deriv w r+
        (I*(α:ℂ)*((deriv (deriv g) r:ℝ)+(2/r)*deriv g r:ℝ)-
          (α:ℂ)^2*((deriv g r:ℝ):ℂ)^2)*w r) := by
  unfold r171RadialComplexLap
  rw [(r186_tuned_second w α g r hr hw hg hw₂ hg₂).deriv,
    (r186_tuned_deriv w α g r (hw r hr) (hg r hr)).deriv]
  push_cast
  ring

def r186RadialCurrent (w : ℝ → ℂ) (r : ℝ) : ℝ :=
  (conj (w r)*r171RadialComplexLap w r).im

/-- The phase variation of the current is exactly affine in the real
phase tilt. A real potential times the pointwise cubic gives zero
current, so the formula also applies to the Hartree time derivative. -/
theorem r186_actual_phase_current (w : ℝ → ℂ) (α : ℝ) (g : ℝ → ℝ) (r : ℝ)
    (hr : 0 < r)
    (hw : ∀ s > 0, DifferentiableAt ℝ w s) (hg : ∀ s > 0, DifferentiableAt ℝ g s)
    (hw₂ : DifferentiableAt ℝ (deriv w) r) (hg₂ : DifferentiableAt ℝ (deriv g) r) :
    r186RadialCurrent (r186TunedRadiation w α g) r = r186RadialCurrent w r+
      α*(2*deriv g r*(conj (w r)*deriv w r).re+
        (deriv (deriv g) r+2/r*deriv g r)*‖w r‖^2) := by
  rw [r186RadialCurrent,r186_tuned_laplacian w α g r hr hw hg hw₂ hg₂]
  unfold r186TunedRadiation
  rw [map_mul,show ∀ P A Z : ℂ, (conj P*conj A)*(P*Z) =
    (conj P*P)*(conj A*Z) by intros; ring,r186_phase_unit]
  simp [r186RadialCurrent,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_im,
    Complex.conj_re,Complex.conj_im,Complex.sq_norm]
  simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_apply]
  ring

theorem r186_real_potential_has_zero_current (w : ℂ) (P : ℝ) :
    (conj w*((P:ℂ)*(((‖w‖^2:ℝ):ℂ)*w))).im = 0 := by
  have h : conj w*((P:ℂ)*(((‖w‖^2:ℝ):ℂ)*w)) =
      (P:ℂ)*((‖w‖^2:ℝ):ℂ)*(conj w*w) := by ring
  rw [h,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_im]

#print axioms r186_tuned_quartic
#print axioms r186_actual_phase_current
#print axioms r186_real_potential_has_zero_current
end HBL.V7.Item50
end

/-! Spatial derivatives of the exact Bochner convolution used in the
exterior correction. Derivatives can be placed on a compact Schwartz
mollifier while the raw outer source remains in the genuine H² graph. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff SchwartzMap Convolution LineDeriv
namespace HBL.V7.Item50

def r187Convolved (m : 𝓢(Item14.X, ℂ)) (u : H2) : H2 :=
  r84ConvolutionCLM (m.toLp 1 (volume : Measure Item14.X)) u

def r187ConvolvedPhysical (m : 𝓢(Item14.X, ℂ)) (u : H2) : Item14.X → ℂ :=
  r77PhysicalContinuous (r187Convolved m u)

private def r187Product : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ

private theorem r187_convolution_representation (m : 𝓢(Item14.X, ℂ)) (u : H2) :
    r187ConvolvedPhysical m u =
      (r77PhysicalContinuous u : Item14.X → ℂ) ⋆[r187Product, volume] m := by
  funext x
  unfold r187ConvolvedPhysical r187Convolved
  rw [r84_convolution_realizes]
  let U : Item14.X → ℂ := r77PhysicalContinuous u
  change (∫ y : Item14.X, m.toLp 1 (volume : Measure Item14.X) y*U (x-y)) =
    ∫ y : Item14.X, U y*m (x-y)
  have he : (∫ y : Item14.X, m.toLp 1 (volume : Measure Item14.X) y*U (x-y)) =
      ∫ y : Item14.X, m y*U (x-y) := by
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp 1 volume] with y hy
    rw [hy]
  rw [he]
  have h := integral_sub_left_eq_self (fun y : Item14.X => m y*U (x-y))
    (volume : Measure Item14.X) x
  simpa only [sub_sub_cancel,mul_comm] using h.symm

theorem r187_actual_mollified_smooth (m : 𝓢(Item14.X, ℂ))
    (hm : HasCompactSupport (m : Item14.X → ℂ)) (u : H2) :
    ContDiff ℝ ∞ (r187ConvolvedPhysical m u) := by
  rw [r187_convolution_representation]
  exact hm.contDiff_convolution_right r187Product
    (r77PhysicalContinuous u).continuous.locallyIntegrable m.smooth'

theorem r187_actual_mollified_direction (m : 𝓢(Item14.X, ℂ))
    (hm : HasCompactSupport (m : Item14.X → ℂ)) (u : H2) (d : Item14.X) :
    (fun x => fderiv ℝ (r187ConvolvedPhysical m u) x d) =
      r187ConvolvedPhysical (∂_{d} m) u := by
  rw [r187_convolution_representation,r187_convolution_representation]
  funext x
  have hU := (r77PhysicalContinuous u).continuous.locallyIntegrable
    (μ := (volume : Measure Item14.X))
  have hₘ : ContDiff ℝ 1 (m : Item14.X → ℂ) :=
    m.smooth'.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
  have hD := hm.hasFDerivAt_convolution_right r187Product hU hₘ x
  rw [hD.fderiv,convolution_precompR_apply r187Product hU
    (hm.fderiv ℝ) (hₘ.continuous_fderiv one_ne_zero)]
  have hd : (fun y => fderiv ℝ (m : Item14.X → ℂ) y d) =
      ⇑((∂_{d} m) : 𝓢(Item14.X, ℂ)) :=
    funext (fun y => (SchwartzMap.lineDerivOp_apply_eq_fderiv d m y).symm)
  rw [hd]

theorem r187_actual_mollified_second_direction (m : 𝓢(Item14.X, ℂ))
    (hm : HasCompactSupport (m : Item14.X → ℂ)) (u : H2) (d e : Item14.X) :
    (fun x => fderiv ℝ (fun y => fderiv ℝ (r187ConvolvedPhysical m u) y d) x e) =
      r187ConvolvedPhysical (∂_{e} (∂_{d} m)) u := by
  have hm' : HasCompactSupport (⇑((∂_{d} m) : 𝓢(Item14.X, ℂ))) :=
    hm.of_isClosed_subset isClosed_closure (SchwartzMap.tsupport_lineDerivOp_subset d m)
  rw [r187_actual_mollified_direction m hm u d]
  exact r187_actual_mollified_direction (∂_{d} m) hm' u e

theorem r187_actual_mollified_H2_bound (m : 𝓢(Item14.X, ℂ)) (u : H2) :
    ‖r187Convolved m u‖ ≤ ‖m.toLp 1 (volume : Measure Item14.X)‖*‖u‖ :=
  r84_convolution_norm _ _

#print axioms r187_actual_mollified_smooth
#print axioms r187_actual_mollified_direction
#print axioms r187_actual_mollified_second_direction
#print axioms r187_actual_mollified_H2_bound
end HBL.V7.Item50
end

/-! One actual center moment determines both endpoint expansions and
the compact terminal radiation. The transition inserts the exact same
Fresnel correction into the two exterior and interior expansions. -/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation.Monopole HBL.Modulation.AffineTail

private def r190B₅ (m : ℝ) (L : ℂ) : ℂ := -(I/120)*(m:ℂ)*L

private def r190TerminalRow (m : ℝ) (L : ℂ) (r : ℝ) : ℂ :=
  I*((r/2-r^3/32+Real.pi*r^4/60:ℝ):ℂ)+
    I*((m*(-Real.pi/8)*r^2/6+m*(3*Real.pi/1280)*r^4:ℝ):ℂ)+
    r171OuterW5 m (r190B₅ m L) r

private theorem r190_terminal_polynomial (m : ℝ) (L : ℂ) (r : ℝ) :
    r • (r162Base r+m • r162SimilarityRadiation L r) = r190TerminalRow m L r := by
  unfold r162Base r162SimilarityRadiation r190TerminalRow r171OuterW5 r171LogRow r190B₅
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The center moment used for the inner and remote matching is the
genuine Cartesian center value of the selected terminal field. -/
theorem r190_actual_common_terminal_and_similarity :
    ∃ (m a y₀ yFar D₀ DFar : ℝ) (C L : ℂ) (w : Item14.X → ℂ),
      0 < m ∧ m < 1 ∧ 0 < a ∧ 0 < y₀ ∧ 1 ≤ yFar ∧ 0 ≤ D₀ ∧ 0 ≤ DFar ∧
      m = hartreeKappa*(∫ y : Item14.X, Item14.densityRow w 0 y) ∧
      (∀ x : Item14.X, ‖x‖ ≤ a → w x = r190TerminalRow m L ‖x‖) ∧
      (∀ x : Item14.X, 2*a ≤ ‖x‖ → w x = 0) ∧
      (∀ y : ℝ, 0 < y → y ≤ y₀ →
        ‖r148SimilarityPrimitive m C y-(m:ℂ)*(Real.log y:ℂ)-
          (m*monopoleTailConstant:ℝ)+(7*I/2)*(m:ℂ)*(y:ℂ)^2‖ ≤ D₀*y^4) ∧
      (∀ y : ℝ, yFar ≤ y →
        ‖r148SimilarityPrimitive m C y+(3*m:ℝ)*(Real.log y:ℂ)-(m:ℂ)*L‖ ≤ DFar/y^2) := by
  obtain ⟨C,L,D₀,DFar,y₀,yFar,hD₀,hDFar,hy₀,hyFar,hinner,houter⟩ :=
    r161_same_similarity_matching monopoleTailConstant
  obtain ⟨a,ha,m,hm,hcenter,hcore⟩ := r162_calibrated_similarity_radiation L
  let w := r162Radiation r162Base (r162SimilarityRadiation L) a m
  refine ⟨m,a,y₀,yFar,|m| * D₀,|m| * DFar,(m:ℂ)*C,L,w,hm.1,hm.2,ha,hy₀,hyFar,
    by positivity,by positivity,hcenter,?_,?_,hinner m,houter m⟩
  · intro x hx
    exact (hcore x hx).trans (r190_terminal_polynomial m L ‖x‖)
  · intro x hx
    simp only [w,r162Radiation,r162Shape,r162_cut_far a ‖x‖ ha hx,mul_zero,zero_smul]

private def r190MonopoleRow (m y : ℝ) : ℂ :=
  (m:ℂ)*((Real.log y:ℂ)+(monopoleTailConstant:ℂ))/(y:ℂ)

private def r190InnerSlow (m : ℝ) (L : ℂ) (y : ℝ) : ℂ :=
  r190MonopoleRow m y+r171OuterW5 m (r190B₅ m L) y+r171OuterH3 m (r190B₅ m L) y+
    I*((m*y*(3*Real.log y+3*monopoleTailConstant-7)/2:ℝ):ℂ)

private def r190OuterSlow (m : ℝ) (L : ℂ) (y : ℝ) : ℂ :=
  r190MonopoleRow m y+r171OuterW5 m (r190B₅ m L) y+r171OuterH3 m (r190B₅ m L) y+
    r171OuterQ1 m (r190B₅ m L) y

private def r190TransitionCut (y : ℝ) : ℝ :=
  1-cutoff (Real.sqrt 3*y)

def r190TransitionCorrection (m : ℝ) (C L : ℂ) (t r : ℝ) : ℂ :=
  let y := r/Real.sqrt t
  (t:ℂ)^2*(Real.sqrt t:ℂ)*
    (r148SimilarityCorrection m C y-
      ((r190TransitionCut y:ℂ)*r190InnerSlow m L y+
        ((1-r190TransitionCut y:ℝ):ℂ)*r190OuterSlow m L y))

theorem r190_actual_transition_inner (m : ℝ) (C L : ℂ) (t r : ℝ)
    (h : Real.sqrt 3*(r/Real.sqrt t) ≤ 1) :
    r190TransitionCorrection m C L t r =
      (t:ℂ)^2*(Real.sqrt t:ℂ)*
        (r148SimilarityCorrection m C (r/Real.sqrt t)-r190InnerSlow m L (r/Real.sqrt t)) := by
  have hθ : r190TransitionCut (r/Real.sqrt t) = 1 := by
    unfold r190TransitionCut
    rw [cutoff_zero_of_le_one _ h,sub_zero]
  simp [r190TransitionCorrection,hθ]

theorem r190_actual_transition_outer (m : ℝ) (C L : ℂ) (t r : ℝ)
    (h : 2 ≤ Real.sqrt 3*(r/Real.sqrt t)) :
    r190TransitionCorrection m C L t r =
      (t:ℂ)^2*(Real.sqrt t:ℂ)*
        (r148SimilarityCorrection m C (r/Real.sqrt t)-r190OuterSlow m L (r/Real.sqrt t)) := by
  have hθ : r190TransitionCut (r/Real.sqrt t) = 0 := by
    unfold r190TransitionCut
    rw [cutoff_one_of_two_le _ h,sub_self]
  simp [r190TransitionCorrection,hθ]

#print axioms r190_actual_common_terminal_and_similarity
#print axioms r190_actual_transition_inner
#print axioms r190_actual_transition_outer
end HBL.V7.Item50
end

/-! Exact physical commutator for the moving radial cutoff, and the
linear forcing of the matched leading row constructed from one center. -/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace HBL.V7.Item50

theorem r201_radial_Schrodinger_product (a u : ℝ → ℝ → ℂ) (t r : ℝ)
    (hr : 0 < r) (hat : DifferentiableAt ℝ (fun s => a s r) t)
    (hut : DifferentiableAt ℝ (fun s => u s r) t)
    (ha : ∀ x > 0, DifferentiableAt ℝ (a t) x)
    (hu : ∀ x > 0, DifferentiableAt ℝ (u t) x)
    (ha₂ : DifferentiableAt ℝ (deriv (a t)) r)
    (hu₂ : DifferentiableAt ℝ (deriv (u t)) r) :
    r184PhysicalLinear (fun s x => a s x*u s x) t r =
      a t r*r184PhysicalLinear u t r+r184PhysicalLinear a t r*u t r+
        2*deriv (a t) r*deriv (u t) r := by
  have hspace (x : ℝ) (hx : 0 < x) :
      deriv (fun y => a t y*u t y) x = deriv (a t) x*u t x+a t x*deriv (u t) x :=
    ((ha x hx).hasDerivAt.mul (hu x hx).hasDerivAt).deriv
  have hD := (ha₂.hasDerivAt.mul (hu r hr).hasDerivAt).add
    ((ha r hr).hasDerivAt.mul hu₂.hasDerivAt)
  have h₂ := hD.congr_of_eventuallyEq (show
      (deriv (fun y => a t y*u t y)) =ᶠ[𝓝 r]
        (fun x => deriv (a t) x*u t x+a t x*deriv (u t) x) by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact hspace x hx)
  have htime : deriv (fun s => a s r*u s r) t = deriv (fun s => a s r) t*u t r+
      a t r*deriv (fun s => u s r) t := (hat.hasDerivAt.fun_mul hut.hasDerivAt).deriv
  simp only [r184PhysicalLinear]
  rw [htime,h₂.deriv,hspace r hr]
  ring

private def r201MatchedLeading (m : ℝ) (C L : ℂ) (t r : ℝ) : ℂ :=
  let y := r/Real.sqrt t
  (t:ℂ)^2*(Real.sqrt t:ℂ)*
    ((r190TransitionCut y:ℂ)*r190InnerSlow m L y+
      ((1-r190TransitionCut y:ℝ):ℂ)*r190OuterSlow m L y)+
    r190TransitionCorrection m C L t r

private theorem r201_exact_same_Fresnel (m : ℝ) (C L : ℂ) :
    r201MatchedLeading m C L = r184PhysicalFresnelCorrection m C := by
  funext t r
  unfold r201MatchedLeading r190TransitionCorrection r184PhysicalFresnelCorrection r184Scale
  dsimp only
  ring

theorem r201_actual_transition_linear_forcing (m : ℝ) (C L : ℂ) (t r : ℝ)
    (ht : 0 < t) (hr : 0 < r) :
    r184PhysicalLinear (r201MatchedLeading m C L) t r =
      (t:ℂ)*(Real.sqrt t:ℂ)*(m:ℂ)*r147SimilarityG (r/Real.sqrt t) := by
  rw [r201_exact_same_Fresnel]
  exact r184_physical_fresnel_forcing m C t r ht hr

#print axioms r201_radial_Schrodinger_product
#print axioms r201_actual_transition_linear_forcing
end HBL.V7.Item50
end

/-! The remote phase tilt changes the actual radial quartic current by
an exact scalar multiple of the integrated phase weight. -/
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology Interval ComplexConjugate
namespace HBL.V7.Item50

private theorem r204_quartic_deriv (w : ℝ → ℂ) (r : ℝ) (hw : DifferentiableAt ℝ w r) :
    HasDerivAt (fun s => ‖w s‖^4) (4*‖w r‖^2*(conj (w r)*deriv w r).re) r := by
  have hRe : HasDerivAt (fun s => (w s).re) (deriv w r).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hw.hasDerivAt
  have hIm : HasDerivAt (fun s => (w s).im) (deriv w r).im r :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hw.hasDerivAt
  have hn (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have h := ((hRe.pow 2).add (hIm.pow 2)).pow 2
  convert h using 1
  · funext s
    calc
      ‖w s‖^4 = (‖w s‖^2)^2 := by rw [← pow_mul]
      _ = _ := by rw [hn,Pi.pow_apply,Pi.add_apply,Pi.pow_apply,Pi.pow_apply]
  · rw [hn,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    simp only [Pi.add_apply,Pi.pow_apply]
    ring

set_option maxHeartbeats 1800000 in
theorem r204_actual_integrated_phase_current (w : ℝ → ℂ) (g : ℝ → ℝ)
    (α a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hw : Differentiable ℝ w) (hw₁ : Continuous (deriv w))
    (hw₂ : Differentiable ℝ (deriv w)) (hg : Differentiable ℝ g)
    (hg₁ : Differentiable ℝ (deriv g)) (hg₂ : Continuous (deriv (deriv g)))
    (hboundary : deriv g b*‖w b‖^4 = deriv g a*‖w a‖^4) :
    (∫ r in a..b, 4*‖w r‖^2*(r186RadialCurrent (r186TunedRadiation w α g) r-r186RadialCurrent w r)) =
      α*(∫ r in a..b, (2*deriv (deriv g) r+8/r*deriv g r)*‖w r‖^4) := by
  let Q : ℝ → ℝ := fun r => ‖w r‖^4
  let D : ℝ → ℝ := fun r => 4*‖w r‖^2*(conj (w r)*deriv w r).re
  let G := deriv g
  let E : ℝ → ℝ := fun r => (deriv G r+2/r*G r)*Q r
  have hQ : Continuous Q := hw.continuous.norm.pow 4
  have hD : Continuous D := by
    exact ((continuous_const.mul (hw.continuous.norm.pow 2))).mul
      (Complex.continuous_re.comp ((Complex.continuous_conj.comp hw.continuous).mul hw₁))
  have hE : ContinuousOn E (Icc a b) := by
    exact (hg₂.continuousOn.add
      ((continuousOn_const.div continuous_id.continuousOn (fun x hx => (ha.trans_le hx.1).ne')).mul
        hg₁.continuous.continuousOn)).mul hQ.continuousOn
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hg₁.continuous.continuousOn hQ.continuousOn
    (fun r _ => (hg₁ r).hasDerivAt) (fun r _ => r204_quartic_deriv w r (hw r))
    (hg₂.intervalIntegrable a b) (hD.intervalIntegrable a b)
  have hIBP : (∫ r in a..b, G r*D r) = -(∫ r in a..b, deriv G r*Q r) := by
    change G b*Q b = G a*Q a at hboundary
    change (∫ r in a..b, G r*D r) = G b*Q b-G a*Q a-(∫ r in a..b, deriv G r*Q r) at hI
    simpa only [hboundary,sub_self,zero_sub] using hI
  have hEᵢ : IntervalIntegrable E volume a b := by
    rw [← uIcc_of_le hab] at hE
    exact hE.intervalIntegrable
  have hGᵢ : IntervalIntegrable (fun r => G r*D r) volume a b :=
    (hg₁.continuous.mul hD).intervalIntegrable a b
  have hBᵢ : IntervalIntegrable (fun r => deriv G r*Q r) volume a b :=
    (hg₂.mul hQ).intervalIntegrable a b
  calc
    _ = ∫ r in a..b, α*(2*(G r*D r)+4*E r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hab] at hr
      have hr' : 0 < r := ha.trans_le hr.1
      change 4*‖w r‖^2*(r186RadialCurrent (r186TunedRadiation w α g) r-r186RadialCurrent w r) =
        α*(2*(G r*D r)+4*E r)
      rw [r186_actual_phase_current w α g r hr' (fun s _ => hw s) (fun s _ => hg s) (hw₂ r) (hg₁ r)]
      dsimp only [G,D,E,Q]
      ring
    _ = α*(2*(∫ r in a..b, G r*D r)+4*(∫ r in a..b, E r)) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        (hGᵢ.const_mul 2) (hEᵢ.const_mul 4),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [hIBP]
      congr 1
      rw [show 2 * -(∫ r in a..b, deriv G r*Q r) = (-2)*(∫ r in a..b, deriv G r*Q r) by ring,
        ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hBᵢ.const_mul (-2)) (hEᵢ.const_mul 4)]
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only [G,E,Q]
      ring

#print axioms r204_actual_integrated_phase_current
end HBL.V7.Item50
end

/-! A smooth remote phase with positive quartic-current response. It
preserves the entire inner terminal profile and all quartic densities. -/
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Interval Topology ContDiff
namespace HBL.V7.Item50

private def r209PhaseSlope (a r : ℝ) : ℝ := Real.smoothTransition (r-a)

def r209RemotePhase (a r : ℝ) : ℝ := ∫ s in a..r, r209PhaseSlope a s

private theorem r209_phaseSlope_smooth (a : ℝ) : ContDiff ℝ 2 (r209PhaseSlope a) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem r209_remotePhase_deriv (a r : ℝ) :
    HasDerivAt (r209RemotePhase a) (r209PhaseSlope a r) r := by
  have hc := (r209_phaseSlope_smooth a).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a r)
    (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt

private theorem r209_remotePhase_inner (a r : ℝ) (hr : r ≤ a) : r209RemotePhase a r = 0 := by
  unfold r209RemotePhase
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_comm,uIcc_of_le hr] at hs
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs.2)

theorem r209_tune_actual_remote_quartic_current (w : ℝ → ℂ) (P a b : ℝ) (ha : 0 < a)
    (hab : a < b) (hw : Differentiable ℝ w) (hw₁ : Continuous (deriv w))
    (hw₂ : Differentiable ℝ (deriv w)) (hb : w b = 0)
    (hpos : ∃ r ∈ Ioo a b, w r ≠ 0) :
    ∃ α : ℝ, (∀ r ≤ a, r186TunedRadiation w α (r209RemotePhase a) r = w r) ∧
      (∀ r, ‖r186TunedRadiation w α (r209RemotePhase a) r‖^4 = ‖w r‖^4) ∧
      P+(∫ r in a..b, 4*‖w r‖^2*(r186RadialCurrent (r186TunedRadiation w α (r209RemotePhase a)) r-
        r186RadialCurrent w r)) = 0 := by
  let g := r209RemotePhase a
  let H := r209PhaseSlope a
  have hg : Differentiable ℝ g := fun r => (r209_remotePhase_deriv a r).differentiableAt
  have hG : deriv g = H := funext (fun r => (r209_remotePhase_deriv a r).deriv)
  have hG₁ : Differentiable ℝ (deriv g) := by
    rw [hG]
    exact (r209_phaseSlope_smooth a).differentiable (by norm_num)
  have hG₂ : Continuous (deriv (deriv g)) := by
    rw [hG]
    exact (r209_phaseSlope_smooth a).continuous_deriv (by norm_num)
  have hmono : Monotone H := fun x y hxy => Real.smoothTransition.monotone (sub_le_sub_right hxy a)
  have hbound : deriv g b*‖w b‖^4 = deriv g a*‖w a‖^4 := by
    simp [hG,H,r209PhaseSlope,hb,Real.smoothTransition.zero]
  let Z (r : ℝ) := (2*deriv (deriv g) r+8/r*deriv g r)*‖w r‖^4
  have hzc : ContinuousOn Z (Icc a b) :=
    ((continuousOn_const.mul hG₂.continuousOn).add
      ((continuousOn_const.div continuous_id.continuousOn (fun r hr => (ha.trans_le hr.1).ne')).mul
        (hG₁.continuous.continuousOn))).mul (hw.continuous.norm.pow 4).continuousOn
  have hzn (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ Z r := by
    have hr₀ : 0 < r := ha.trans_le hr.1
    have h₀ : 0 ≤ deriv (deriv g) r := by rw [hG]; exact hmono.deriv_nonneg
    have h₁ : 0 ≤ deriv g r := by rw [hG]; exact Real.smoothTransition.nonneg _
    dsimp only [Z]
    positivity
  obtain ⟨r,hr,hwr⟩ := hpos
  have hzr : 0 < Z r := by
    have hr₀ : 0 < r := ha.trans hr.1
    have h₀ : 0 ≤ deriv (deriv g) r := by rw [hG]; exact hmono.deriv_nonneg
    have h₁ : 0 < deriv g r := by
      rw [hG]
      exact Real.smoothTransition.pos_of_pos (sub_pos.mpr hr.1)
    have hwpos : 0 < ‖w r‖ := norm_pos_iff.mpr hwr
    dsimp only [Z]
    positivity
  let C := ∫ x in a..b, Z x
  have hC : 0 < C := by
    have hI := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (continuousOn_const (c := (0:ℝ))) hzc (fun x hx => hzn x (Ioc_subset_Icc_self hx))
      ⟨r,Ioo_subset_Icc_self hr,hzr⟩
    simpa only [intervalIntegral.integral_zero] using hI
  refine ⟨-P/C,?_,r186_tuned_quartic w _ g,?_⟩
  · intro r hr'
    simp [r186TunedRadiation,r186Phase,r209_remotePhase_inner a r hr']
  · rw [r204_actual_integrated_phase_current w g _ a b ha hab.le hw hw₁ hw₂ hg hG₁ hG₂ hbound]
    change P+(-P/C)*C = 0
    field_simp [hC.ne']
    ring

#print axioms r209_tune_actual_remote_quartic_current
end HBL.V7.Item50
end

/-! Small physical L² distance plus a uniform spatial modulus controls
pointwise distance, with a uniform threshold on the entire Cartesian space. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace HBL.V7.Item50

private abbrev R121Space := EuclideanSpace ℝ (Fin 3)
private abbrev R121L2 := Lp ℂ 2 (volume : Measure R121Space)

private theorem r121_l2_sq (v : R121L2) :
    ‖v‖^2 = ∫ x : R121Space, ‖v x‖^2 := by
  calc
    ‖v‖^2 = (inner ℂ v v).re := (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
    _ = (∫ x : R121Space, ((‖v x‖^2 : ℝ) : ℂ)).re := by
      rw [L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v x)).trans (Complex.ofReal_pow _ _).symm
    _ = _ := by rw [integral_complex_ofReal,Complex.ofReal_re]

theorem r121_pointwise_of_l2_modulus (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (f : R121Space → ℂ) (v : R121L2) (hfv : f =ᵐ[volume] v)
    (hmod : ∀ x y, dist x y < δ → ‖f x-f y‖ ≤ ε/2)
    (hsmall : ‖v‖^2 < (Real.pi*4/3*δ^3)*(ε/2)^2) :
    ∀ x, ‖f x‖ < ε := by
  have hf : MemLp f 2 volume := (Lp.memLp v).ae_eq hfv.symm
  have hi : Integrable (fun x : R121Space => ‖f x‖^2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hnorm : (∫ x : R121Space, ‖f x‖^2) = ‖v‖^2 := by
    rw [r121_l2_sq]
    apply integral_congr_ae
    filter_upwards [hfv] with x hx
    rw [hx]
  intro x
  by_contra! hx
  let s := ball x δ
  let μ : Measure R121Space := volume
  have hs : MeasurableSet s := measurableSet_ball
  let : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hball (y : R121Space) (hy : y ∈ s) : (ε/2)^2 ≤ ‖f y‖^2 := by
    have h := hmod y x hy
    have ht : ‖f x‖ ≤ ‖f x-f y‖+‖f y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f x-f y) (f y)
    rw [norm_sub_rev] at h
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hm : μ.real s = Real.pi*4/3*δ^3 := by
    unfold s μ
    rw [measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hδ.le,ENNReal.toReal_ofReal (by positivity)]
    ring
  have hlower : (Real.pi*4/3*δ^3)*(ε/2)^2 ≤ ∫ y in s, ‖f y‖^2 := by
    rw [← hm,← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (integrable_const _) hi.integrableOn
    filter_upwards [ae_restrict_mem hs] with y hy
    exact hball y hy
  have hupper : (∫ y in s, ‖f y‖^2) ≤ ∫ y : R121Space, ‖f y‖^2 :=
    setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
  exact (not_lt_of_ge ((hlower.trans hupper).trans_eq hnorm)) hsmall

#print axioms r121_pointwise_of_l2_modulus
end HBL.V7.Item50
end

/-! Space-time precompactness on each compact observation cylinder, from
the actual Bessel-coordinate bounds and a physical L² time estimate. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped BoundedContinuousFunction Topology
namespace HBL.V7.Item50

set_option maxHeartbeats 1500000 in
theorem r123_uniform_physical_distance (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ η > 0, ∀ u v : H2, ‖u‖ ≤ M → ‖v‖ ≤ M →
      ‖r76PhysicalL2 u-r76PhysicalL2 v‖ < η →
      ∀ x : Item14.X, ‖r77PhysicalContinuous u x-r77PhysicalContinuous v x‖ < ε := by
  obtain ⟨δ,hδ,hd⟩ := r112_uniform_physical_continuity (2*M) (ε/2)
    (by positivity) (by positivity)
  let A := (Real.pi*4/3*δ^3)*(ε/2)^2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨Real.sqrt A,Real.sqrt_pos.2 hA,fun u v hu hv huv => ?_⟩
  let w := u-v
  have hw : ‖w‖ ≤ 2*M := by
    calc
      _ ≤ ‖u‖+‖v‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hmod (x y : Item14.X) (hxy : dist x y < δ) :
      ‖r77PhysicalContinuous w x-r77PhysicalContinuous w y‖ ≤ ε/2 :=
    (hd w x y hw (by simpa only [dist_eq_norm] using hxy)).le
  have hdiff : r76PhysicalL2 w = r76PhysicalL2 u-r76PhysicalL2 v := by
    simp only [w,← r86_physicalL2CLM_eq,map_sub]
  have hsmall : ‖r76PhysicalL2 w‖^2 < A := by
    rw [hdiff,← Real.sq_sqrt hA.le]
    exact pow_lt_pow_left₀ huv (norm_nonneg _) (by norm_num)
  have h := r121_pointwise_of_l2_modulus δ ε hδ hε
    (r77PhysicalContinuous w) (r76PhysicalL2 w) (r77_physicalContinuous_ae w) hmod hsmall
  intro x
  simpa only [w,map_sub,BoundedContinuousFunction.sub_apply] using h x

set_option maxHeartbeats 1900000 in
theorem r123_actual_cylinder_family_compact
    {J : Type*} [MetricSpace J] [CompactSpace J]
    (K : Set Item14.X) (hK : IsCompact K)
    (U : ℕ → J → H2) (M L : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hb : ∀ n t, ‖U n t‖ ≤ M)
    (ht : ∀ n t s, ‖r76PhysicalL2 (U n t)-r76PhysicalL2 (U n s)‖ ≤ L*dist t s) :
    ∃ f : ℕ → (J × K) →ᵇ ℂ,
      (∀ n (p : J × K), f n p = r77PhysicalContinuous (U n p.1) p.2) ∧
        IsCompact (closure (range f)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : ℕ → J × K → ℂ := fun n p => r77PhysicalContinuous (U n p.1) p.2
  have heq : UniformEquicontinuous F := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    have hhalf : 0 < ε/2 := by positivity
    obtain ⟨η,hη,hηb⟩ := r123_uniform_physical_distance M (ε/2) hM hhalf
    obtain ⟨δ,hδ,hδb⟩ := r112_uniform_physical_continuity M (ε/2) hM hhalf
    let d := min δ (η/(L+1))
    have hLp : 0 < L+1 := by positivity
    refine ⟨d,lt_min hδ (div_pos hη hLp),fun p q hpq n => ?_⟩
    have ht' : dist p.1 q.1 < η/(L+1) := by
      apply (le_max_left (dist p.1 q.1) (dist p.2 q.2)).trans_lt
      exact (show max (dist p.1 q.1) (dist p.2 q.2) < d from hpq).trans_le (min_le_right _ _)
    have hx' : ‖(p.2:Item14.X)-(q.2:Item14.X)‖ < δ := by
      rw [← dist_eq_norm]
      change dist p.2 q.2 < δ
      exact ((le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans_lt
        (show max (dist p.1 q.1) (dist p.2 q.2) < d from hpq)).trans_le (min_le_left _ _)
    have hclose : ‖r76PhysicalL2 (U n p.1)-r76PhysicalL2 (U n q.1)‖ < η := by
      apply (ht n p.1 q.1).trans_lt
      have h := (lt_div_iff₀ hLp).1 ht'
      nlinarith only [h,(dist_nonneg : 0 ≤ dist p.1 q.1)]
    have hs := hδb (U n p.1) p.2 q.2 (hb n p.1) hx'
    have hu := hηb _ _ (hb n p.1) (hb n q.1) hclose q.2
    rw [dist_eq_norm]
    change ‖r77PhysicalContinuous (U n p.1) p.2-r77PhysicalContinuous (U n q.1) q.2‖ < ε
    have htri := dist_triangle (r77PhysicalContinuous (U n p.1) p.2)
      (r77PhysicalContinuous (U n p.1) q.2) (r77PhysicalContinuous (U n q.1) q.2)
    simp only [dist_eq_norm] at htri
    linarith
  let G (n : ℕ) : (J × K) →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨F n, (heq.uniformContinuous n).continuous⟩
  let B := ‖r77PhysicalContinuous‖*M
  have htarget (f : (J × K) →ᵇ ℂ) (p : J × K) (hf : f ∈ range G) :
      f p ∈ closedBall (0:ℂ) B := by
    obtain ⟨n,rfl⟩ := hf
    rw [mem_closedBall,dist_zero_right]
    change ‖r77PhysicalContinuous (U n p.1) p.2‖ ≤ B
    exact ((r77PhysicalContinuous (U n p.1)).norm_coe_le_norm p.2).trans
      ((r77PhysicalContinuous.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb n p.1) (norm_nonneg _)))
  have hEqRange : UniformEquicontinuous (fun f : range G => fun p : J × K => (f : (J × K) →ᵇ ℂ) p) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformEquicontinuous_iff.mp heq ε hε
    refine ⟨δ,hδ,fun p q hpq f => ?_⟩
    obtain ⟨j,hj⟩ := f.property
    rw [← hj]
    exact hd p q hpq j
  have hCompact := BoundedContinuousFunction.arzela_ascoli (closedBall (0:ℂ) B)
    (isCompact_closedBall _ _) (range G) htarget hEqRange.equicontinuous
  exact ⟨G,fun _ _ => rfl,hCompact⟩

theorem r123_actual_cylinder_compact
    {J : Type*} [MetricSpace J] [CompactSpace J]
    (K : Set Item14.X) (hK : IsCompact K)
    (U : ℕ → J → H2) (M L : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hb : ∀ n t, ‖U n t‖ ≤ M)
    (ht : ∀ n t s, ‖r76PhysicalL2 (U n t)-r76PhysicalL2 (U n s)‖ ≤ L*dist t s) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ f : (J × K) →ᵇ ℂ,
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : J × K,
        ‖r77PhysicalContinuous (U (k n) p.1) p.2-f p‖ < ε := by
  obtain ⟨G,hG,hCompact⟩ := r123_actual_cylinder_family_compact K hK U M L hM hL hb ht
  obtain ⟨f,_,k,hk,hlim⟩ := hCompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨k,hk,f,fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn p
  rw [← hG (k n) p]
  rw [← dist_eq_norm]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := G (k n)) (g := f) p).trans_lt hn

#print axioms r123_uniform_physical_distance
#print axioms r123_actual_cylinder_family_compact
#print axioms r123_actual_cylinder_compact
end HBL.V7.Item50
end

/-! Sequential weak compactness of a bounded separable Hilbert trajectory
snapshot, tracked by all continuous linear tests. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item50

theorem r138_weak_subsequence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (M : ℝ) (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ v : E, ‖v‖ ≤ M ∧
      ∀ L : E →L[ℂ] ℂ, Tendsto (fun n => L (u (k n))) atTop (𝓝 (L v)) := by
  let D := StrongDual ℂ E
  let K := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0:D) M
  have hK : IsCompact K := WeakDual.isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℂ E K hK
  let R := InnerProductSpace.toDual ℂ E
  let f (n : ℕ) : K := ⟨(R (u n)).toWeakDual, by
    change dist (R (u n)) 0 ≤ M
    simpa only [dist_zero_right,LinearIsometryEquiv.norm_map] using hM n⟩
  obtain ⟨g,k,hk,hlim⟩ := CompactSpace.tendsto_subseq f
  let v := R.symm g.val.toStrongDual
  refine ⟨k,hk,v,?_,fun L => ?_⟩
  · change ‖R.symm g.val.toStrongDual‖ ≤ M
    rw [LinearIsometryEquiv.norm_map]
    have hg : dist g.val.toStrongDual 0 ≤ M := g.property
    simpa only [dist_zero_right] using hg
  · let w := R.symm L
    have hw (z : E) : L z = inner ℂ w z := (InnerProductSpace.toDual_symm_apply).symm
    have hv : g.val w = inner ℂ v w := (InnerProductSpace.toDual_symm_apply).symm
    have hsub := continuous_subtype_val.continuousAt.tendsto.comp hlim
    have he := (WeakDual.eval_continuous (𝕜 := ℂ) w).continuousAt.tendsto.comp hsub
    change Tendsto (fun n => inner ℂ (u (k n)) w) atTop (𝓝 (g.val w)) at he
    rw [hv] at he
    simpa only [hw,Function.comp_def,inner_conj_symm] using
      Complex.continuous_conj.continuousAt.tendsto.comp he

theorem r138_weak_from_separating_tests
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {ι : Type*}
    (P : ι → E →L[ℂ] ℂ) (hP : ∀ u v : E, (∀ i, P i u = P i v) → u = v)
    (u : ℕ → E) (M : ℝ) (hM : ∀ n, ‖u n‖ ≤ M)
    (f : ι → ℂ) (hlim : ∀ i, Tendsto (fun n => P i (u n)) atTop (𝓝 (f i))) :
    ∃ v : E, ‖v‖ ≤ M ∧ (∀ i, P i v = f i) ∧
      ∀ L : E →L[ℂ] ℂ, Tendsto (fun n => L (u n)) atTop (𝓝 (L v)) := by
  obtain ⟨k,hk,v,hv,hw⟩ := r138_weak_subsequence u M hM
  have he (i : ι) : P i v = f i := tendsto_nhds_unique (hw (P i)) ((hlim i).comp hk.tendsto_atTop)
  refine ⟨v,hv,he,fun L => ?_⟩
  apply tendsto_of_subseq_tendsto
  intro b hb
  obtain ⟨c,hc,z,_,hz⟩ := r138_weak_subsequence (fun n => u (b n)) M (fun n => hM (b n))
  have hseen (i : ι) : P i z = f i := tendsto_nhds_unique (hz (P i))
    ((hlim i).comp (hb.comp hc.tendsto_atTop))
  have heq : z = v := hP z v (fun i => (hseen i).trans (he i).symm)
  exact ⟨c,heq ▸ hz L⟩

#print axioms r138_weak_subsequence
#print axioms r138_weak_from_separating_tests
end HBL.V7.Item50
end

/-! The physical representatives separate the actual H² coordinate.
Uniformly bounded physical pointwise convergence therefore fixes the
weak H² limit and all bounded linear tests along the same sequence. -/
noncomputable section
open Filter MeasureTheory FourierTransform
open scoped ENNReal Topology BoundedContinuousFunction
namespace HBL.V7.Item50

private def r139PhysicalTest (x : Item14.X) : H2 →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp r77PhysicalContinuous

theorem r139_actual_weak_of_pointwise (u : ℕ → H2) (M : ℝ)
    (hM : ∀ n, ‖u n‖ ≤ M) (f : Item14.X → ℂ)
    (hf : ∀ x, Tendsto (fun n => r77PhysicalContinuous (u n) x) atTop (𝓝 (f x))) :
    ∃ v : H2, ‖v‖ ≤ M ∧ (∀ x, r77PhysicalContinuous v x = f x) ∧
      ∀ L : H2 →L[ℂ] ℂ, Tendsto (fun n => L (u n)) atTop (𝓝 (L v)) := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hsep (a b : H2) (h : ∀ x, r139PhysicalTest x a = r139PhysicalTest x b) : a = b := by
    apply r80_physical_injective
    exact BoundedContinuousFunction.ext h
  exact r138_weak_from_separating_tests r139PhysicalTest hsep u M hM f hf

#print axioms r139_actual_weak_of_pointwise
end HBL.V7.Item50
end

/-! Weakly measurable Hilbert-valued functions are strongly measurable
in the separable spaces used by the physical H² flow. -/
noncomputable section
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped Topology
namespace HBL.V7.Item50

theorem r140_measurable_of_linear_tests {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (u : α → E) (h : ∀ L : E →L[ℂ] ℂ, Measurable (fun t => L (u t))) :
    Measurable u := by
  classical
  obtain ⟨w,b,_⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  have hh (i : w) : ∃ n : ℕ, dist (b i) (denseSeq E n) < 1/3 :=
    Metric.denseRange_iff.mp (denseRange_denseSeq E) (b i) _ (by norm_num)
  choose j hj using hh
  have hjinj : Function.Injective j := by
    intro i k hik
    by_contra hne
    have hd := dist_triangle (b i) (denseSeq E (j i)) (b k)
    have hk := hj k
    rw [← hik,dist_comm] at hk
    have hlt : ‖b i-b k‖ < 1 := by
      rw [← dist_eq_norm]
      linarith only [hd,hk,hj i]
    have hsq : ‖b i-b k‖^2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ),b.orthonormal.norm_eq_one i,b.orthonormal.norm_eq_one k,
        b.orthonormal.inner_eq_zero hne]
      norm_num
    have hcontra := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
    rw [hsq,one_pow] at hcontra
    norm_num at hcontra
  let : Countable w := hjinj.countable
  have : IsCountablyGenerated (atTop : Filter (Finset w)) := atTop_basis.isCountablyGenerated
  let v (s : Finset w) (t : α) : E := ∑ i ∈ s, inner ℂ (b i) (u t) • b i
  apply measurable_of_tendsto_metrizable' (f := v) atTop
  · intro s
    exact s.measurable_sum fun i _ => (h (innerSL ℂ (b i))).smul measurable_const
  · apply tendsto_pi_nhds.2
    intro t
    simpa only [v,← b.repr_apply_apply,HasSum,SummationFilter.unconditional_filter] using b.hasSum_repr (u t)

#print axioms r140_measurable_of_linear_tests
end HBL.V7.Item50
end

/-! Weak convergence of Bochner primitives under a common interval
bound. This is used on the interaction-picture Hartree equation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace HBL.V7.Item50

theorem r141_weak_interval_primitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b M : ℝ} (F : ℕ → ℝ → E) (G : ℝ → E)
    (hi : ∀ n, IntervalIntegrable (F n) volume a b)
    (hG : IntervalIntegrable G volume a b)
    (hB : ∀ n t, t ∈ Ι a b → ‖F n t‖ ≤ M)
    (h : ∀ t ∈ Ι a b, ∀ L : E →L[ℂ] ℂ,
      Tendsto (fun n => L (F n t)) atTop (𝓝 (L (G t)))) (L : E →L[ℂ] ℂ) :
    Tendsto (fun n => L (∫ t in a..b, F n t)) atTop (𝓝 (L (∫ t in a..b, G t))) := by
  have hmeas : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (fun t => L (F n t)) (volume.restrict (Ι a b)) :=
    Eventually.of_forall fun n => L.continuous.comp_aestronglyMeasurable
      (intervalIntegrable_iff.mp (hi n)).aestronglyMeasurable
  have hbd : ∀ᶠ n : ℕ in atTop, ∀ᵐ t, t ∈ Ι a b → ‖L (F n t)‖ ≤ ‖L‖*M :=
    Eventually.of_forall fun n => Eventually.of_forall fun t ht =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB n t ht) (norm_nonneg _))
  have hlim : ∀ᵐ t, t ∈ Ι a b →
      Tendsto (fun n => L (F n t)) atTop (𝓝 (L (G t))) :=
    Eventually.of_forall fun t ht => h t ht L
  have H := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => ‖L‖*M) hmeas hbd intervalIntegrable_const hlim
  have he (n : ℕ) : (∫ t in a..b, L (F n t)) = L (∫ t in a..b, F n t) :=
    L.intervalIntegral_comp_comm (hi n)
  simpa only [he,L.intervalIntegral_comp_comm hG] using H

#print axioms r141_weak_interval_primitive
end HBL.V7.Item50
end

/-! The true mild Hartree equation in interaction coordinates on an
arbitrary physical time interval. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace HBL.V7.Item50

def r172FlowInteraction (u : ℝ → H2) (t : ℝ) : H2 :=
  r74Free (-t) (u t)

def r172InteractionSource (u : ℝ → H2) (t : ℝ) : H2 :=
  r74Free (-t) (r87HartreeRhs (u t))

def r172ActualMildOn (J : Set ℝ) (u : ℝ → H2) : Prop :=
  ContinuousOn u J ∧ ∀ s ∈ J, ∀ t ∈ J,
    r172FlowInteraction u t = r172FlowInteraction u s+
      ∫ x in s..t, r172InteractionSource u x

set_option maxHeartbeats 2000000 in
private theorem r172_interaction_source_cont (J : Set ℝ) (u : ℝ → H2)
    (hu : ContinuousOn u J) : ContinuousOn (r172InteractionSource u) J := by
  have hR : ContinuousOn (fun t => r87HartreeRhs (u t)) J :=
    r87_hartree_continuous.comp_continuousOn hu
  have hp : ContinuousOn (fun t : ℝ => (-t,r87HartreeRhs (u t))) J :=
    continuous_neg.continuousOn.prodMk hR
  exact r75_free_joint.comp_continuousOn (f := fun t : ℝ => (-t,r87HartreeRhs (u t))) hp

private theorem r172_free_interaction_cancel (t : ℝ) (f : H2) :
    r74Free t (r74Free (-t) f) = f := by
  rw [← r74_free_add_time,add_neg_cancel,r74_free_zero]

private theorem r172_interaction_integrable (J : Set ℝ) (u : ℝ → H2)
    (hJ : Convex ℝ J) (hu : ContinuousOn u J) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    IntervalIntegrable (r172InteractionSource u) volume s t :=
  ((r172_interaction_source_cont J u hu).mono (by rw [← segment_eq_uIcc]; exact hJ.segment_subset hs ht)).intervalIntegrable

private theorem r172_interaction_to_physical_integral (u : ℝ → H2) (s t a : ℝ)
    (hi : IntervalIntegrable (r172InteractionSource u) volume s t) :
    r74Free a (∫ x in s..t, r172InteractionSource u x) =
      ∫ x in s..t, r74Free (a-x) (r87HartreeRhs (u x)) := by
  change r74FreeLinear a (∫ x in s..t, r172InteractionSource u x) = _
  rw [← (r74FreeLinear a).intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro x _
  change r74Free a (r74Free (-x) (r87HartreeRhs (u x))) =
    r74Free (a-x) (r87HartreeRhs (u x))
  rw [← r74_free_add_time,sub_eq_add_neg]

theorem r172_mild_arbitrary_times (J : Set ℝ) (u : ℝ → H2) (hJ : Convex ℝ J)
    (hu : r172ActualMildOn J u) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    u t = r74Free (t-s) (u s)+∫ x in s..t, r74Free (t-x) (r87HartreeRhs (u x)) := by
  have hi := r172_interaction_integrable J u hJ hu.1 hs ht
  have h := congrArg (r74Free t) (hu.2 s hs t ht)
  rw [r74_free_linear_add,r172_interaction_to_physical_integral u s t t hi] at h
  unfold r172FlowInteraction at h
  rw [r172_free_interaction_cancel,← r74_free_add_time,← sub_eq_add_neg] at h
  exact h

private theorem r172_mild_from_anchor (J : Set ℝ) (u : ℝ → H2) (hJ : Convex ℝ J)
    (hu : ContinuousOn u J) (a : ℝ) (ha : a ∈ J)
    (he : ∀ t ∈ J, r172FlowInteraction u t =
      r172FlowInteraction u a+∫ x in a..t, r172InteractionSource u x) :
    r172ActualMildOn J u := by
  refine ⟨hu,fun s hs t ht => ?_⟩
  have hI := r172_interaction_integrable J u hJ hu ha hs
  have hJt := r172_interaction_integrable J u hJ hu ha ht
  have h := intervalIntegral.integral_interval_sub_left hJt hI
  rw [he t ht,he s hs,← h]
  abel

theorem r172_mild_from_physical_anchor (J : Set ℝ) (u : ℝ → H2) (hJ : Convex ℝ J)
    (hu : ContinuousOn u J) (a : ℝ) (ha : a ∈ J)
    (he : ∀ t ∈ J, u t = r74Free (t-a) (u a)+
      ∫ x in a..t, r74Free (t-x) (r87HartreeRhs (u x))) :
    r172ActualMildOn J u := by
  apply r172_mild_from_anchor J u hJ hu a ha
  intro t ht
  have hi := r172_interaction_integrable J u hJ hu ha ht
  have h := congrArg (r74Free (-t)) (he t ht)
  rw [← r172_interaction_to_physical_integral u a t t hi,r74_free_linear_add] at h
  have hcancel : r74Free (-t) (r74Free t (∫ x in a..t, r172InteractionSource u x)) =
      ∫ x in a..t, r172InteractionSource u x := by
    simpa only [neg_neg] using
      r172_free_interaction_cancel (-t) (∫ x in a..t, r172InteractionSource u x)
  rw [hcancel,← r74_free_add_time] at h
  have htime : -t+(t-a) = -a := by ring
  rw [htime] at h
  exact h

/-- Translation of a genuinely constructed local mild orbit gives the
same interaction identity on the absolute time interval. -/
theorem r172_translate_actual_mild (a d : ℝ) (hd : 0 < d) (v : H2) (U : ℝ → H2)
    (hc : ContinuousOn U (Icc (-d) d))
    (hv : ∀ t ∈ Icc (-d) d, U t = r74Free t v+
      ∫ x in (0:ℝ)..t, r74Free (t-x) (r87HartreeRhs (U x))) :
    r172ActualMildOn (Icc (a-d) (a+d)) (fun t => U (t-a)) := by
  let J := Icc (a-d) (a+d)
  let u : ℝ → H2 := fun t => U (t-a)
  have ha : a ∈ J := ⟨by linarith,by linarith⟩
  have harg (t : ℝ) (ht : t ∈ J) : t-a ∈ Icc (-d) d := by
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have huc : ContinuousOn u J :=
    hc.comp ((continuous_id.sub continuous_const).continuousOn) harg
  have h0 : U 0 = v := by
    simpa only [r74_free_zero,intervalIntegral.integral_same,add_zero] using
      hv 0 ⟨neg_nonpos.mpr hd.le,hd.le⟩
  apply r172_mild_from_physical_anchor J u (convex_Icc _ _) huc a ha
  intro t ht
  unfold u
  rw [sub_self,h0,hv (t-a) (harg t ht)]
  congr 1
  let f (y : ℝ) := r74Free (t-y) (r87HartreeRhs (U (y-a)))
  have hshift := intervalIntegral.integral_comp_add_right
    (f := f) (a := (0:ℝ)) (b := t-a) a
  rw [zero_add,sub_add_cancel] at hshift
  refine (intervalIntegral.integral_congr (fun x _ => ?_)).trans hshift
  dsimp only [f]
  rw [show t-(x+a)=t-a-x by ring,show x+a-a=x by ring]

#print axioms r172_mild_arbitrary_times
#print axioms r172_translate_actual_mild
end HBL.V7.Item50
end

/-! Recover the genuine mild equation by passing to the limit directly
in the interaction primitive. Only one time-dependent source is needed. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval ENNReal
namespace HBL.V7.Item50

local instance : MeasurableSpace H2 := borel H2
local instance : BorelSpace H2 := ⟨rfl⟩

set_option maxHeartbeats 3800000 in
theorem r227_actual_mild_of_weak_interaction (a b : ℝ) (hab : a ≤ b)
    (U : ℕ → ℝ → H2) (v : ℝ → H2) (hv : Measurable v) (M : ℝ)
    (hU : ∀ n, r172ActualMildOn (Icc a b) (U n))
    (hN : ∀ t ∈ Icc a b, ‖r87HartreeRhs (v t)‖ ≤ M ∧ ∀ n, ‖r87HartreeRhs (U n t)‖ ≤ M)
    (hW : ∀ t ∈ Icc a b, ∀ L : H2 →L[ℂ] ℂ,
      Tendsto (fun n => L (U n t)) atTop (𝓝 (L (v t))))
    (hWN : ∀ t ∈ Icc a b, ∀ L : H2 →L[ℂ] ℂ,
      Tendsto (fun n => L (r87HartreeRhs (U n t))) atTop (𝓝 (L (r87HartreeRhs (v t))))) :
    r172ActualMildOn (Icc a b) v := by
  let J := Icc a b
  let G := r172InteractionSource v
  let F (n : ℕ) := r172InteractionSource (U n)
  let p := r172FlowInteraction v
  let pₙ (n : ℕ) := r172FlowInteraction (U n)
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have ha : a ∈ J := ⟨le_rfl,hab⟩
  have htime : Measurable (fun s : ℝ => -s) := continuous_neg.measurable
  have hVm : Measurable (r87HartreeRhs ∘ v) := r87_hartree_continuous.measurable.comp hv
  have hGm : Measurable G := by
    change Measurable ((fun q : ℝ × H2 => r74Free q.1 q.2) ∘ (fun t => (-t,r87HartreeRhs (v t))))
    exact r75_free_joint.measurable.comp (htime.prodMk hVm)
  have hGi : IntegrableOn G J := by
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    refine Integrable.of_bound hGm.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Icc] with s hs
    change ‖r74Free (-s) (r87HartreeRhs (v s))‖ ≤ _
    rw [r74_free_norm]
    exact (hN s hs).1
  have hPg (t : ℝ) (ht : t ∈ J) : IntervalIntegrable G volume a t :=
    (hGi.mono_set (uIcc_subset_Icc ha ht)).intervalIntegrable
  have hPf (n : ℕ) (t : ℝ) (ht : t ∈ J) : IntervalIntegrable (F n) volume a t :=
    ((r172_interaction_source_cont J (U n) (hU n).1).mono (uIcc_subset_Icc ha ht)).intervalIntegrable
  have hweak_p (t : ℝ) (ht : t ∈ J) (L : H2 →L[ℂ] ℂ) :
      Tendsto (fun n => L (pₙ n t)) atTop (𝓝 (L (p t))) :=
    hW t ht (L.comp (r74FreeLinear (-t)))
  have hAnchor (t : ℝ) (ht : t ∈ J) : p t = p a+∫ s in a..t, G s := by
    let q := p a+∫ s in a..t, G s
    have hCL (L : H2 →L[ℂ] ℂ) : L (p t) = L q := by
      have hB (n : ℕ) (s : ℝ) (hs : s ∈ Ι a t) : ‖F n s‖ ≤ M := by
        change ‖r74Free (-s) (r87HartreeRhs (U n s))‖ ≤ M
        rw [r74_free_norm]
        exact (hN s (uIcc_subset_Icc ha ht (uIoc_subset_uIcc hs))).2 n
      have hWf (s : ℝ) (hs : s ∈ Ι a t) (A : H2 →L[ℂ] ℂ) :
          Tendsto (fun n => A (F n s)) atTop (𝓝 (A (G s))) :=
        hWN s (uIcc_subset_Icc ha ht (uIoc_subset_uIcc hs)) (A.comp (r74FreeLinear (-s)))
      have hi : Tendsto (fun n : ℕ => L (∫ s in a..t, F n s)) atTop
          (𝓝 (L (∫ s in a..t, G s))) :=
        r141_weak_interval_primitive F G (fun n => hPf n t ht) (hPg t ht) hB hWf L
      have htq : Tendsto (fun n => L (pₙ n t)) atTop (𝓝 (L q)) := by
        have hq : L q = L (p a)+L (∫ s in a..t, G s) := L.map_add _ _
        rw [hq]
        refine ((hweak_p a ha L).add hi).congr' ?_
        filter_upwards with n
        rw [← map_add]
        exact congrArg L ((hU n).2 a ha t ht).symm
      exact tendsto_nhds_unique (hweak_p t ht L) htq
    have hz : inner ℂ (p t-q) (p t-q) = 0 := by
      rw [inner_sub_right]
      exact sub_eq_zero.mpr (hCL ((innerSL ℂ) (p t-q)))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have hpc : ContinuousOn p J := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hPg b ⟨hab,le_rfl⟩) left_mem_uIcc
    have hc : ContinuousOn (fun t => p a+∫ s in a..t, G s) J :=
      continuousOn_const.add (by simpa only [uIcc_of_le hab] using h)
    exact hc.congr hAnchor
  have hvc : ContinuousOn v J := by
    have hp : ContinuousOn (fun t : ℝ => (t,p t)) J :=
      continuous_id.continuousOn.prodMk hpc
    have hc : ContinuousOn (fun t => r74Free t (p t)) J :=
      r75_free_joint.comp_continuousOn (f := fun t : ℝ => (t,p t)) hp
    exact hc.congr (fun t _ => (r172_free_interaction_cancel t (v t)).symm)
  exact r172_mild_from_anchor J v (convex_Icc _ _) hvc a ha hAnchor

#print axioms r227_actual_mild_of_weak_interaction
end HBL.V7.Item50
end

/-! Gluing and uniform continuation of actual Hartree mild solutions
on adjacent physical time intervals. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal
namespace HBL.V7.Item50

private theorem r173_mild_mono {J K : Set ℝ} {u : ℝ → H2}
    (hu : r172ActualMildOn J u) (hK : K ⊆ J) : r172ActualMildOn K u :=
  ⟨hu.1.mono hK,fun s hs t ht => hu.2 s (hK hs) t (hK ht)⟩

theorem r173_join_actual_flows (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (p q : ℝ → H2) (hp : r172ActualMildOn (Icc a b) p) (hq : r172ActualMildOn (Icc b c) q)
    (he : p b = q b) :
    ∃ u : ℝ → H2, r172ActualMildOn (Icc a c) u ∧
      (∀ t ∈ Icc a b, u t = p t) ∧ (∀ t ∈ Icc b c, u t = q t) := by
  let u : ℝ → H2 := fun t => if t ≤ b then p t else q t
  have hl (t : ℝ) (ht : t ∈ Icc a b) : u t = p t := ite_eq_left ht.2
  have hr (t : ℝ) (ht : t ∈ Icc b c) : u t = q t := by
    by_cases h : t ≤ b
    · have H : t = b := le_antisymm h ht.1
      subst t
      simpa [u] using he
    · exact ite_eq_right h
  refine ⟨u,?_,hl,hr⟩
  have hcu : ContinuousOn u (Icc a c) := by
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hp.1.congr hl).union_of_isClosed (hq.1.congr hr) isClosed_Icc isClosed_Icc
  have hb : b ∈ Icc a c := ⟨hab,hbc⟩
  have hb₁ : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hb₂ : b ∈ Icc b c := ⟨le_rfl,hbc⟩
  apply r172_mild_from_anchor (Icc a c) u (convex_Icc _ _) hcu b hb
  intro t ht
  by_cases h : t ≤ b
  · have ht₁ : t ∈ Icc a b := ⟨ht.1,h⟩
    have hEq : (∫ x in b..t, r172InteractionSource u x) =
        ∫ x in b..t, r172InteractionSource p x := by
      apply intervalIntegral.integral_congr
      intro x hx
      unfold r172InteractionSource
      rw [hl x (uIcc_subset_Icc hb₁ ht₁ hx)]
    rw [hEq]
    unfold r172FlowInteraction
    rw [hl t ht₁,hl b hb₁]
    exact hp.2 b hb₁ t ht₁
  · have ht₂ : t ∈ Icc b c := ⟨le_of_lt (lt_of_not_ge h),ht.2⟩
    have hEq : (∫ x in b..t, r172InteractionSource u x) =
        ∫ x in b..t, r172InteractionSource q x := by
      apply intervalIntegral.integral_congr
      intro x hx
      unfold r172InteractionSource
      rw [hr x (uIcc_subset_Icc hb₂ ht₂ hx)]
    rw [hEq]
    unfold r172FlowInteraction
    rw [hr t ht₂,hr b hb₂]
    exact hq.2 b hb₂ t ht₂

/-- Both endpoints of a real Hartree orbit can be continued by a common
time depending only on their true H² bounds. -/
theorem r174_actual_uniform_closed_continuation (M : ℝ≥0) :
    ∃ d > 0, ∀ a b : ℝ, a ≤ b → ∀ u : ℝ → H2,
      r172ActualMildOn (Icc a b) u → ‖u a‖ ≤ M → ‖u b‖ ≤ M →
        ∃ w : ℝ → H2, r172ActualMildOn (Icc (a-d) (b+d)) w ∧
          ∀ t ∈ Icc a b, w t = u t := by
  let R : ℝ≥0 := M+1
  let L := R87BallEstimates.normBound r87_hartree_bounds R
  let K := R87BallEstimates.lipBound r87_hartree_bounds R
  let d : ℝ := ((L:ℝ)+1)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hsize : (L:ℝ)*d ≤ (R:ℝ)-(M:ℝ) := by
    have hR : (R:ℝ)-(M:ℝ) = 1 := by simp [R]
    rw [hR,show d = ((L:ℝ)+1)⁻¹ from rfl,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)
  obtain ⟨F,hF,hsol⟩ := r93_local_duhamel_family r87HartreeRhs r87_hartree_continuous
    R M L K d hd hsize (R87BallEstimates.lipschitzOn r87_hartree_bounds R)
    (R87BallEstimates.norm_le r87_hartree_bounds R)
  refine ⟨d,hd,?_⟩
  intro a b hab u hu hua hub
  have hext (x : ℝ) (v : H2) (hv : ‖v‖ ≤ M) :
      r172ActualMildOn (Icc (x-d) (x+d)) (fun t => F (v,t-x)) ∧ F (v,x-x) = v := by
    have hball : v ∈ closedBall (0:H2) M := by simpa [mem_closedBall,dist_zero_right] using hv
    have hcont : ContinuousOn (fun t => F (v,t)) (Icc (-d) d) :=
      hF.comp ((continuous_const.prodMk continuous_id).continuousOn)
        (fun _ ht => ⟨hball,ht⟩)
    exact ⟨r172_translate_actual_mild x d hd v (fun t => F (v,t)) hcont (hsol v hball).2,
      by rw [sub_self]; exact (hsol v hball).1⟩
  obtain ⟨hleft,hleft₀⟩ := hext a (u a) hua
  obtain ⟨hright,hright₀⟩ := hext b (u b) hub
  have hal : a-d ≤ a := by linarith
  have hbr : b ≤ b+d := by linarith
  have hL := r173_mild_mono hleft (Icc_subset_Icc_right (by linarith : a ≤ a+d))
  have hR := r173_mild_mono hright (Icc_subset_Icc_left (by linarith : b-d ≤ b))
  obtain ⟨w₁,hw₁,_,he₁⟩ := r173_join_actual_flows (a-d) a b hal hab (fun t => F (u a,t-a)) u
    hL hu hleft₀
  have he₀ : w₁ b = F (u b,b-b) := (he₁ b ⟨hab,le_rfl⟩).trans hright₀.symm
  obtain ⟨w,hw,he₂,_⟩ := r173_join_actual_flows (a-d) b (b+d) (hal.trans hab) hbr w₁
    (fun t => F (u b,t-b)) hw₁ hR he₀
  exact ⟨w,hw,fun t ht => (he₂ t ⟨hal.trans ht.1,ht.2⟩).trans (he₁ t ht)⟩

#print axioms r173_join_actual_flows
#print axioms r174_actual_uniform_closed_continuation
end HBL.V7.Item50
end

/-! One subsequence for all compact restrictions of a terminal orbit,
obtained in the countable product of their compact closures. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item50

theorem r177_countable_compact_restrictions
    {E : ℕ → Type*} [∀ m, MetricSpace (E m)]
    (g : ∀ m, ℕ → E m) (hg : ∀ m, IsCompact (closure (range (g m)))) :
    ∃ (k : ℕ → ℕ) (f : ∀ m, E m), StrictMono k ∧
      ∀ m, Tendsto (fun n => g m (k n)) atTop (𝓝 (f m)) := by
  let K (m : ℕ) : Set (E m) := closure (range (g m))
  let hcompact (m : ℕ) : CompactSpace (K m) := isCompact_iff_compactSpace.mp (hg m)
  let G (n : ℕ) (m : ℕ) : K m := ⟨g m n,subset_closure (mem_range_self n)⟩
  have hcomp : IsCompact (univ : Set (∀ m, K m)) := isCompact_univ
  obtain ⟨z,_,k,hk,ht⟩ := hcomp.tendsto_subseq (fun n => mem_univ (G n))
  refine ⟨k,fun m => z m,hk,fun m => ?_⟩
  let p : (∀ m, K m) → E m := fun z => z m
  have hp : Continuous p := continuous_subtype_val.comp (continuous_apply m)
  exact hp.continuousAt.tendsto.comp ht

/-- Compact restrictions may omit finitely many initial sequence members.
The chosen subsequence still converges on each restriction eventually. -/
theorem r177_eventual_compact_restrictions
    {E : ℕ → Type*} [∀ m, MetricSpace (E m)]
    (g : ∀ m, ℕ → E m) (N : ℕ → ℕ)
    (hg : ∀ m, IsCompact (closure (g m '' Ici (N m)))) :
    ∃ (k : ℕ → ℕ) (f : ∀ m, E m), StrictMono k ∧
      ∀ m, Tendsto (fun n => g m (k n)) atTop (𝓝 (f m)) := by
  have hfull (m : ℕ) : IsCompact (closure (range (g m))) := by
    have he : range (g m) = (g m '' Iio (N m)) ∪ (g m '' Ici (N m)) := by
      rw [← image_union,Iio_union_Ici,image_univ]
    rw [he,closure_union]
    have hfin : (g m '' Iio (N m)).Finite := (Set.finite_Iio (N m)).image _
    exact hfin.isCompact.closure.union (hg m)
  exact r177_countable_compact_restrictions g hfull

#print axioms r177_countable_compact_restrictions
#print axioms r177_eventual_compact_restrictions
end HBL.V7.Item50
end

/-! Local uniform physical convergence on uniformly bounded H² sets
determines the actual Hartree nonlinearity and its weak H² limit. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace HBL.V7.Item50
open HBL.Modulation.AffineTail HBL.RegularRadiation

private theorem r178_quartic_integrable (v : H2) :
    Integrable (quarticDensity (r77PhysicalContinuous v)) := by
  refine (L1.integrable_coeFn (r86DensityL1 v)).congr ?_
  filter_upwards [r86_densityL1_realizes v] with x hx
  exact hx.trans (r86_density_realizes v x)

private theorem r178_density_uniform (M : ℝ≥0) :
    ∃ D ≥ 0, ∀ v : H2, ‖v‖ ≤ M →
      (∫ y : Item14.X, ‖quarticDensity (r77PhysicalContinuous v) y‖) ≤ D := by
  let R := ‖r77PhysicalContinuous‖*(M:ℝ)
  let C := ‖r86PhysicalL2CLM‖*(M:ℝ)
  let D := R^2*C^2
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro v hv
  let u := r77PhysicalContinuous v
  let z := r76PhysicalL2 v
  have hC : ‖z‖ ≤ C := by
    rw [show z = r86PhysicalL2CLM v from (r86_physicalL2CLM_eq v).symm]
    exact (r86PhysicalL2CLM.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hR (x : Item14.X) : ‖u x‖ ≤ R := (r77_physicalContinuous_bound v x).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hz : Integrable (fun y : Item14.X => ‖z y‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).aestronglyMeasurable).1 (Lp.memLp z)
  have hh : (∫ y : Item14.X, ‖z y‖^2) = ‖z‖^2 := lap_square z
  calc
    _ ≤ ∫ y : Item14.X, R^2*‖z y‖^2 := by
      apply integral_mono_ae (r178_quartic_integrable v).norm (hz.const_mul _)
      filter_upwards [r77_physicalContinuous_ae v] with y he
      rw [quarticDensity,Complex.norm_real,Real.norm_of_nonneg (by positivity),
        show z y = u y from he.symm]
      calc
        _ = ‖u y‖^2 * ‖u y‖^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hR y) 2) (sq_nonneg _)
    _ ≤ D := by
      rw [integral_const_mul,hh]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hC 2) (sq_nonneg _)

theorem r178_actual_hartree_pointwise_of_local_uniform (M : ℝ≥0) (v : ℕ → H2) (u : H2)
    (hv : ∀ n, ‖v n‖ ≤ M) (hu : ‖u‖ ≤ M)
    (hL : ∀ L ε : ℝ, 0 < L → 0 < ε → ∀ᶠ n in atTop,
      ∀ y ∈ closedBall (0:Item14.X) L,
        ‖r77PhysicalContinuous (v n) y-r77PhysicalContinuous u y‖ ≤ ε)
    (x : Item14.X) :
    Tendsto (fun n => r77PhysicalContinuous (r86Hartree (v n)) x) atTop
      (𝓝 (r77PhysicalContinuous (r86Hartree u) x)) := by
  obtain ⟨D,hD,hBd⟩ := r178_density_uniform M
  let A := ‖x‖
  let R := ‖r77PhysicalContinuous‖*(M:ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB (w : H2) (hw : ‖w‖ ≤ M) (y : Item14.X) : ‖r77PhysicalContinuous w y‖ ≤ R :=
    (r77_physicalContinuous_bound w y).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hm : 0 ≤ nearMass := by
    unfold nearMass
    apply integral_nonneg
    intro y
    unfold nearKernel kernel
    exact indicator_nonneg (fun _ _ => by positivity) _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let E := |hartreeKappa| * (2*D*R^3)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let s := Real.sqrt (2*E/ε)+1
  have hs : 0 < s := by dsimp [s]; positivity
  let L := A+s
  have hAL : A < L := by dsimp [L]; linarith
  have hL0 : 0 < L := (norm_nonneg x).trans_lt hAL
  have hTail : E*((L-A)^2)⁻¹ < ε/2 := by
    have e : L-A = s := by dsimp [L]; ring
    rw [e,← div_eq_mul_inv]
    apply (div_lt_iff₀ (sq_pos_of_pos hs)).2
    have hq : 0 ≤ 2*E/ε := by positivity
    have hsq := Real.sq_sqrt hq
    have hroot := Real.sqrt_nonneg (2*E/ε)
    have ht : 2*E/ε < s^2 := by dsimp [s]; nlinarith only [hsq,hroot]
    have hh := mul_lt_mul_of_pos_right ht hε
    have hclear : (2*E/ε)*ε = 2*E := by field_simp [hε.ne']
    rw [hclear] at hh
    nlinarith
  let S := |hartreeKappa| * ((nearMass+(volume : Measure Item14.X).real (closedBall 0 L))*
    (4*R^3)*R^3+(nearMass*R^4+D)*(3*R^2))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let η := ε/(2*(S+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hSη : S*η ≤ ε/2 := by
    dsimp [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hε]
  filter_upwards [hL L η hL0 hη] with n hn
  rw [dist_eq_norm,r86_hartree_realizes,r86_hartree_realizes]
  have h := r109_local_hartree_difference (r77PhysicalContinuous (v n))
    (r77PhysicalContinuous u) (r178_quartic_integrable _) (r178_quartic_integrable _)
    R η A L hR hη.le hAL (hB (v n) (hv n)) (hB u hu) hn x le_rfl
  have h1 := hBd (v n) (hv n)
  have h2 := hBd u hu
  dsimp only at h
  apply h.trans_lt
  have hEstimate :
      |hartreeKappa| *
          (((nearMass + (volume : Measure Item14.X).real (closedBall 0 L))*(4*R^3*η)+
             ((L-A)^2)⁻¹*((∫ y, ‖quarticDensity (r77PhysicalContinuous (v n)) y‖)+
               ∫ y, ‖quarticDensity (r77PhysicalContinuous u) y‖))*R^3+
           (nearMass*R^4+∫ y, ‖quarticDensity (r77PhysicalContinuous u) y‖)*(3*R^2*η))
        ≤ S*η+E*((L-A)^2)⁻¹ := by
    calc
      _ ≤ |hartreeKappa| *
          (((nearMass + (volume : Measure Item14.X).real (closedBall 0 L))*(4*R^3*η)+
              ((L-A)^2)⁻¹*(D+D))*R^3+(nearMass*R^4+D)*(3*R^2*η)) := by gcongr
      _ = _ := by dsimp [S,E]; ring
  exact hEstimate.trans_lt (by linarith)

theorem r178_actual_nonlinear_weak_of_local_uniform (M : ℝ≥0) (v : ℕ → H2) (u : H2)
    (hv : ∀ n, ‖v n‖ ≤ M) (hu : ‖u‖ ≤ M)
    (hL : ∀ L ε : ℝ, 0 < L → 0 < ε → ∀ᶠ n in atTop,
      ∀ y ∈ closedBall (0:Item14.X) L,
        ‖r77PhysicalContinuous (v n) y-r77PhysicalContinuous u y‖ ≤ ε) :
    ∀ L : H2 →L[ℂ] ℂ,
      Tendsto (fun n => L (r87HartreeRhs (v n))) atTop (𝓝 (L (r87HartreeRhs u))) := by
  let D : ℝ := R87BallEstimates.normBound r87_hartree_bounds M
  have hBd (n : ℕ) : ‖r86Hartree (v n)‖ ≤ D := by
    have hn : v n ∈ closedBall (0:H2) M := by simpa [mem_closedBall,dist_zero_right] using hv n
    simpa only [r87HartreeRhs,norm_smul,Complex.norm_I,one_mul,D] using
      R87BallEstimates.norm_le r87_hartree_bounds M (v n) hn
  obtain ⟨w,_,hw,ht⟩ := r139_actual_weak_of_pointwise
    (fun n => r86Hartree (v n)) D hBd (r77PhysicalContinuous (r86Hartree u))
    (r178_actual_hartree_pointwise_of_local_uniform M v u hv hu hL)
  have he : w = r86Hartree u := r80_physical_injective
    (BoundedContinuousFunction.ext hw)
  intro L
  simpa only [r87HartreeRhs,map_smul,he] using tendsto_const_nhds.smul (ht L)

#print axioms r178_actual_hartree_pointwise_of_local_uniform
#print axioms r178_actual_nonlinear_weak_of_local_uniform
end HBL.V7.Item50
end

/-! Extract a single genuine mild Hartree solution from local uniform
physical convergence on a finite terminal slab. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace HBL.V7.Item50

local instance : MeasurableSpace H2 := borel H2
local instance : BorelSpace H2 := ⟨rfl⟩

set_option maxHeartbeats 2200000 in
theorem r179_actual_mild_limit_of_local_uniform
    (a b : ℝ) (hab : a ≤ b) (U : ℕ → ℝ → H2) (F : ℝ → Item14.X → ℂ) (M : ℝ≥0)
    (hU : ∀ n, r172ActualMildOn (Icc a b) (U n))
    (hM : ∀ n t, t ∈ Icc a b → ‖U n t‖ ≤ M)
    (hF : ∀ t ∈ Icc a b, ∀ L ε : ℝ, 0 < L → 0 < ε →
      ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:Item14.X) L,
        ‖r77PhysicalContinuous (U n t) x-F t x‖ ≤ ε) :
    ∃ v : ℝ → H2, r172ActualMildOn (Icc a b) v ∧
      (∀ t ∈ Icc a b, ‖v t‖ ≤ M ∧ ∀ x, r77PhysicalContinuous (v t) x = F t x) ∧
      ∀ t ∈ Icc a b, ∀ L : H2 →L[ℂ] ℂ,
        Tendsto (fun n => L (U n t)) atTop (𝓝 (L (v t))) := by
  classical
  let J := Icc a b
  have hJ : MeasurableSet J := measurableSet_Icc
  have hp (t : J) (x : Item14.X) :
      Tendsto (fun n => r77PhysicalContinuous (U n t) x) atTop (𝓝 (F t x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hF t t.property (‖x‖+1) (ε/2) (by positivity) (by positivity)] with n hn
    have hx : x ∈ closedBall (0:Item14.X) (‖x‖+1) := by
      simp only [mem_closedBall,dist_zero_right]
      linarith
    rw [dist_eq_norm]
    exact (hn x hx).trans_lt (by linarith)
  have hsel (t : J) :
      ∃ v : H2, ‖v‖ ≤ M ∧ (∀ x, r77PhysicalContinuous v x = F t x) ∧
        ∀ L : H2 →L[ℂ] ℂ, Tendsto (fun n => L (U n t)) atTop (𝓝 (L v)) :=
    r139_actual_weak_of_pointwise (fun n => U n t) M (fun n => hM n t t.property) (F t) (hp t)
  choose vJ hV hVf hVw using hsel
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hvMeas : Measurable vJ := by
    apply r140_measurable_of_linear_tests
    intro L
    apply measurable_of_tendsto_metrizable (f := fun n (t : J) => L (U n t))
    · intro n
      exact (L.continuous.comp
        (continuousOn_iff_continuous_domRestrict.mp (hU n).1)).measurable
    · exact tendsto_pi_nhds.mpr fun t => hVw t L
  obtain ⟨v,hvMeas',hvEq⟩ := (MeasurableEmbedding.subtype_coe hJ).exists_measurable_extend
    hvMeas (fun _ => ⟨(0:H2)⟩)
  have hv0 (t : J) : v t = vJ t := congrFun hvEq t
  have hvb (t : ℝ) (ht : t ∈ J) : ‖v t‖ ≤ M := by
    rw [hv0 ⟨t,ht⟩]
    exact hV ⟨t,ht⟩
  have hvf (t : ℝ) (ht : t ∈ J) (x : Item14.X) : r77PhysicalContinuous (v t) x = F t x := by
    rw [hv0 ⟨t,ht⟩]
    exact hVf ⟨t,ht⟩ x
  have hvw (t : ℝ) (ht : t ∈ J) (L : H2 →L[ℂ] ℂ) :
      Tendsto (fun n => L (U n t)) atTop (𝓝 (L (v t))) := by
    rw [hv0 ⟨t,ht⟩]
    exact hVw ⟨t,ht⟩ L
  let D : ℝ := R87BallEstimates.normBound r87_hartree_bounds M
  have hbd (x : H2) (hx : ‖x‖ ≤ M) : ‖r87HartreeRhs x‖ ≤ D :=
    R87BallEstimates.norm_le r87_hartree_bounds M x (by simpa [mem_closedBall,dist_zero_right] using hx)
  have hweakN (t : ℝ) (ht : t ∈ J) :
      ∀ L : H2 →L[ℂ] ℂ,
        Tendsto (fun n => L (r87HartreeRhs (U n t))) atTop
          (𝓝 (L (r87HartreeRhs (v t)))) := by
    apply r178_actual_nonlinear_weak_of_local_uniform M (fun n => U n t) (v t)
      (fun n => hM n t ht) (hvb t ht)
    intro R ε hR hε
    filter_upwards [hF t ht R ε hR hε] with n hn x hx
    rw [hvf t ht x]
    exact hn x hx
  have hvMild := r227_actual_mild_of_weak_interaction a b hab U v hvMeas' D hU
    (fun t ht => ⟨hbd _ (hvb t ht),fun n => hbd _ (hM n t ht)⟩) hvw hweakN
  exact ⟨v,hvMild,fun t ht => ⟨hvb t ht,hvf t ht⟩,hvw⟩

#print axioms r179_actual_mild_limit_of_local_uniform
end HBL.V7.Item50
end

/-! Return the exact interval and strong equation from a family of
compatible physical restrictions. Relative norm estimates survive the
weak limit on the same H² graph. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50

theorem r188_weak_physical_norm_bound (A : H2 →L[ℂ] H2)
    (v : ℕ → H2) (u : H2) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ L : H2 →L[ℂ] ℂ, Tendsto (fun n => L (v n)) atTop (𝓝 (L u)))
    (h : ∀ᶠ n in atTop, ‖A (v n)‖ ≤ B) : ‖A u‖ ≤ B := by
  let q := A u
  let L := (innerSL ℂ q).comp A
  have ht := (continuous_norm.tendsto (L u)).comp (hw L)
  have hb : ∀ᶠ n in atTop, ‖L (v n)‖ ≤ ‖q‖*B := by
    filter_upwards [h] with n hn
    change ‖inner ℂ q (A (v n))‖ ≤ _
    exact (norm_inner_le_norm (𝕜 := ℂ) q _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hu : ‖inner ℂ q q‖ ≤ ‖q‖*B := le_of_tendsto ht hb
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hu
  change ‖q‖ ≤ B
  rcases eq_or_lt_of_le (norm_nonneg q) with hq | hq
  · simpa only [← hq] using hB
  · exact (mul_le_mul_iff_right₀ hq).mp (by simpa only [pow_two,mul_comm] using hu)

theorem r188_weak_relative_laplacian_bound (v : ℕ → H2) (u V : H2) (B : ℝ)
    (hB : 0 ≤ B)
    (hw : ∀ L : H2 →L[ℂ] ℂ, Tendsto (fun n => L (v n)) atTop (𝓝 (L u)))
    (h : ∀ᶠ n in atTop, ‖r76LaplacianL2 (v n-V)‖ ≤ B) :
    ‖r76LaplacianL2 (u-V)‖ ≤ B := by
  apply r188_weak_physical_norm_bound r106LaplacianCLM (fun n => v n-V) (u-V) B hB
  · intro L
    simpa only [map_sub] using (hw L).sub tendsto_const_nhds
  · simpa only [r106_laplacianCLM_eq] using h

private theorem r188_actual_interaction_deriv (J : Set ℝ) (u : ℝ → H2)
    (hu : r172ActualMildOn J u) (t : ℝ) (ht : t ∈ interior J) :
    HasDerivAt (r172FlowInteraction u) (r172InteractionSource u t) t := by
  let f := r172InteractionSource u
  have hc : ContinuousOn f J := r172_interaction_source_cont J u hu.1
  have hn : interior J ∈ 𝓝 t := isOpen_interior.mem_nhds ht
  have hmeas := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_interior
    (fun x hx => hc.continuousAt (mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset))
    t ht
  have hfc : ContinuousAt f t := hc.continuousAt (mem_of_superset hn interior_subset)
  have hD := (intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable f volume t t from IntervalIntegrable.refl)
    hmeas hfc).const_add (r172FlowInteraction u t)
  apply hD.congr_of_eventuallyEq
  filter_upwards [hn] with s hs
  exact hu.2 t (interior_subset ht) s (interior_subset hs)

theorem r188_actual_strong_on_mild_interior (J : Set ℝ) (u : ℝ → H2)
    (hu : r172ActualMildOn J u) (t : ℝ) (ht : t ∈ interior J) :
    HasDerivAt (fun s => r76PhysicalL2 (u s)) (r89TimeDerivative (u t)) t ∧
      Complex.I • r89TimeDerivative (u t) + r76LaplacianL2 (u t) +
        r76PhysicalL2 (r86Hartree (u t)) = 0 := by
  let b := r172FlowInteraction u
  have hFrame (x : ℝ) : r74Free x (b x) = u x :=
    r172_free_interaction_cancel x (u x)
  have hD : HasDerivAt b (r75Interaction r87HartreeRhs t (b t)) t := by
    unfold r75Interaction
    rw [hFrame]
    exact r188_actual_interaction_deriv J u hu t ht
  refine ⟨?_,?_⟩
  · simpa only [hFrame,r89TimeDerivative] using r88_interaction_hartree_deriv b t hD
  · rw [r89TimeDerivative,smul_smul,Complex.I_mul_I,neg_one_smul]
    abel

/-- The same physical limit selects a unique H² value at each time.
Thus arbitrary cofinal compact slabs join to one exact mild solution. -/
theorem r188_join_actual_terminal_slabs (a T : ℝ) (b : ℕ → ℝ)
    (hb : ∀ n, b n < T) (hcover : ∀ t < T, ∃ n, t < b n)
    (F : ℝ → Item14.X → ℂ) (V : ℕ → ℝ → H2)
    (hm : ∀ n, r172ActualMildOn (Icc a (b n)) (V n))
    (hF : ∀ n t, t ∈ Icc a (b n) → ∀ x, r77PhysicalContinuous (V n t) x = F t x) :
    ∃ u : ℝ → H2, r172ActualMildOn (Ico a T) u ∧
      ∀ n t, t ∈ Icc a (b n) → u t = V n t := by
  classical
  have hfind (t : ℝ) (ht : t ∈ Ico a T) : ∃ n, t ∈ Icc a (b n) := by
    obtain ⟨n,hn⟩ := hcover t ht.2
    exact ⟨n,ht.1,hn.le⟩
  let u (t : ℝ) : H2 := if h : t ∈ Ico a T then V (Classical.choose (hfind t h)) t else 0
  have he (n : ℕ) (t : ℝ) (ht : t ∈ Icc a (b n)) : u t = V n t := by
    have ht' : t ∈ Ico a T := ⟨ht.1,ht.2.trans_lt (hb n)⟩
    unfold u
    rw [dite_eq_left ht']
    apply r80_physical_injective
    ext x
    rw [hF _ t (Classical.choose_spec (hfind t ht')) x,hF n t ht x]
  refine ⟨u,⟨?_,?_⟩,he⟩
  · intro t ht
    obtain ⟨n,hn⟩ := hcover t ht.2
    have ht₁ : t ∈ Icc a (b n) := ⟨ht.1,hn.le⟩
    have hsub : Icc a (b n) ∈ 𝓝[Ico a T] t := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)] with x hx hx'
      exact ⟨hx.1,hx'.le⟩
    refine (((hm n).1 t ht₁).mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq
      ?_ (he n t ht₁)
    filter_upwards [hsub] with x hx
    exact he n x hx
  · intro s hs t ht
    obtain ⟨n,hn⟩ := hcover (max s t) (max_lt hs.2 ht.2)
    have hs' : s ∈ Icc a (b n) := ⟨hs.1,(le_max_left _ _).trans hn.le⟩
    have ht' : t ∈ Icc a (b n) := ⟨ht.1,(le_max_right _ _).trans hn.le⟩
    have hI : (∫ x in s..t, r172InteractionSource u x) =
        ∫ x in s..t, r172InteractionSource (V n) x := by
      apply intervalIntegral.integral_congr
      intro x hx
      unfold r172InteractionSource
      rw [he n x (uIcc_subset_Icc hs' ht' hx)]
    rw [hI]
    unfold r172FlowInteraction
    rw [he n s hs',he n t ht']
    exact (hm n).2 s hs' t ht'

#print axioms r188_weak_relative_laplacian_bound
#print axioms r188_actual_strong_on_mild_interior
#print axioms r188_join_actual_terminal_slabs
end HBL.V7.Item50
end

/-! Weak terminal convergence retains the relative Laplacian estimate.
The original coefficient is then read from the same physical model. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item50

theorem r191_actual_relative_rate_of_weak
    (T : ℝ) (U : ℕ → ℝ → H2) (u V : ℝ → H2) (B : ℝ → ℝ)
    (hB : ∀ t < T, 0 ≤ B t)
    (hweak : ∀ t < T, ∀ L : H2 →L[ℂ] ℂ,
      Tendsto (fun n => L (U n t)) atTop (𝓝 (L (u t))))
    (hrel : ∀ t < T, ∀ᶠ n in atTop, ‖r76LaplacianL2 (U n t-V t)‖ ≤ B t)
    (herr : Tendsto (fun t => (T-t)^2*B t) (𝓝[<] T) (𝓝 0))
    (hV : Tendsto (fun t => (T-t)^2*‖r76LaplacianL2 (V t)‖)
      (𝓝[<] T) (𝓝 (3*Real.sqrt 5*Real.pi/8))) :
    Tendsto (fun t => (T-t)^2*‖r76LaplacianL2 (u t)‖)
      (𝓝[<] T) (𝓝 (3*Real.sqrt 5*Real.pi/8)) := by
  let f (t : ℝ) := (T-t)^2*‖r76LaplacianL2 (u t)‖
  let g (t : ℝ) := (T-t)^2*‖r76LaplacianL2 (V t)‖
  have hdist : ∀ᶠ t in 𝓝[<] T, dist (f t) (g t) ≤ (T-t)^2*B t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := r188_weak_relative_laplacian_bound (fun n => U n t) (u t) (V t) (B t)
      (hB t ht) (hweak t ht) (hrel t ht)
    change ‖r106LaplacianCLM (u t-V t)‖ ≤ B t at h
    rw [map_sub,r106_laplacianCLM_eq,r106_laplacianCLM_eq] at h
    change |(T-t)^2*‖r76LaplacianL2 (u t)‖-(T-t)^2*‖r76LaplacianL2 (V t)‖| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (T-t))]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans h) (sq_nonneg _)
  have hz : Tendsto (fun t => dist (f t) (g t)) (𝓝[<] T) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hdist herr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hz (ε/2) (by positivity),
    Metric.tendsto_nhds.mp hV (ε/2) (by positivity)] with t hδ hG
  have hδ' : dist (f t) (g t) < ε/2 := by
    change dist (dist (f t) (g t)) 0 < ε/2 at hδ
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] at hδ
  exact (dist_triangle (f t) (g t) _).trans_lt (by linarith)

theorem r191_actual_fixed_rate_forces_blowup (T : ℝ) (u : ℝ → H2)
    (hL : Tendsto (fun t => (T-t)^2*‖r76LaplacianL2 (u t)‖)
      (𝓝[<] T) (𝓝 (3*Real.sqrt 5*Real.pi/8))) :
    ¬ ContinuousWithinAt u (Iic T) T := by
  intro h
  have hA : ContinuousOn (fun v : H2 => ‖r76LaplacianL2 v‖) univ := by
    change ContinuousOn (fun v : H2 => ‖r106LaplacianCLM v‖) univ
    exact r106LaplacianCLM.continuous.norm.continuousOn
  have hU := (hA (u T) (mem_univ _)).comp h (fun _ _ => mem_univ _)
  have hsmall : Tendsto (fun t => (T-t)^2*‖r76LaplacianL2 (u t)‖)
      (𝓝[<] T) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => (T-t)^2) (𝓝[<] T) (𝓝 ((T-T)^2)) :=
      ((continuous_const.sub continuous_id).pow 2).continuousAt.continuousWithinAt
    have h₁ := hU.mono (Iio_subset_Iic_self : Iio T ⊆ Iic T)
    simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,Function.comp_apply] using h₀.mul h₁
  have he := tendsto_nhds_unique hL hsmall
  exact (by positivity : 0 < 3*Real.sqrt 5*Real.pi/8).ne' he

#print axioms r191_actual_relative_rate_of_weak
#print axioms r191_actual_fixed_rate_forces_blowup
end HBL.V7.Item50
end

/-! Solve the cutoff Hartree equation on the entire prescribed finite
terminal segment. Inside the chosen physical H² ball the same paths solve
the original equation, including the backward interval from terminal data. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal Topology
namespace HBL.V7.Item50

private def r200Cutoff (R : ℝ≥0) (v : H2) : ℝ :=
  max 0 (min 1 ((R:ℝ)+1-‖v‖))

private theorem r200_cutoff_lip (R : ℝ≥0) : LipschitzWith 1 (r200Cutoff R) := by
  have h : LipschitzWith 1 (fun v : H2 => (R:ℝ)+1-‖v‖) := by
    refine LipschitzWith.of_dist_le_mul (fun v w => ?_)
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm,
      show (R:ℝ)+1-‖v‖-((R:ℝ)+1-‖w‖)= -(‖v‖-‖w‖) by ring,abs_neg]
    exact abs_norm_sub_norm_le v w
  exact (h.const_min 1).const_max 0

private theorem r200_cutoff_bounds (R : ℝ≥0) (v : H2) :
    0 ≤ r200Cutoff R v ∧ r200Cutoff R v ≤ 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem r200_cutoff_eq_one (R : ℝ≥0) (v : H2) (hv : ‖v‖ ≤ R) :
    r200Cutoff R v = 1 := by
  rw [r200Cutoff,min_eq_left (by linarith),max_eq_right (by norm_num)]

private theorem r200_cutoff_eq_zero (R : ℝ≥0) (v : H2) (hv : (R:ℝ)+1 ≤ ‖v‖) :
    r200Cutoff R v = 0 := by
  rw [r200Cutoff,min_eq_right (by linarith),max_eq_left (by linarith)]

def r200CutHartree (R : ℝ≥0) (v : H2) : H2 := r200Cutoff R v • r87HartreeRhs v

private theorem r200_cutHartree_eq (R : ℝ≥0) (v : H2) (hv : ‖v‖ ≤ R) :
    r200CutHartree R v = r87HartreeRhs v := by
  rw [r200CutHartree,r200_cutoff_eq_one R v hv,one_smul]

private theorem r200_cutHartree_bounds (R : ℝ≥0) :
    ∃ L K : ℝ≥0, (∀ v, ‖r200CutHartree R v‖ ≤ L) ∧
      LipschitzWith K (r200CutHartree R) := by
  let A : ℝ≥0 := R+1
  let L := R87BallEstimates.normBound r87_hartree_bounds A
  let K := R87BallEstimates.lipBound r87_hartree_bounds A
  have hL (v : H2) (hv : ‖v‖ ≤ A) : ‖r87HartreeRhs v‖ ≤ L :=
    R87BallEstimates.norm_le r87_hartree_bounds A v (by simpa using hv)
  have hK (v w : H2) (hv : ‖v‖ ≤ A) (hw : ‖w‖ ≤ A) :
      ‖r87HartreeRhs v-r87HartreeRhs w‖ ≤ (K:ℝ)*‖v-w‖ := by
    have h := (R87BallEstimates.lipschitzOn r87_hartree_bounds A).dist_le_mul
      v (show v ∈ closedBall (0:H2) A by simpa using hv)
      w (show w ∈ closedBall (0:H2) A by simpa using hw)
    simpa only [dist_eq_norm] using h
  have hzero (v : H2) (hv : ¬ ‖v‖ ≤ A) : r200Cutoff R v = 0 :=
    r200_cutoff_eq_zero R v (by exact_mod_cast (lt_of_not_ge hv).le)
  have hchi (v : H2) : ‖r200Cutoff R v‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (r200_cutoff_bounds R v).1]
    exact (r200_cutoff_bounds R v).2
  have hdiff (v w : H2) : ‖r200Cutoff R v-r200Cutoff R w‖ ≤ ‖v-w‖ := by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using (r200_cutoff_lip R).dist_le_mul v w
  refine ⟨L,L+K,?_,LipschitzWith.of_dist_le_mul ?_⟩
  · intro v
    by_cases hv : ‖v‖ ≤ A
    · rw [r200CutHartree,norm_smul]
      exact (mul_le_mul (hchi v) (hL v hv) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [r200CutHartree,hzero v hv,zero_smul,norm_zero]
      exact L.coe_nonneg
  · intro v w
    have hb (x y : H2) (hx : ‖x‖ ≤ A) :
        ‖r200CutHartree R x-r200CutHartree R y‖ ≤ ((L+K:ℝ≥0):ℝ)*‖x-y‖ := by
      let N := r87HartreeRhs
      let χ := r200Cutoff R
      have he : r200CutHartree R x-r200CutHartree R y =
          (χ x-χ y) • N x+χ y • (N x-N y) := by
        simp only [r200CutHartree,χ,N,sub_smul,smul_sub]
        abel
      have h₁ : ‖(χ x-χ y) • N x‖ ≤ (L:ℝ)*‖x-y‖ := by
        rw [norm_smul,mul_comm (L:ℝ)]
        exact mul_le_mul (hdiff x y) (hL x hx) (norm_nonneg _) (norm_nonneg _)
      have h₂ : ‖χ y • (N x-N y)‖ ≤ (K:ℝ)*‖x-y‖ := by
        by_cases hy : ‖y‖ ≤ A
        · rw [norm_smul]
          exact (mul_le_mul (hchi y) (hK x y hx hy) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [show χ y = 0 from hzero y hy,zero_smul,norm_zero]
          positivity
      rw [he,NNReal.coe_add,add_mul]
      exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
    rw [dist_eq_norm,dist_eq_norm]
    by_cases hv : ‖v‖ ≤ A
    · exact hb v w hv
    by_cases hw : ‖w‖ ≤ A
    · simpa only [norm_sub_rev] using hb w v hw
    · simp only [r200CutHartree,hzero v hv,hzero w hw,zero_smul,sub_self,norm_zero]
      positivity

theorem r200_actual_finite_terminal_family (R M : ℝ≥0) (d : ℝ) (hd : 0 < d) :
    ∃ U : H2 × ℝ → H2, ContinuousOn U (closedBall (0:H2) M ×ˢ Icc (-d) d) ∧
      ∀ v ∈ closedBall (0:H2) M, U (v,0) = v ∧
        ∀ e ∈ Icc 0 d, (∀ t ∈ Icc (-e) 0, ‖U (v,t)‖ ≤ R) →
          r172ActualMildOn (Icc (-e) 0) (fun t => U (v,t)) := by
  obtain ⟨L,K,hL,hK⟩ := r200_cutHartree_bounds R
  let A : ℝ≥0 := M+L*⟨d,hd.le⟩
  have hsize : (L:ℝ)*d ≤ (A:ℝ)-(M:ℝ) := by
    change (L:ℝ)*d ≤ (M:ℝ)+(L:ℝ)*d-M
    linarith
  obtain ⟨U,hUc,hU⟩ := r93_local_duhamel_family (r200CutHartree R) hK.continuous
    A M L K d hd hsize hK.lipschitzOnWith (fun v _ => hL v)
  refine ⟨U,hUc,fun v hv => ⟨(hU v hv).1,?_⟩⟩
  intro e he hsmall
  let J := Icc (-e) (0:ℝ)
  let u : ℝ → H2 := fun t => U (v,t)
  have hj : J ⊆ Icc (-d) d := fun t ht =>
    ⟨(neg_le_neg he.2).trans ht.1,ht.2.trans hd.le⟩
  have hcont : ContinuousOn u J := hUc.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hv,hj ht⟩)
  have h0 : (0:ℝ) ∈ J := ⟨neg_nonpos.mpr he.1,le_rfl⟩
  apply r172_mild_from_physical_anchor J u (convex_Icc _ _) hcont 0 h0
  intro t ht
  change U (v,t) = r74Free (t-0) (U (v,0))+
    ∫ s in (0:ℝ)..t, r74Free (t-s) (r87HartreeRhs (U (v,s)))
  rw [sub_zero,(hU v hv).1,(hU v hv).2 t (hj ht)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  change r74Free (t-s) (r200CutHartree R (U (v,s))) = r74Free (t-s) (r87HartreeRhs (U (v,s)))
  rw [r200_cutHartree_eq R _ (hsmall s (uIcc_subset_Icc h0 ht hs))]

#print axioms r200_actual_finite_terminal_family
end HBL.V7.Item50
end

/-! A single subsequence of the actual physical trajectories converges
locally uniformly on all cofinal compact time slabs and spatial balls. -/
noncomputable section
open Set Filter Metric
open scoped Topology BoundedContinuousFunction
namespace HBL.V7.Item50

set_option maxHeartbeats 2500000 in
theorem r202_actual_terminal_local_uniform (a T : ℝ) (b : ℕ → ℝ)
    (hb : ∀ m, b m < T) (hmono : Monotone b)
    (hcover : ∀ t < T, ∃ m, t < b m) (U : ℕ → ℝ → H2)
    (M L : ℕ → ℝ) (hM₀ : ∀ m, 0 ≤ M m) (hL₀ : ∀ m, 0 ≤ L m)
    (hM : ∀ m n, m ≤ n → ∀ t ∈ Icc a (b m), ‖U n t‖ ≤ M m)
    (hL : ∀ m n, m ≤ n → ∀ t ∈ Icc a (b m), ∀ s ∈ Icc a (b m),
      ‖r76PhysicalL2 (U n t)-r76PhysicalL2 (U n s)‖ ≤ L m*dist t s) :
    ∃ (k : ℕ → ℕ) (F : ℝ → Item14.X → ℂ), StrictMono k ∧
      ∀ m R ε, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a (b m),
        ∀ x ∈ closedBall (0:Item14.X) R, ‖r77PhysicalContinuous (U (k n) t) x-F t x‖ < ε := by
  classical
  let J (m : ℕ) := Icc a (b m)
  let K (m : ℕ) := closedBall (0:Item14.X) ((m:ℝ)+1)
  have hJ (m : ℕ) : IsCompact (J m) := isCompact_Icc
  have hK (m : ℕ) : IsCompact (K m) := isCompact_closedBall _ _
  let hCJ (m : ℕ) : CompactSpace (J m) := isCompact_iff_compactSpace.mp (hJ m)
  have he (m : ℕ) : ∃ f : ℕ → (J m × K m) →ᵇ ℂ,
      (∀ n (p : J m × K m), f n p = r77PhysicalContinuous (U (max m n) p.1) p.2) ∧
        IsCompact (closure (range f)) :=
    r123_actual_cylinder_family_compact (J := ↥(J m)) (K m) (hK m) (fun n t => U (max m n) t)
      (M m) (L m) (hM₀ m) (hL₀ m)
      (fun n t => hM m (max m n) (le_max_left _ _) t t.property)
      (fun n t s => hL m (max m n) (le_max_left _ _) t t.property s s.property)
  choose g hg hgc using he
  obtain ⟨k,f,hk,hf⟩ := r177_countable_compact_restrictions g hgc
  have hlimit (m : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ p : J m × K m,
      ‖r77PhysicalContinuous (U (k n) p.1) p.2-f m p‖ < ε := by
    filter_upwards [Metric.tendsto_nhds.mp (hf m) ε hε,
      hk.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn hm p
    rw [← max_eq_right hm,← hg m (k n) p]
    rw [← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := g m (k n)) (g := f m) p).trans_lt hn
  have hpoint (m : ℕ) (p : J m × K m) :
      Tendsto (fun n => r77PhysicalContinuous (U (k n) p.1) p.2) atTop (𝓝 (f m p)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlimit m ε hε] with n hn
    simpa only [dist_eq_norm] using hn p
  have hfind (t : ℝ) (ht : t ∈ Ico a T) (x : Item14.X) : ∃ m, t ∈ J m ∧ x ∈ K m := by
    obtain ⟨j,hj⟩ := hcover t ht.2
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    let m := max j n
    have hnm : (n:ℝ) ≤ m := by exact_mod_cast (le_max_right j n)
    refine ⟨m,⟨ht.1,hj.le.trans (hmono (le_max_left j n))⟩,?_⟩
    change dist x 0 ≤ (m:ℝ)+1
    rw [dist_zero_right]
    linarith
  let F (t : ℝ) (x : Item14.X) : ℂ := if ht : t ∈ Ico a T then
    f (Classical.choose (hfind t ht x))
      (⟨t,(Classical.choose_spec (hfind t ht x)).1⟩,⟨x,(Classical.choose_spec (hfind t ht x)).2⟩)
    else 0
  have hF (m : ℕ) (t : ℝ) (ht : t ∈ J m) (x : Item14.X) (hx : x ∈ K m) :
      F t x = f m (⟨t,ht⟩,⟨x,hx⟩) := by
    have ht' : t ∈ Ico a T := ⟨ht.1,ht.2.trans_lt (hb m)⟩
    unfold F
    rw [dite_eq_left ht']
    let q := Classical.choose (hfind t ht' x)
    have hq := Classical.choose_spec (hfind t ht' x)
    exact tendsto_nhds_unique (hpoint q (⟨t,hq.1⟩,⟨x,hq.2⟩)) (hpoint m (⟨t,ht⟩,⟨x,hx⟩))
  refine ⟨k,F,hk,fun m R ε hε => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt R
  let j := max m n
  have hjm : m ≤ j := le_max_left _ _
  have hjn : (n:ℝ) ≤ j := by exact_mod_cast (le_max_right m n)
  have hR : R ≤ (j:ℝ)+1 := by linarith
  filter_upwards [hlimit j ε hε] with l hl t ht x hx
  have ht' : t ∈ J j := ⟨ht.1,ht.2.trans (hmono hjm)⟩
  have hx' : x ∈ K j := closedBall_subset_closedBall hR hx
  rw [hF j t ht' x hx']
  exact hl (⟨t,ht'⟩,⟨x,hx'⟩)

#print axioms r202_actual_terminal_local_uniform
end HBL.V7.Item50
end

/-! Uniformly bounded exact finite terminal trajectories have a single
genuine mild limit on cofinal time slabs. Its radial symmetry and weak
convergence in the physical H² graph are obtained along the same subsequence. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace HBL.V7.Item50

private theorem r203_actual_mild_time_bound (M : ℝ≥0) :
    ∃ L ≥ (0:ℝ), ∀ a b, a ≤ b → ∀ u : ℝ → H2,
      r172ActualMildOn (Icc a b) u → (∀ t ∈ Icc a b, ‖u t‖ ≤ M) →
      ∀ t ∈ Icc a b, ∀ s ∈ Icc a b,
        ‖r76PhysicalL2 (u t)-r76PhysicalL2 (u s)‖ ≤ L*dist t s := by
  let C := R87BallEstimates.normBound r87_hartree_bounds M
  let L : ℝ := ‖r106LaplacianCLM‖*M+‖r86PhysicalL2CLM‖*C
  refine ⟨L,by dsimp only [L]; positivity,?_⟩
  intro a b hab u hu hB t ht s hs
  obtain ⟨d,hd,hcont⟩ := r174_actual_uniform_closed_continuation M
  obtain ⟨w,hw,he⟩ := hcont a b hab u hu (hB a ⟨le_rfl,hab⟩) (hB b ⟨hab,le_rfl⟩)
  have hD (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun y => r76PhysicalL2 (u y)) (r89TimeDerivative (u x)) (Icc a b) x := by
    have hx' : x ∈ interior (Icc (a-d) (b+d)) := by
      rw [interior_Icc]
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have h := (r188_actual_strong_on_mild_interior _ w hw x hx').1.hasDerivWithinAt (s := Icc a b)
    rw [he x hx] at h
    exact h.congr (fun y hy => congrArg r76PhysicalL2 (he y hy).symm)
      (congrArg r76PhysicalL2 (he x hx).symm)
  have hNorm (x : ℝ) (hx : x ∈ Icc a b) : ‖r89TimeDerivative (u x)‖ ≤ L := by
    have hR := R87BallEstimates.norm_le r87_hartree_bounds M (u x)
      (show u x ∈ closedBall (0:H2) M by simpa using hB x hx)
    have hP : r89TimeDerivative (u x) = Complex.I • r106LaplacianCLM (u x)+
        r86PhysicalL2CLM (r87HartreeRhs (u x)) := by
      simp only [r89TimeDerivative,smul_add,r106_laplacianCLM_eq,
        ← r86_physicalL2CLM_eq,r87HartreeRhs,map_smul]
    rw [hP]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Complex.norm_I,one_mul]
      exact (r106LaplacianCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _))
    · exact (r86PhysicalL2CLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
  rw [dist_eq_norm]
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hD hNorm hs ht

set_option maxHeartbeats 2500000 in
theorem r203_actual_terminal_mild_limit (a T : ℝ) (b : ℕ → ℝ)
    (hab : ∀ m, a ≤ b m) (hb : ∀ m, b m < T) (hmono : Monotone b)
    (hcover : ∀ t < T, ∃ m, t < b m) (U : ℕ → ℝ → H2) (M : ℕ → ℝ≥0)
    (hU : ∀ n, r172ActualMildOn (Icc a (b n)) (U n))
    (hR : ∀ n t, t ∈ Icc a (b n) → r91IsRadial (U n t))
    (hM : ∀ m n, m ≤ n → ∀ t ∈ Icc a (b m), ‖U n t‖ ≤ M m) :
    ∃ (k : ℕ → ℕ) (u : ℝ → H2), StrictMono k ∧ r172ActualMildOn (Ico a T) u ∧
      (∀ t ∈ Ico a T, r91IsRadial (u t)) ∧
      ∀ t ∈ Ico a T, ∀ A : H2 →L[ℂ] ℂ,
        Tendsto (fun n => A (U (k n) t)) atTop (𝓝 (A (u t))) := by
  classical
  have happ (m n : ℕ) (hmn : m ≤ n) : r172ActualMildOn (Icc a (b m)) (U n) :=
    r173_mild_mono (hU n) (Icc_subset_Icc_right (hmono hmn))
  choose L hL₀ hL using (fun m => r203_actual_mild_time_bound (M m))
  obtain ⟨k,F,hk,hF⟩ := r202_actual_terminal_local_uniform a T b hb hmono hcover U
    (fun m => (M m:ℝ)) L (fun m => (M m).coe_nonneg) hL₀ hM
    (fun m n hmn => hL m a (b m) (hab m) (U n) (happ m n hmn) (hM m n hmn))
  have hindex (m n : ℕ) : m ≤ k (max m n) := (le_max_left m n).trans (hk.id_le (max m n))
  have hslabs (m : ℕ) : ∃ v : ℝ → H2, r172ActualMildOn (Icc a (b m)) v ∧
      (∀ t ∈ Icc a (b m), ‖v t‖ ≤ M m ∧ ∀ x, r77PhysicalContinuous (v t) x = F t x) ∧
        ∀ t ∈ Icc a (b m), ∀ A : H2 →L[ℂ] ℂ,
          Tendsto (fun n => A (U (k (max m n)) t)) atTop (𝓝 (A (v t))) := by
    apply r179_actual_mild_limit_of_local_uniform a (b m) (hab m) _ F (M m)
      (fun n => happ m (k (max m n)) (hindex m n))
      (fun n => hM m (k (max m n)) (hindex m n))
    intro t ht R ε _ hε
    filter_upwards [hF m R ε hε,eventually_ge_atTop m] with n hn hmn x hx
    rw [max_eq_right hmn]
    exact (hn t ht x hx).le
  choose v hv hvF hvW using hslabs
  obtain ⟨u,hu,he⟩ := r188_join_actual_terminal_slabs a T b hb hcover F v hv
    (fun m t ht => (hvF m t ht).2)
  have hfind (t : ℝ) (ht : t ∈ Ico a T) : ∃ m, t ∈ Icc a (b m) := by
    obtain ⟨m,hm⟩ := hcover t ht.2
    exact ⟨m,ht.1,hm.le⟩
  refine ⟨k,u,hk,hu,?_,?_⟩
  · intro t ht Q x
    obtain ⟨m,hm⟩ := hfind t ht
    rw [he m t hm,(hvF m t hm).2 (Q x),(hvF m t hm).2 x]
    let R := max ‖Q x‖ ‖x‖+1
    have hQ : Q x ∈ closedBall (0:Item14.X) R := by
      rw [mem_closedBall,dist_zero_right]
      exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hx : x ∈ closedBall (0:Item14.X) R := by
      rw [mem_closedBall,dist_zero_right]
      exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hlim (z : Item14.X) (hz : z ∈ closedBall (0:Item14.X) R) :
        Tendsto (fun n => r77PhysicalContinuous (U (k n) t) z) atTop (𝓝 (F t z)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hF m R ε hε] with n hn
      rw [dist_eq_norm]
      exact hn t hm z hz
    refine tendsto_nhds_unique ((hlim (Q x) hQ).congr' ?_) (hlim x hx)
    filter_upwards [hk.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn
    exact hR (k n) t ⟨hm.1,hm.2.trans (hmono hn)⟩ Q x
  · intro t ht A
    obtain ⟨m,hm⟩ := hfind t ht
    rw [he m t hm]
    apply (hvW m t hm A).congr'
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [max_eq_right hn]

#print axioms r203_actual_terminal_mild_limit
end HBL.V7.Item50
end

/-! Return the physical strong solution, uniform critical norm and exact
rate from the same convergent family of exact finite terminal orbits. -/
noncomputable section
open Set Filter MeasureTheory Metric FourierTransform
open scoped Topology NNReal RealInnerProductSpace ENNReal
namespace HBL.V7.Item50

private def r205Direction (d : Item14.X) : H2 →L[ℂ] H2 :=
  (fourierInvCLM ℂ H2).comp
    ((ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure Item14.X) ∞ 2 2
      ((r104_directionalWeight_top d).toLp (r104DirectionalWeight d)))

private theorem r205_direction_eq (d : Item14.X) (v : H2) :
    r205Direction d v = r104DirectionalL2 d v := rfl

private theorem r205_gradient_weak_bound (v : ℕ → H2) (u : H2) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ L : H2 →L[ℂ] ℂ, Tendsto (fun n => L (v n)) atTop (𝓝 (L u)))
    (h : ∀ᶠ n in atTop, r104GradientNorm (v n) ≤ B) :
    r104GradientNorm u ≤ Real.sqrt ((Module.finrank ℝ Item14.X : ℝ)*B^2) := by
  let e := stdOrthonormalBasis ℝ Item14.X
  have hD (i : Fin (Module.finrank ℝ Item14.X)) : ‖r104DirectionalL2 (e i) u‖ ≤ B := by
    rw [← r205_direction_eq]
    apply r188_weak_physical_norm_bound (r205Direction (e i)) v u B hB hw
    filter_upwards [h] with n hn
    rw [r205_direction_eq]
    refine le_trans ?_ hn
    unfold r104GradientNorm
    have hsum : 0 ≤ ∑ j, ‖r104DirectionalL2 (e j) (v n)‖^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hle : ‖r104DirectionalL2 (e i) (v n)‖^2 ≤ ∑ j, ‖r104DirectionalL2 (e j) (v n)‖^2 :=
      Finset.single_le_sum (f := fun j => ‖r104DirectionalL2 (e j) (v n)‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact (le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) (by
      rw [Real.sq_sqrt hsum]; exact hle))
  unfold r104GradientNorm
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin (Module.finrank ℝ Item14.X), B^2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hD i) 2)
    _ = _ := by simp

private theorem r205_actual_strong_to_initial_endpoint (T : ℝ) (u : ℝ → H2)
    (hu : r172ActualMildOn (Ico 0 T) u) (t : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => r76PhysicalL2 (u s)) (r89TimeDerivative (u t)) (Ico 0 T) t ∧
      Complex.I • r89TimeDerivative (u t) + r76LaplacianL2 (u t) +
        r76PhysicalL2 (r86Hartree (u t)) = 0 := by
  let b := (t+T)/2
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hb : 0 ≤ b := ht.1.trans htb.le
  have hsub : Icc 0 b ⊆ Ico 0 T := fun _ hx => ⟨hx.1,hx.2.trans_lt hbT⟩
  let M : ℝ≥0 := ‖u 0‖₊+‖u b‖₊
  obtain ⟨d,hd,hcont⟩ := r174_actual_uniform_closed_continuation M
  have hM₀ : ‖u 0‖ ≤ M := by
    simpa only [M,NNReal.coe_add,coe_nnnorm] using
      (le_add_of_nonneg_right (norm_nonneg (u b)) : ‖u 0‖ ≤ ‖u 0‖+‖u b‖)
  have hMb : ‖u b‖ ≤ M := by
    simpa only [M,NNReal.coe_add,coe_nnnorm] using
      (le_add_of_nonneg_left (norm_nonneg (u 0)) : ‖u b‖ ≤ ‖u 0‖+‖u b‖)
  obtain ⟨w,hw,he⟩ := hcont 0 b hb u (r173_mild_mono hu hsub) hM₀ hMb
  have ht' : t ∈ Icc 0 b := ⟨ht.1,htb.le⟩
  have hti : t ∈ interior (Icc (0-d) (b+d)) := by
    rw [interior_Icc]
    exact ⟨by linarith [ht.1],by linarith⟩
  have h := r188_actual_strong_on_mild_interior _ w hw t hti
  have hnear : Icc 0 b ∈ 𝓝[Ico 0 T] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)] with s hs hs'
    exact ⟨hs.1,hs'.le⟩
  refine ⟨?_,by simpa only [he t ht'] using h.2⟩
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ hnear
  have hD := h.1.hasDerivWithinAt (s := Icc 0 b)
  rw [he t ht'] at hD
  exact hD.congr (fun s hs => congrArg r76PhysicalL2 (he s hs).symm)
    (congrArg r76PhysicalL2 (he t ht').symm)

/-- The exact physical conclusion. The time derivative is the actual
strong L² velocity of the Fourier realization. -/
def r205ActualPrescribedBlowup : Prop :=
  ∃ (T : ℝ) (u : ℝ → H2), 0 < T ∧ r172ActualMildOn (Ico 0 T) u ∧
    (∀ t ∈ Ico 0 T, r91IsRadial (u t)) ∧
    ContinuousOn (fun t => r89TimeDerivative (u t)) (Ico 0 T) ∧
    (∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s => r76PhysicalL2 (u s)) (r89TimeDerivative (u t)) (Ico 0 T) t ∧
      Complex.I • r89TimeDerivative (u t) + r76LaplacianL2 (u t) +
        r76PhysicalL2 (r86Hartree (u t)) = 0) ∧
    (∃ C : ℝ, ∀ t ∈ Ico 0 T, r104GradientNorm (u t) ≤ C) ∧
    Tendsto (fun t => (T-t)^2*‖r76LaplacianL2 (u t)‖) (𝓝[<] T)
      (𝓝 (3*Real.sqrt 5*Real.pi/8))

set_option maxHeartbeats 2400000 in
theorem r205_return_prescribed_rate_from_exact_terminal_orbits (T : ℝ) (hT : 0 < T)
    (b : ℕ → ℝ) (hb₀ : ∀ n, 0 ≤ b n) (hbT : ∀ n, b n < T) (hmono : Monotone b)
    (hcover : ∀ t < T, ∃ m, t < b m) (U : ℕ → ℝ → H2) (M : ℕ → ℝ≥0)
    (hU : ∀ n, r172ActualMildOn (Icc 0 (b n)) (U n))
    (hR : ∀ n t, t ∈ Icc 0 (b n) → r91IsRadial (U n t))
    (hM : ∀ m n, m ≤ n → ∀ t ∈ Icc 0 (b m), ‖U n t‖ ≤ M m)
    (V : ℝ → H2) (B : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ t ∈ Ico 0 T, 0 ≤ B t)
    (hG : ∀ t ∈ Ico 0 T, ∀ᶠ n in atTop, r104GradientNorm (U n t) ≤ C)
    (hRel : ∀ t ∈ Ico 0 T, ∀ᶠ n in atTop, ‖r76LaplacianL2 (U n t-V t)‖ ≤ B t)
    (herr : Tendsto (fun t => (T-t)^2*B t) (𝓝[<] T) (𝓝 0))
    (hV : Tendsto (fun t => (T-t)^2*‖r76LaplacianL2 (V t)‖) (𝓝[<] T)
      (𝓝 (3*Real.sqrt 5*Real.pi/8))) : r205ActualPrescribedBlowup := by
  obtain ⟨k,u,hk,hu,hRad,hW⟩ := r203_actual_terminal_mild_limit 0 T b hb₀ hbT hmono hcover U M hU hR hM
  refine ⟨T,u,hT,hu,hRad,r89_timeDerivative_continuous.comp_continuousOn hu.1,
    r205_actual_strong_to_initial_endpoint T u hu,
    ⟨Real.sqrt ((Module.finrank ℝ Item14.X : ℝ)*C^2),fun t ht => ?_⟩,?_⟩
  · exact r205_gradient_weak_bound (fun n => U (k n) t) (u t) C hC (hW t ht)
      (hk.tendsto_atTop.eventually (hG t ht))
  · classical
    let extend (v : ℝ → H2) (t : ℝ) : H2 := if 0 ≤ t then v t else 0
    let B' (t : ℝ) : ℝ := if 0 ≤ t then B t else 0
    have hzero : ∀ᶠ t in 𝓝[<] T, 0 ≤ t := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)] with t ht
      exact (show 0 < t from ht).le
    have hbe (t : ℝ) (ht : t < T) : 0 ≤ B' t := by
      by_cases h₀ : 0 ≤ t
      · simpa only [B',h₀,ite_true] using hB t ⟨h₀,ht⟩
      · simp only [B',h₀,ite_false,le_refl]
    have hwe (t : ℝ) (ht : t < T) (A : H2 →L[ℂ] ℂ) :
        Tendsto (fun n => A (extend (U (k n)) t)) atTop (𝓝 (A (extend u t))) := by
      by_cases h₀ : 0 ≤ t
      · simpa only [extend,h₀,ite_true] using hW t ⟨h₀,ht⟩ A
      · simpa only [extend,h₀,ite_false] using (tendsto_const_nhds (x := A 0))
    have hre (t : ℝ) (ht : t < T) : ∀ᶠ n in atTop,
        ‖r76LaplacianL2 (extend (U (k n)) t-extend V t)‖ ≤ B' t := by
      by_cases h₀ : 0 ≤ t
      · simpa only [extend,B',h₀,ite_true] using hk.tendsto_atTop.eventually (hRel t ⟨h₀,ht⟩)
      · simp only [extend,B',h₀,ite_false,sub_self,← r106_laplacianCLM_eq,map_zero,norm_zero,le_refl,
          eventually_true]
    have hE : Tendsto (fun t => (T-t)^2*B' t) (𝓝[<] T) (𝓝 0) := herr.congr' (by
      filter_upwards [hzero] with t ht
      simp only [B',ht,ite_true])
    have hVE : Tendsto (fun t => (T-t)^2*‖r76LaplacianL2 (extend V t)‖) (𝓝[<] T)
        (𝓝 (3*Real.sqrt 5*Real.pi/8)) := hV.congr' (by
      filter_upwards [hzero] with t ht
      simp only [extend,ht,ite_true])
    refine (r191_actual_relative_rate_of_weak T (fun n => extend (U (k n))) (extend u) (extend V)
      B' hbe hwe hre hE hVE).congr' ?_
    filter_upwards [hzero] with t ht
    simp only [extend,ht,ite_true]

#print axioms r205_return_prescribed_rate_from_exact_terminal_orbits
end HBL.V7.Item50
end

/-! Recover a bounded Bessel coordinate on each preterminal slab from
conserved physical mass and the relative Laplacian bound of the exact orbit. -/
noncomputable section
open Set Filter MeasureTheory Metric FourierTransform
open scoped Topology NNReal RealInnerProductSpace ENNReal
namespace HBL.V7.Item50

private def r212BesselConst : ℝ := (4*Real.pi^2)⁻¹

private theorem r212_bessel_symbol (x : Item14.X) :
    r76BesselWeight x-(r212BesselConst:ℂ)*r76LaplacianWeight x = 1 := by
  have hx : 0 < 1+‖x‖^2 := by positivity
  unfold r76LaplacianWeight r74Frequency r76BesselWeight r212BesselConst
  rw [show (-2:ℝ)/2 = -1 by norm_num,Real.rpow_neg hx.le,Real.rpow_one]
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_one]
  congr 1
  field_simp [hx.ne',Real.pi_ne_zero]
  ring

theorem r212_actual_H2_norm_from_mass_laplacian (v : H2) :
    ‖v‖ ≤ ‖r76PhysicalL2 v‖+r212BesselConst*‖r76LaplacianL2 v‖ := by
  let a := r76_besselWeight_top.toLp r76BesselWeight
  let b := r76_laplacianWeight_top.toLp r76LaplacianWeight
  let c : ℂ := r212BesselConst
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  have hv : v = (a • v : H2)-c • (b • v : H2) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (a • v : H2) (c • (b • v : H2)),Lp.coeFn_smul c (b • v : H2),
      r134_frequency_multiplier_ae r76_besselWeight_top v,
      r134_frequency_multiplier_ae r76_laplacianWeight_top v] with x hab hc ha hb
    rw [hab,Pi.sub_apply,hc,Pi.smul_apply,smul_eq_mul,ha,hb,← mul_assoc,← sub_mul]
    rw [show c = (r212BesselConst:ℂ) from rfl,r212_bessel_symbol,one_mul]
  have hphys : F.symm v = r76PhysicalL2 v-c • r76LaplacianL2 v := by
    change F.symm v = F.symm (a • v : H2)-c • F.symm (b • v : H2)
    rw [← F.symm.map_smul,← F.symm.map_sub,← hv]
  have hn : ‖c‖ = r212BesselConst := by
    change ‖(r212BesselConst:ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_of_nonneg (by unfold r212BesselConst; positivity)]
  calc
    ‖v‖ = ‖F.symm v‖ := (F.symm.norm_map v).symm
    _ ≤ _ := by
      rw [hphys,← hn,← norm_smul]
      exact norm_sub_le _ _

theorem r212_actual_mass_on_closed_mild_slab (a b : ℝ) (u : ℝ → H2)
    (hu : r172ActualMildOn (Icc a b) u) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖r76PhysicalL2 (u t)‖ = ‖r76PhysicalL2 (u b)‖ := by
  by_cases he : t = b
  · rw [he]
  have htb := lt_of_le_of_ne ht.2 he
  let M (s : ℝ) := ‖r76PhysicalL2 (u s)‖^2
  have hc : ContinuousOn M (Icc t b) := by
    change ContinuousOn (fun s => ‖r86PhysicalL2CLM (u s)‖^2) (Icc t b)
    exact ((r86PhysicalL2CLM.continuous.comp_continuousOn hu.1).norm.pow 2).mono
      (Icc_subset_Icc_left ht.1)
  have hd (s : ℝ) (hs : s ∈ Ioo t b) : HasDerivAt M 0 s := by
    have hs' : s ∈ interior (Icc a b) := by
      rw [interior_Icc]
      exact ⟨ht.1.trans_lt hs.1,hs.2⟩
    exact r117_mass_derivative u s (r188_actual_strong_on_mild_interior _ u hu s hs').1
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope M (fun _ => 0) htb hc hd
  have hsq : M b = M t :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr htb.ne'))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm

theorem r212_actual_H2_bound_on_preterminal_slab (a b T : ℝ) (hb : b < T)
    (u : ℝ → H2) (Cmass Clap : ℝ)
    (hu : r172ActualMildOn (Icc a b) u) (hM : ‖r76PhysicalL2 (u b)‖ ≤ Cmass)
    (hD : ∀ t ∈ Icc a b, (T-t)^2*‖r76LaplacianL2 (u t)‖ ≤ Clap) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ Cmass+r212BesselConst*(Clap/(T-b)^2) := by
  intro t ht
  have hδ : 0 < T-b := sub_pos.mpr hb
  have hδt : T-b ≤ T-t := sub_le_sub_left ht.2 T
  have hsq := pow_le_pow_left₀ hδ.le hδt 2
  have hL : ‖r76LaplacianL2 (u t)‖ ≤ Clap/(T-b)^2 :=
    (le_div_iff₀ (pow_pos hδ 2)).2 (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans (hD t ht))
  have hm : ‖r76PhysicalL2 (u t)‖ ≤ Cmass := by
    rw [r212_actual_mass_on_closed_mild_slab a b u hu t ht]
    exact hM
  exact (r212_actual_H2_norm_from_mass_laplacian (u t)).trans
    (add_le_add hm (mul_le_mul_of_nonneg_left hL (by unfold r212BesselConst; positivity)))

#print axioms r212_actual_H2_norm_from_mass_laplacian
#print axioms r212_actual_mass_on_closed_mild_slab
#print axioms r212_actual_H2_bound_on_preterminal_slab
end HBL.V7.Item50
end

/-! First variation of the actual radial mixed center. The compensating
real tail is subtracted from the terminal time coefficient and added
back by the real static profile in the density's first variation. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Interval Topology ContDiff ComplexConjugate
namespace HBL.V7.Item50

def r232TerminalTimeJet (V q : ℝ → ℝ) (w : ℝ → ℂ) (r : ℝ) : ℂ :=
  -I*(r171RadialComplexLap w r+(V r:ℂ)*(((‖w r‖^2:ℝ):ℂ)*w r))-(q r:ℂ)

private def r232QuarticTimeRow (w : ℝ → ℂ) (r : ℝ) : ℝ :=
  4*‖w r‖^2*r186RadialCurrent w r

theorem r232_actual_mixed_center_linear_density (V q : ℝ → ℝ) (w : ℝ → ℂ)
    (τ r : ℝ) :
    r61LinearDensity τ (q r) (w r) (r232TerminalTimeJet V q w r) =
      ‖w r‖^4+τ*r232QuarticTimeRow w r := by
  let A := r171RadialComplexLap w r+(V r:ℂ)*(((‖w r‖^2:ℝ):ℂ)*w r)
  have hA : (conj (w r)*A).im = r186RadialCurrent w r := by
    unfold A r186RadialCurrent
    rw [mul_add,Complex.add_im,r186_real_potential_has_zero_current,add_zero]
  have h (z B : ℂ) (p : ℝ) :
      z.re*(-I*B-(p:ℂ)).re+z.im*(-I*B-(p:ℂ)).im+p*z.re =
        (conj z*B).im := by
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
    ring
  unfold r61LinearDensity r232TerminalTimeJet r232QuarticTimeRow
  change ‖w r‖^4+4*τ*‖w r‖^2*
    ((w r).re*(-I*A-(q r:ℂ)).re+(w r).im*(-I*A-(q r:ℂ)).im+q r*(w r).re) = _
  rw [h,hA]
  ring

private theorem r232_center_current_continuous (w ψ : ℝ → ℂ)
    (hw : ContDiff ℝ 2 w) (hψ : Continuous ψ)
    (hfactor : ∀ r : ℝ, w r = (r:ℂ)*ψ r) :
    Continuous (r232QuarticTimeRow w) := by
  have hwd : ContDiff ℝ 1 (deriv w) := (show ContDiff ℝ (1+1) w from hw).deriv'
  have h₁ := hw.continuous_deriv (by norm_num)
  have h₂ := hwd.continuous_deriv_one
  let f (r : ℝ) := 4*‖w r‖^2*((conj (w r)*deriv (deriv w) r).im+
    2*(conj (ψ r)*deriv w r).im)
  have hc : Continuous f := by dsimp only [f]; fun_prop
  convert hc using 1
  funext r
  unfold r232QuarticTimeRow r186RadialCurrent r171RadialComplexLap f
  by_cases hr : r = 0
  · subst r
    have h₀ : w 0 = 0 := by rw [hfactor]; simp
    simp [h₀]
  · congr 1
    rw [mul_add,Complex.add_im]
    congr 1
    rw [hfactor r,map_mul,Complex.conj_ofReal]
    have hcoef : (r:ℂ)*((2:ℂ)/(r:ℂ))=2 := by
      field_simp [Complex.ofReal_ne_zero.mpr hr]
    rw [show ∀ a b c d : ℂ, (a*b)*(c*d) = (a*c)*(b*d) by
      intros; ring,hcoef]
    simp [Complex.mul_im]

theorem r232_actual_phase_calibrates_first_center_variation (w ψ : ℝ → ℂ)
    (a : ℝ) (ha : 0 < a) (ha₁ : a < 1)
    (hw : ContDiff ℝ 2 w) (hψ : Continuous ψ)
    (hfactor : ∀ r : ℝ, w r = (r:ℂ)*ψ r) (hw₁ : w 1 = 0)
    (hpos : ∃ r ∈ Ioo a 1, w r ≠ 0) :
    ∃ α : ℝ, let W := r186TunedRadiation w α (r209RemotePhase a)
      ContDiff ℝ 2 W ∧ (∀ r ≤ a, W r = w r) ∧ (∀ r, ‖W r‖^4 = ‖w r‖^4) ∧
      ∀ (V q : ℝ → ℝ) (τ : ℝ),
        (∫ r in Ioc (0:ℝ) 1, r61LinearDensity τ (q r) (W r)
          (r232TerminalTimeJet V q W r)) = ∫ r in Ioc (0:ℝ) 1, ‖w r‖^4 := by
  have hd₁ : ContDiff ℝ 1 (deriv w) :=
    (show ContDiff ℝ (1+1) w from hw).deriv'
  let P := ∫ r in (0:ℝ)..1, r232QuarticTimeRow w r
  obtain ⟨α,hinner,hdensity,hphase⟩ := r209_tune_actual_remote_quartic_current w P a 1
    ha ha₁ (hw.differentiable (by norm_num)) hd₁.continuous
    (hd₁.differentiable (by norm_num)) hw₁ hpos
  let g := r209RemotePhase a
  let W := r186TunedRadiation w α g
  have hg : ContDiff ℝ 2 g := by
    rw [show (2:ℕ∞ω) = 1+1 by norm_num,contDiff_succ_iff_deriv]
    refine ⟨fun r => (r209_remotePhase_deriv a r).differentiableAt,by norm_num,?_⟩
    rw [show deriv g = r209PhaseSlope a from funext (fun r => (r209_remotePhase_deriv a r).deriv)]
    exact (r209_phaseSlope_smooth a).of_le (by norm_num)
  have hP : ContDiff ℝ 2 (r186Phase α g) := by
    unfold r186Phase
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg)).cexp
  have hW : ContDiff ℝ 2 W := hP.mul hw
  let Ψ : ℝ → ℂ := fun r => r186Phase α g r*ψ r
  have hΨ : Continuous Ψ := hP.continuous.mul hψ
  have hWfactor (r : ℝ) : W r = (r:ℂ)*Ψ r := by
    unfold W r186TunedRadiation Ψ
    rw [hfactor r]
    ring
  have hCw := r232_center_current_continuous w ψ hw hψ hfactor
  have hCW := r232_center_current_continuous W Ψ hW hΨ hWfactor
  have hInner :
      (∫ r in (0:ℝ)..a, r232QuarticTimeRow W r) =
        ∫ r in (0:ℝ)..a, r232QuarticTimeRow w r := by
    apply intervalIntegral.integral_congr_Ioo_of_le ha.le
    intro r hr
    have he : W =ᶠ[𝓝 r] w := by
      filter_upwards [eventually_lt_nhds hr.2] with s hs
      exact hinner s hs.le
    unfold r232QuarticTimeRow r186RadialCurrent r171RadialComplexLap
    rw [he.eq_of_nhds,he.deriv_eq,he.deriv.deriv_eq]
  have hOuter :
      (∫ r in a..1, 4*‖w r‖^2*(r186RadialCurrent W r-r186RadialCurrent w r)) =
        (∫ r in a..1, r232QuarticTimeRow W r)-(∫ r in a..1, r232QuarticTimeRow w r) := by
    rw [← intervalIntegral.integral_sub (hCW.intervalIntegrable a 1) (hCw.intervalIntegrable a 1)]
    apply intervalIntegral.integral_congr
    intro r _
    have he : ‖W r‖^2 = ‖w r‖^2 := by
      unfold W r186TunedRadiation
      rw [norm_mul,r186_phase_norm,one_mul]
    unfold r232QuarticTimeRow
    change 4*‖w r‖^2*(r186RadialCurrent W r-r186RadialCurrent w r) =
      4*‖W r‖^2*r186RadialCurrent W r-4*‖w r‖^2*r186RadialCurrent w r
    rw [he]
    ring
  rw [hOuter] at hphase
  have hC : (∫ r in (0:ℝ)..1, r232QuarticTimeRow W r) = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hCW.intervalIntegrable 0 a) (hCW.intervalIntegrable a 1),hInner]
    have h0 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hCw.intervalIntegrable 0 a) (hCw.intervalIntegrable a 1)
    change (∫ r in (0:ℝ)..a, r232QuarticTimeRow w r)+
      (∫ r in a..1, r232QuarticTimeRow w r) = P at h0
    linarith only [h0,hphase]
  refine ⟨α,hW,hinner,hdensity,fun V q τ => ?_⟩
  simp_rw [r232_actual_mixed_center_linear_density,hdensity]
  simp only [← intervalIntegral.integral_of_le zero_le_one]
  have hI : IntervalIntegrable (fun r : ℝ => ‖w r‖^4) volume 0 1 :=
    (hw.continuous.norm.pow 4).intervalIntegrable 0 1
  change (∫ r in (0:ℝ)..1, ‖w r‖^4+τ*r232QuarticTimeRow W r) =
    ∫ r in (0:ℝ)..1, ‖w r‖^4
  rw [intervalIntegral.integral_add hI
    ((hCW.intervalIntegrable 0 1).const_mul τ),intervalIntegral.integral_const_mul,hC,mul_zero,add_zero]

#print axioms r232_actual_mixed_center_linear_density
#print axioms r232_actual_phase_calibrates_first_center_variation
end HBL.V7.Item50
end

/-! The physical directional derivative at the uncut stationary bubble.
Its potential is a polynomial in the real direction parameter even though
the bubble itself is outside the inhomogeneous H² coordinate space. -/
noncomputable section
open MeasureTheory Filter
open scoped SchwartzMap Laplacian
namespace HBL.V7.Item50
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open private interpolateQuartic integral_interpolateQuartic
  interpolate_norm_four norm_sq_real_line from HBL.V7.Item14HartreeDerivative

private def r230QuarticSlope (f : ℝ → ℝ) : ℝ :=
  (8*f 1-8*f (-1)-f 2+f (-2))/12

private theorem r230_quadratic_perturbation_deriv (a b : ℝ) (g : ℝ → ℝ)
    (hg : DifferentiableAt ℝ g 0) :
    HasDerivAt (fun t : ℝ => a+t*b+t^2*g t) b 0 := by
  have hs := ((hasDerivAt_id (0:ℝ)).fun_pow' 2).fun_mul hg.hasDerivAt
  have hl := ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  simpa [id_eq,Finset.sum_range_succ] using hl.fun_add hs

private theorem r230_interpolate_deriv (f : ℝ → ℝ) :
    HasDerivAt (interpolateQuartic f) (r230QuarticSlope f) 0 := by
  let g : ℝ → ℝ := fun t =>
    (1/4*t^2-5/4)*f 0 + (-1/6*t^2-1/6*t+2/3)*f 1 +
      (-1/6*t^2+1/6*t+2/3)*f (-1) +
      (1/24*t^2+1/12*t-1/24)*f 2 + (1/24*t^2-1/12*t-1/24)*f (-2)
  have he : interpolateQuartic f = fun t => f 0+t*r230QuarticSlope f+t^2*g t := by
    funext t
    unfold interpolateQuartic r230QuarticSlope g
    ring
  rw [he]
  exact r230_quadratic_perturbation_deriv _ _ _ (by dsimp [g]; fun_prop)

private theorem r230_interpolate_slope_integral (D : ℝ → Item14.X → ℝ)
    (hi : ∀ s, Integrable (D s)) :
    r230QuarticSlope (fun s => ∫ y, D s y) = ∫ y, r230QuarticSlope (fun s => D s y) := by
  have h₁ := (hi 1).const_mul (8:ℝ)
  have h₂ := (hi (-1)).const_mul (8:ℝ)
  have h₁₂ : Integrable (fun y => 8*D 1 y-8*D (-1) y) := h₁.sub h₂
  have hAll : Integrable (fun y => 8*D 1 y-8*D (-1) y-D 2 y) := h₁₂.sub (hi 2)
  symm
  unfold r230QuarticSlope
  simp only [div_eq_mul_inv]
  rw [integral_mul_const,integral_add hAll (hi (-2)),integral_sub h₁₂ (hi 2),integral_sub h₁ h₂]
  simp only [integral_const_mul]

private theorem r230_density_slope (k : ℝ) (a b : ℂ) :
    r230QuarticSlope (fun t => k*‖a+(t:ℂ)*b‖^4) =
      k*(4*(a.re^2+a.im^2)*(a.re*b.re+a.im*b.im)) := by
  have hp (t : ℝ) : ‖a+(t:ℂ)*b‖^4 = (‖a+(t:ℂ)*b‖^2)^2 := by ring
  unfold r230QuarticSlope
  simp_rw [hp,norm_sq_real_line]
  ring

theorem r230_actual_potential_direction_at_zero (v w : Item14.Field) (x : Item14.X)
    (hvCont : Continuous v) (hwCont : Continuous w)
    (hv : Integrable (Item14.densityRow v x)) (hw : Integrable (Item14.densityRow w x)) :
    HasDerivAt (fun t : ℝ => ∫ y : Item14.X,
        Item14.densityRow (fun z => v z+(t:ℂ)*w z) x y)
      (∫ y : Item14.X, physicalHartreeKernel (y-x)*
        (4*((v y).re^2+(v y).im^2)*((v y).re*(w y).re+(v y).im*(w y).im))) 0 := by
  let D : ℝ → Item14.X → ℝ :=
    fun s => Item14.densityRow (fun z => v z+(s:ℂ)*w z) x
  have hi : ∀ s, Integrable (D s) :=
    Item14.densityRow_direction_integrable v w x hvCont hwCont hv hw
  have he : (fun t => ∫ y, D t y) = interpolateQuartic (fun s => ∫ y, D s y) := by
    funext t
    rw [← integral_interpolateQuartic D hi t]
    apply integral_congr_ae
    filter_upwards with y
    exact interpolate_norm_four (physicalHartreeKernel (y-x)) (v y) (w y) t
  have h := r230_interpolate_deriv (fun s => ∫ y, D s y)
  rw [← he,r230_interpolate_slope_integral D hi] at h
  have hSlope : (∫ y, r230QuarticSlope (fun s => D s y)) =
      ∫ y : Item14.X, physicalHartreeKernel (y-x)*
        (4*((v y).re^2+(v y).im^2)*((v y).re*(w y).re+(v y).im*(w y).im)) := by
    apply integral_congr_ae
    filter_upwards with y
    exact r230_density_slope (physicalHartreeKernel (y-x)) (v y) (w y)
  rwa [hSlope] at h

private theorem r230_norm_sq_direction (a b : ℂ) :
    HasDerivAt (fun t : ℝ => ‖a+(t:ℂ)*b‖^2) (2*(a.re*b.re+a.im*b.im)) 0 := by
  simp_rw [norm_sq_real_line]
  exact r230_quadratic_perturbation_deriv _ _ _ (differentiableAt_const _)

private theorem r230_kernel_swap (x y : Item14.X) :
    physicalHartreeKernel (y-x) = physicalHartreeKernel (x-y) := by
  unfold physicalHartreeKernel
  rw [norm_sub_rev]

theorem r230_actual_ground_directional_derivative (w : Item14.Field) (x : Item14.X)
    (hc : Continuous w) (hi : Integrable (Item14.densityRow w x)) :
    Item14.linearized w x =
      (hartreeKappa : ℂ) *
        (((4*r182Bubble x^3*r182Riesz (fun y => r182Bubble y^3*(w y).re) x : ℝ) : ℂ) +
          (r182Riesz (fun y => r182Bubble y^4) x : ℂ) *
            (((r182Bubble x^2 : ℝ) : ℂ) * w x +
              ((2*r182Bubble x^2*(w x).re : ℝ) : ℂ))) := by
  let p : ℝ → ℝ := fun t => ∫ y : Item14.X,
    Item14.densityRow (fun z => Item14.ground z+(t:ℂ)*w z) x y
  let c : ℝ := r182Riesz (fun y => r182Bubble y^4) x
  let d : ℝ := r182Riesz (fun y => r182Bubble y^3*(w y).re) x
  have hp₀ : p 0 = c := by
    apply integral_congr_ae
    filter_upwards with y
    unfold Item14.densityRow Item14.ground
    simp only [Complex.ofReal_zero,zero_mul,add_zero,Complex.norm_real,
      Real.norm_of_nonneg (bubble_nonneg ‖y‖),r230_kernel_swap x y,r182Bubble]
  have hp' := r230_actual_potential_direction_at_zero Item14.ground w x
    Item14.ground_smooth.continuous hc (Item14.ground_row_integrable_all x) hi
  change HasDerivAt p _ 0 at hp'
  have hSlope : (∫ y : Item14.X, physicalHartreeKernel (y-x)*
      (4*((Item14.ground y).re^2+(Item14.ground y).im^2)*
        ((Item14.ground y).re*(w y).re+(Item14.ground y).im*(w y).im))) = 4*d := by
    change _ = 4*(∫ y : Item14.X, physicalHartreeKernel (x-y)*(r182Bubble y^3*(w y).re))
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [r230_kernel_swap x y]
    simp only [Item14.ground,Complex.ofReal_re,Complex.ofReal_im,zero_pow (by decide : 2 ≠ 0),
      zero_mul,add_zero,r182Bubble]
    ring
  rw [hSlope] at hp'
  have hq := r230_norm_sq_direction (Item14.ground x) (w x)
  have hw := ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const (w x)).const_add (Item14.ground x)
  have hp := (hp'.const_mul hartreeKappa).ofReal_comp
  have h := (hp.fun_mul hq.ofReal_comp).fun_mul hw
  unfold Item14.linearized
  change deriv (fun t : ℝ => ((hartreeKappa*p t:ℝ):ℂ) *
    (‖Item14.ground x+(t:ℂ)*w x‖^2:ℝ) * (Item14.ground x+(t:ℂ)*w x)) 0 = _
  have hd := h.deriv
  simp only [id_eq] at hd
  rw [hd]
  simp [hp₀,Item14.ground,Complex.norm_real,Real.norm_of_nonneg (bubble_nonneg ‖x‖),
    Complex.ofReal_mul,Complex.ofReal_pow,r182Bubble]
  dsimp only [c,d,r182Bubble]
  ring

theorem r230_actual_Hartree_spectral_components (a b : 𝓢(Item14.X,ℝ)) (x : Item14.X)
    (hi : Integrable (Item14.densityRow (fun y => (a y:ℂ)+Complex.I*(b y:ℂ)) x)) :
    ((Δ a) x:ℂ)+Complex.I*((Δ b) x:ℂ) +
      Item14.linearized (fun y => (a y:ℂ)+Complex.I*(b y:ℂ)) x =
        -(r182ActualHplus a x:ℂ)-Complex.I*(r182ActualHminus b x:ℂ) := by
  rw [r230_actual_ground_directional_derivative _ _ (by fun_prop) hi]
  unfold r182ActualHplus r182ActualHminus r182PhaseHessian r182RealHessian
  simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,Complex.ofReal_sub,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow]
  norm_num
  ring

#print axioms r230_actual_potential_direction_at_zero
#print axioms r230_actual_ground_directional_derivative
#print axioms r230_actual_Hartree_spectral_components
end HBL.V7.Item50
end

/-! The free resolvent (λ - iΔ)⁻¹, acting on the actual physical L²
space and returning the actual H² graph coordinate. -/
noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal
namespace HBL.V7.Item50

private def r222Denominator (lam : ℝ) (x : Item14.X) : ℂ :=
  (lam:ℂ)+Complex.I*(r74Frequency x:ℂ)

private def r222FreeSymbol (lam : ℝ) (x : Item14.X) : ℂ :=
  ((1+‖x‖^2:ℝ):ℂ)/r222Denominator lam x

private theorem r222_denominator_bounds (lam : ℝ) (x : Item14.X) :
    lam ≤ ‖r222Denominator lam x‖ ∧ r74Frequency x ≤ ‖r222Denominator lam x‖ := by
  constructor
  · simpa [r222Denominator,Complex.add_re,Complex.mul_re] using (Complex.re_le_norm (r222Denominator lam x))
  · simpa [r222Denominator,Complex.add_im,Complex.mul_im] using (Complex.im_le_norm (r222Denominator lam x))

private theorem r222_denominator_ne (lam : ℝ) (hlam : 0 < lam) (x : Item14.X) :
    r222Denominator lam x ≠ 0 := norm_pos_iff.mp (hlam.trans_le (r222_denominator_bounds lam x).1)

private theorem r222_symbol_top (lam : ℝ) (hlam : 0 < lam) :
    MemLp (r222FreeSymbol lam) ∞ (volume : Measure Item14.X) := by
  have hd : Continuous (r222Denominator lam) := by
    unfold r222Denominator r74Frequency
    fun_prop
  have hc : Continuous (r222FreeSymbol lam) :=
    (Complex.continuous_ofReal.comp (continuous_const.add (continuous_norm.pow 2))).div hd
      (r222_denominator_ne lam hlam)
  refine memLp_top_of_bound hc.aestronglyMeasurable (lam⁻¹+(4*Real.pi^2)⁻¹) ?_
  filter_upwards with x
  have hD := r222_denominator_bounds lam x
  have hpos := hlam.trans_le hD.1
  have hk : 0 < 4*Real.pi^2 := by positivity
  rw [r222FreeSymbol,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),add_div,one_div]
  refine add_le_add (inv_anti₀ hlam hD.1) ?_
  apply (div_le_iff₀ hpos).2
  apply (le_inv_mul_iff₀ hk).2
  exact hD.2

private theorem r222_bessel_symbol (lam : ℝ) (x : Item14.X) :
    r76BesselWeight x*r222FreeSymbol lam x = (r222Denominator lam x)⁻¹ := by
  have hx : 0 < 1+‖x‖^2 := by positivity
  unfold r76BesselWeight r222FreeSymbol
  rw [show (-2:ℝ)/2 = -1 by norm_num,Real.rpow_neg_one,Complex.ofReal_inv,div_eq_mul_inv,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'),one_mul]

private theorem r222_generator_symbol (lam : ℝ) (hlam : 0 < lam) (x : Item14.X) :
    ((lam:ℂ)*r76BesselWeight x-Complex.I*r76LaplacianWeight x)*r222FreeSymbol lam x = 1 := by
  rw [r76LaplacianWeight,Complex.ofReal_neg]
  calc
    _ = r222Denominator lam x*(r76BesselWeight x*r222FreeSymbol lam x) := by unfold r222Denominator; ring
    _ = _ := by rw [r222_bessel_symbol lam,mul_inv_cancel₀ (r222_denominator_ne lam hlam x)]

def r222FreeGraphResolvent (lam : ℝ) (hlam : 0 < lam) : H2 →L[ℂ] H2 :=
  ((ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure Item14.X) ∞ 2 2
    ((r222_symbol_top lam hlam).toLp (r222FreeSymbol lam))).comp
      (Lp.fourierTransformₗᵢ Item14.X ℂ).toLinearIsometry.toContinuousLinearMap

private theorem r222_resolvent_frequency_ae (lam : ℝ) (hlam : 0 < lam) (v : H2) :
    (r222FreeGraphResolvent lam hlam v : Item14.X → ℂ) =ᵐ[volume]
      fun x => r222FreeSymbol lam x*(Lp.fourierTransformₗᵢ Item14.X ℂ v) x :=
  r134_frequency_multiplier_ae (r222_symbol_top lam hlam) (Lp.fourierTransformₗᵢ Item14.X ℂ v)

theorem r222_actual_free_resolvent_right_inverse (lam : ℝ) (hlam : 0 < lam) (v : H2) :
    (lam:ℂ) • r76PhysicalL2 (r222FreeGraphResolvent lam hlam v)-
      Complex.I • r76LaplacianL2 (r222FreeGraphResolvent lam hlam v) = v := by
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  let a := r76_besselWeight_top.toLp r76BesselWeight
  let b := r76_laplacianWeight_top.toLp r76LaplacianWeight
  let w := r222FreeGraphResolvent lam hlam v
  apply F.injective
  change F ((lam:ℂ) • F.symm (a • w : H2)-Complex.I • F.symm (b • w : H2)) = F v
  rw [map_sub,map_smul,map_smul,F.apply_symm_apply,F.apply_symm_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub ((lam:ℂ) • (a • w : H2)) (Complex.I • (b • w : H2)),
    Lp.coeFn_smul (lam:ℂ) (a • w : H2),Lp.coeFn_smul Complex.I (b • w : H2),
    r134_frequency_multiplier_ae r76_besselWeight_top w,r134_frequency_multiplier_ae r76_laplacianWeight_top w,
    r222_resolvent_frequency_ae lam hlam v] with x hsub ha hb hA hB hW
  rw [hsub,Pi.sub_apply,ha,hb,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hA,hB]
  change w x = r222FreeSymbol lam x*F v x at hW
  rw [hW]
  calc
    _ = (((lam:ℂ)*r76BesselWeight x-Complex.I*r76LaplacianWeight x)*r222FreeSymbol lam x)*F v x := by ring
    _ = _ := by rw [r222_generator_symbol lam hlam,one_mul]

theorem r222_actual_free_resolvent_left_inverse (lam : ℝ) (hlam : 0 < lam) (v : H2) :
    r222FreeGraphResolvent lam hlam ((lam:ℂ) • r76PhysicalL2 v-Complex.I • r76LaplacianL2 v) = v := by
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  let a := r76_besselWeight_top.toLp r76BesselWeight
  let b := r76_laplacianWeight_top.toLp r76LaplacianWeight
  let u := (lam:ℂ) • r76PhysicalL2 v-Complex.I • r76LaplacianL2 v
  have he : F u = (lam:ℂ) • (a • v : H2)-Complex.I • (b • v : H2) := by
    change F ((lam:ℂ) • F.symm (a • v : H2)-Complex.I • F.symm (b • v : H2)) = _
    rw [map_sub,map_smul,map_smul,F.apply_symm_apply,F.apply_symm_apply]
  apply Lp.ext
  filter_upwards [r222_resolvent_frequency_ae lam hlam u,
    Lp.coeFn_sub ((lam:ℂ) • (a • v : H2)) (Complex.I • (b • v : H2)),
    Lp.coeFn_smul (lam:ℂ) (a • v : H2),Lp.coeFn_smul Complex.I (b • v : H2),
    r134_frequency_multiplier_ae r76_besselWeight_top v,r134_frequency_multiplier_ae r76_laplacianWeight_top v]
      with x hR hsub ha hb hA hB
  change r222FreeGraphResolvent lam hlam u x = r222FreeSymbol lam x*F u x at hR
  change r222FreeGraphResolvent lam hlam u x = v x
  rw [hR,he,hsub,Pi.sub_apply,ha,hb,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hA,hB]
  calc
    _ = (((lam:ℂ)*r76BesselWeight x-Complex.I*r76LaplacianWeight x)*r222FreeSymbol lam x)*v x := by ring
    _ = _ := by rw [r222_generator_symbol lam hlam,one_mul]

theorem r222_actual_free_resolvent_physical_norm (lam : ℝ) (hlam : 0 < lam) (v : H2) :
    ‖r76PhysicalL2 (r222FreeGraphResolvent lam hlam v)‖ ≤ lam⁻¹*‖v‖ := by
  let F := Lp.fourierTransformₗᵢ Item14.X ℂ
  let a := r76_besselWeight_top.toLp r76BesselWeight
  let w := r222FreeGraphResolvent lam hlam v
  have hA : ∀ᵐ x : Item14.X, (a • w : H2) x = (r222Denominator lam x)⁻¹*F v x := by
    filter_upwards [r134_frequency_multiplier_ae r76_besselWeight_top w,r222_resolvent_frequency_ae lam hlam v]
      with x hx hw
    change w x = r222FreeSymbol lam x*F v x at hw
    rw [hx,hw,← mul_assoc,r222_bessel_symbol lam]
  have hI (z : H2) : Integrable (fun x : Item14.X => ‖z x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).aestronglyMeasurable).1 (Lp.memLp z)
  have hB : ‖a • w‖^2 ≤ (lam⁻¹*‖v‖)^2 := by
    calc
      _ = ∫ x : Item14.X, ‖(a • w : H2) x‖^2 := (lap_square (a • w)).symm
      _ ≤ ∫ x : Item14.X, lam⁻¹^2*‖F v x‖^2 := by
        refine integral_mono_ae (hI (a • w)) ((hI (F v)).const_mul _) ?_
        filter_upwards [hA] with x hx
        rw [hx,norm_mul,mul_pow,norm_inv]
        have h := inv_anti₀ hlam (r222_denominator_bounds lam x).1
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h 2) (sq_nonneg _)
      _ = _ := by rw [integral_const_mul,lap_square,F.norm_map,mul_pow]
  change ‖F.symm (a • w : H2)‖ ≤ _
  rw [F.symm.norm_map]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg _)) hB

#print axioms r222_actual_free_resolvent_right_inverse
#print axioms r222_actual_free_resolvent_left_inverse
#print axioms r222_actual_free_resolvent_physical_norm
end HBL.V7.Item50
end

/-! Perturb the physical free resolvent on its actual graph domain.
The perturbation acts on the graph representative. Its estimate is in
the physical L² norm, which yields smallness at large frequencies. -/
noncomputable section
namespace HBL.V7.Item50

def r241FreeShift (lam : ℝ) : H2 →L[ℝ] H2 :=
  (((lam:ℂ) • r86PhysicalL2CLM)-(Complex.I • r106LaplacianCLM)).restrictScalars ℝ

private def r241FreeGraph (lam : ℝ) (hlam : 0 < lam) : H2 →L[ℝ] H2 :=
  (r222FreeGraphResolvent lam hlam).restrictScalars ℝ

private theorem r241_free_shift_apply (lam : ℝ) (v : H2) :
    r241FreeShift lam v =
      (lam:ℂ) • r76PhysicalL2 v-Complex.I • r76LaplacianL2 v := by
  unfold r241FreeShift
  simp [r86_physicalL2CLM_eq,r106_laplacianCLM_eq]

private theorem r241_free_shift_right (lam : ℝ) (hlam : 0 < lam) :
    r241FreeShift lam*r241FreeGraph lam hlam = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change r241FreeShift lam (r222FreeGraphResolvent lam hlam v) = v
  rw [r241_free_shift_apply,r222_actual_free_resolvent_right_inverse]

private theorem r241_free_shift_left (lam : ℝ) (hlam : 0 < lam) :
    r241FreeGraph lam hlam*r241FreeShift lam = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change r222FreeGraphResolvent lam hlam (r241FreeShift lam v) = v
  rw [r241_free_shift_apply,r222_actual_free_resolvent_left_inverse]

def r241PerturbedGraphResolvent (lam : ℝ) (hlam : 0 < lam) (B : H2 →L[ℝ] H2) :
    H2 →L[ℝ] H2 :=
  r46Resolvent (r241FreeGraph lam hlam) B

set_option maxHeartbeats 1800000 in
theorem r241_actual_perturbed_resolvent_inverse (lam M : ℝ) (hlam : 0 < lam)
    (hM : 0 ≤ M) (hsmall : M*lam⁻¹ ≤ 1/2) (B : H2 →L[ℝ] H2)
    (hB : ∀ v, ‖B v‖ ≤ M*‖r76PhysicalL2 v‖) :
    let T := r241PerturbedGraphResolvent lam hlam B
    ((r241FreeShift lam-B)*T = 1) ∧ (T*(r241FreeShift lam-B) = 1) ∧
      ∀ v, ‖r76PhysicalL2 (T v)‖ ≤ (2*lam⁻¹)*‖v‖ := by
  let S := r241FreeShift lam
  let T₀ := r241FreeGraph lam hlam
  let Z := (1:H2 →L[ℝ] H2)-B*T₀
  let R := Ring.inverse Z
  have hST : S*T₀ = 1 := r241_free_shift_right lam hlam
  have hTS : T₀*S = 1 := r241_free_shift_left lam hlam
  have hK : ‖B*T₀‖ ≤ M*lam⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (inv_nonneg.mpr hlam.le))
    intro v
    change ‖B (r222FreeGraphResolvent lam hlam v)‖ ≤ _
    refine (hB _).trans ?_
    exact (mul_le_mul_of_nonneg_left (r222_actual_free_resolvent_physical_norm lam hlam v) hM).trans_eq
      (mul_assoc _ _ _).symm
  have hK' : ‖B*T₀‖ ≤ 1/2 := hK.trans hsmall
  let U : (H2 →L[ℝ] H2)ˣ := Units.oneSub (B*T₀) (hK'.trans_lt (by norm_num))
  have hU : (U : H2 →L[ℝ] H2) = Z := rfl
  have hUR : (↑U⁻¹ : H2 →L[ℝ] H2) = R := by
    unfold R
    rw [← hU,Ring.inverse_unit]
  have hZR : Z*R = 1 := by rw [← hU,← hUR,Units.mul_inv]
  have hRZ : R*Z = 1 := by rw [← hU,← hUR,Units.inv_mul]
  have hZS : Z*S = S-B := by
    unfold Z
    rw [sub_mul,one_mul,mul_assoc,hTS,mul_one]
  change (S-B)*(T₀*R) = 1 ∧ (T₀*R)*(S-B) = 1 ∧
    ∀ v, ‖r76PhysicalL2 ((T₀*R) v)‖ ≤ (2*lam⁻¹)*‖v‖
  refine ⟨?_,?_,fun v => ?_⟩
  · rw [← mul_assoc,sub_mul,hST,show 1-B*T₀=Z from rfl,hZR]
  · calc
      (T₀*R)*(S-B) = T₀*(R*(Z*S)) := by rw [hZS,mul_assoc]
      _ = T₀*((R*Z)*S) := by rw [mul_assoc R Z S]
      _ = 1 := by rw [hRZ,one_mul,hTS]
  · have hReq : R = 1+(B*T₀)*R := by
      calc
        R = (1-B*T₀)*R+(B*T₀)*R := by rw [sub_mul,one_mul]; abel
        _ = _ := by rw [show 1-B*T₀=Z from rfl,hZR]
    have hId : ‖(1:H2 →L[ℝ] H2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hnR : ‖R‖ ≤ 2 := by
      have hRb : ‖R‖ ≤ 1+(1/2:ℝ)*‖R‖ := by
        calc
          ‖R‖ = ‖1+(B*T₀)*R‖ := congrArg norm hReq
          _ ≤ ‖(1:H2 →L[ℝ] H2)‖+‖(B*T₀)*R‖ := norm_add_le _ _
          _ ≤ 1+(1/2:ℝ)*‖R‖ := add_le_add hId
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hK' (norm_nonneg _)))
      linarith
    change ‖r76PhysicalL2 (r222FreeGraphResolvent lam hlam (R v))‖ ≤ _
    calc
      _ ≤ lam⁻¹*‖R v‖ := r222_actual_free_resolvent_physical_norm lam hlam (R v)
      _ ≤ lam⁻¹*(2*‖v‖) := by
        gcongr
        exact (R.le_opNorm v).trans (mul_le_mul_of_nonneg_right hnR (norm_nonneg _))
      _ = _ := by ring

#print axioms r241_actual_perturbed_resolvent_inverse
end HBL.V7.Item50
end

/-! Cancel the actual core source in the physical relative Hartree
energy. The source is a splitting of the model's actual equation
defect, and the comparison solution follows the actual strong flow. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HBL.V7.Item50

def r242PhysicalEquationDefect (u du : H2) : H2 :=
  r135ActualEnergyGradient u-Complex.I • r165Phys du

private def r242ComplexStructure : H2 →L[ℝ] H2 :=
  (Complex.I • ContinuousLinearMap.id ℂ H2).restrictScalars ℝ

private theorem r242_J_apply (x : H2) : r242ComplexStructure x = Complex.I • x := rfl

private theorem r242_J_skew (x y : H2) :
    inner ℝ x (r242ComplexStructure y) = -inner ℝ y (r242ComplexStructure x) := by
  have hzero (z : H2) : inner ℝ z (r242ComplexStructure z) = 0 := by
    rw [r242_J_apply,r134_real_pairing]
    exact real_inner_I_smul_self ℂ z
  have h := hzero (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,hzero x,hzero y] at h
  linarith

private theorem r242_J_square (x : H2) : r242ComplexStructure (r242ComplexStructure x) = -x := by
  simp only [r242_J_apply,← mul_smul,show Complex.I*Complex.I = -1 from
    (by simpa only [pow_two] using Complex.I_sq),neg_smul,one_smul]

theorem r242_actual_core_forcing_cancellation (u v fcore : ℝ → H2) (t : ℝ)
    (dv dfcore : H2) (hu : ContinuousAt u t)
    (hdu : HasDerivAt (fun s => r76PhysicalL2 (u s)) (r89TimeDerivative (u t)) t)
    (hdv : HasDerivAt v dv t) (hfc : HasDerivAt fcore dfcore t) :
    let G := r135ActualEnergyGradient
    let δ := G (u t)-G (v t)
    let fr := r242PhysicalEquationDefect (v t) dv-fcore t
    let q (s : ℝ) := r165Phys (u s-v s)
    HasDerivAt (fun s => r166RelativeEnergy (u s) (v s)+inner ℝ (fcore s) (q s))
      (inner ℝ (δ-fderiv ℝ G (v t) (u t-v t)) (r165Phys dv)-
        inner ℝ δ (Complex.I • fr)+inner ℝ dfcore (q t)-
        inner ℝ (fcore t) (Complex.I • fr)) t := by
  let G := r135ActualEnergyGradient
  let δ := G (u t)-G (v t)
  let V := r165Phys dv
  let F := r242PhysicalEquationDefect (v t) dv
  let fr := F-fcore t
  let q (s : ℝ) := r165Phys (u s-v s)
  let e := inner ℝ (δ-fderiv ℝ G (v t) (u t-v t)) V
  have hsplit : fcore t+fr = F := by unfold fr; abel
  have hF : r242ComplexStructure F = V+Complex.I • G (v t) := by
    change r242ComplexStructure (G (v t)-r242ComplexStructure V) = _
    rw [map_sub,r242_J_square,sub_neg_eq_add,r242_J_apply,add_comm]
  have hE : HasDerivAt (fun s => r166RelativeEnergy (u s) (v s))
      (e-inner ℝ δ (r242ComplexStructure (fcore t+fr))) t := by
    rw [hsplit,hF]
    exact r166_actual_relative_energy_deriv u v t dv hu hdu hdv
  have hUa : HasDerivAt (fun s => r165Phys (u s)) (r89TimeDerivative (u t)) t := by
    have he : (fun s => r165Phys (u s)) = fun s => r76PhysicalL2 (u s) :=
      funext (fun _ => r86_physicalL2CLM_eq _)
    rwa [he]
  have hVa : HasDerivAt (fun s => r165Phys (v s)) V t :=
    r165Phys.hasFDerivAt.comp_hasDerivAt t hdv
  have hq : HasDerivAt q (-r242ComplexStructure (δ+fcore t+fr)) t := by
    have h : HasDerivAt q (r89TimeDerivative (u t)-V) t := by
      simpa only [q,map_sub] using hUa.fun_sub hVa
    apply h.congr_deriv
    rw [show δ+fcore t+fr = δ+F by rw [add_assoc,hsplit],map_add,hF,r242_J_apply]
    have hVel : r89TimeDerivative (u t) = -(Complex.I • G (u t)) := by
      unfold G r89TimeDerivative r135ActualEnergyGradient
      rw [smul_neg,neg_neg]
    rw [hVel,show G (u t) = δ+G (v t) by unfold δ; abel,smul_add]
    abel
  change HasDerivAt (fun s => r166RelativeEnergy (u s) (v s)+inner ℝ (fcore s) (q s))
    (e-inner ℝ δ (Complex.I • fr)+inner ℝ dfcore (q t)-inner ℝ (fcore t) (Complex.I • fr)) t
  exact r51_cancel_core_forcing r242ComplexStructure.toLinearMap r242_J_skew _ q fcore
    δ fr dfcore t e hE hq hfc

#print axioms r242_actual_core_forcing_cancellation
end HBL.V7.Item50
end

/-! The actual time-integrated outer correction has a shorter integration
interval in the interior. The estimate is pointwise on its genuine
physical representative, obtained by bounded evaluation of the Bochner
integral. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Interval BoundedContinuousFunction
namespace HBL.V7.Item50

private def r243PhysicalEvaluation (x : Item14.X) : H2 →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp r77PhysicalContinuous

theorem r243_actual_outer_correction_pointwise (h : ℝ → H2) (τ : ℝ)
    (hi : IntervalIntegrable h volume 0 τ) (x : Item14.X) :
    r77PhysicalContinuous (r106OuterCorrection h τ) x =
      (-Complex.I)*(∫ s in (0:ℝ)..τ, r77PhysicalContinuous (h s) x) := by
  change r243PhysicalEvaluation x ((-Complex.I) • (∫ s in (0:ℝ)..τ, h s)) = _
  rw [map_smul,← (r243PhysicalEvaluation x).intervalIntegral_comp_comm hi,smul_eq_mul]
  rfl

theorem r243_actual_outer_correction_stops_inner (h : ℝ → H2) (c τ : ℝ)
    (hc : 0 < c) (hτ : 0 ≤ τ) (hi : IntervalIntegrable h volume 0 τ) (x : Item14.X)
    (hsupp : ∀ s ∈ Icc 0 τ, ‖x‖ ≤ c*Real.sqrt s → r77PhysicalContinuous (h s) x = 0) :
    let a := min τ ((‖x‖/c)^2)
    r77PhysicalContinuous (r106OuterCorrection h τ) x =
      r77PhysicalContinuous (r106OuterCorrection h a) x := by
  let a := min τ ((‖x‖/c)^2)
  change r77PhysicalContinuous (r106OuterCorrection h τ) x =
    r77PhysicalContinuous (r106OuterCorrection h a) x
  have ha : 0 ≤ a := le_min hτ (sq_nonneg (‖x‖/c))
  have haτ : a ≤ τ := min_le_left _ _
  have hia : IntervalIntegrable h volume 0 a := by
    have h := intervalIntegrable_iff.mp hi
    rw [uIoc_of_le hτ] at h
    apply intervalIntegrable_iff.mpr
    rw [uIoc_of_le ha]
    exact h.mono_set (fun _ hs => ⟨hs.1,hs.2.trans haτ⟩)
  by_cases hx : τ ≤ (‖x‖/c)^2
  · simp only [a,min_eq_left hx]
  · have hax : a = (‖x‖/c)^2 := min_eq_right (le_of_not_ge hx)
    let E := r243PhysicalEvaluation x
    have hI (b d : ℝ) (hbd : IntervalIntegrable h volume b d) :
        IntervalIntegrable (fun s => r77PhysicalContinuous (h s) x) volume b d :=
      intervalIntegrable_iff.mpr (E.integrable_comp (intervalIntegrable_iff.mp hbd))
    have h0 : (∫ s in a..τ, r77PhysicalContinuous (h s) x) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le haτ] at hs
      have hs₀ : 0 ≤ s := ha.trans hs.1
      have hsq : (‖x‖/c)^2 ≤ s := hax ▸ hs.1
      have hle : ‖x‖/c ≤ Real.sqrt s := by
        apply le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
        rwa [Real.sq_sqrt hs₀]
      apply hsupp s ⟨hs₀,hs.2⟩
      exact ((div_le_iff₀ hc).1 hle).trans_eq (mul_comm _ _)
    have hz : IntervalIntegrable (fun s => r77PhysicalContinuous (h s) x) volume a τ :=
      hI a τ (hia.symm.trans hi)
    have he := intervalIntegral.integral_add_adjacent_intervals (hI 0 a hia) hz
    rw [h0,add_zero] at he
    rw [r243_actual_outer_correction_pointwise h τ hi x,
      r243_actual_outer_correction_pointwise h a hia x,he]

theorem r243_actual_inner_outer_correction_power (h : ℝ → H2) (c τ C p : ℝ)
    (hc : 0 < c) (hτ : 0 ≤ τ) (hp : -1 < p) (hi : IntervalIntegrable h volume 0 τ)
    (x : Item14.X)
    (hsupp : ∀ s ∈ Icc 0 τ, ‖x‖ ≤ c*Real.sqrt s → r77PhysicalContinuous (h s) x = 0)
    (hB : ∀ s ∈ Ioc 0 τ, ‖r77PhysicalContinuous (h s) x‖ ≤ C*s^p) :
    ‖r77PhysicalContinuous (r106OuterCorrection h τ) x‖ ≤
      (C/(p+1))*(min τ ((‖x‖/c)^2))^(p+1) := by
  let a := min τ ((‖x‖/c)^2)
  have ha : 0 ≤ a := le_min hτ (sq_nonneg (‖x‖/c))
  have haτ : a ≤ τ := min_le_left _ _
  have hia : IntervalIntegrable h volume 0 a := by
    have h := intervalIntegrable_iff.mp hi
    rw [uIoc_of_le hτ] at h
    apply intervalIntegrable_iff.mpr
    rw [uIoc_of_le ha]
    exact h.mono_set (fun _ hs => ⟨hs.1,hs.2.trans haτ⟩)
  rw [r243_actual_outer_correction_stops_inner h c τ hc hτ hi x hsupp,
    r243_actual_outer_correction_pointwise h a hia x,norm_mul,norm_neg,Complex.norm_I,one_mul]
  have hg : IntervalIntegrable (fun s : ℝ => C*s^p) volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) hp).const_mul C
  calc
    _ ≤ ∫ s in (0:ℝ)..a, C*s^p := by
      apply intervalIntegral.norm_integral_le_of_norm_le ha _ hg
      exact Eventually.of_forall (fun s hs => hB s ⟨hs.1,hs.2.trans haτ⟩)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hp),
        Real.zero_rpow (by linarith : p+1 ≠ 0),sub_zero]
      unfold a
      ring

#print axioms r243_actual_outer_correction_pointwise
#print axioms r243_actual_outer_correction_stops_inner
#print axioms r243_actual_inner_outer_correction_power
end HBL.V7.Item50
end

/-! The uniform L∞ bound for the actual inverse-square convolution used
in the quadratic Hartree estimates. The two kernel exponents are obtained
from the genuine three-dimensional near and far singularity integrals. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace HBL.V7.Item50
open HBL.RegularRadiation (kernel potential)

private def r211Near (x : Item14.X) : ℝ := nearKernelRadial 1 ‖x‖

private def r211Far (x : Item14.X) : ℝ := if 1 < ‖x‖ then kernel x else 0

private theorem r211_kernel_split (x : Item14.X) : kernel x = r211Near x+r211Far x := by
  by_cases hx : ‖x‖ ≤ 1
  · simp [r211Near,r211Far,nearKernelRadial,kernel,hx,not_lt.mpr hx]
  · simp [r211Near,r211Far,nearKernelRadial,hx,lt_of_not_ge hx]

private theorem r211_near_norm_rpow (x : Item14.X) :
    ‖r211Near x‖ ^ (4/3:ℝ) = if ‖x‖ ≤ 1 then ‖x‖ ^ (-(8/3):ℝ) else 0 := by
  unfold r211Near nearKernelRadial
  split_ifs
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),Real.inv_rpow (sq_nonneg _),
      ← Real.rpow_neg (sq_nonneg _),
      ← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
    norm_num
  · rw [norm_zero,Real.zero_rpow (by norm_num)]

private theorem r211_near_memLp :
    MemLp r211Near (ENNReal.ofReal (4/3:ℝ)) (volume : Measure Item14.X) := by
  classical
  have hmeas : Measurable r211Near := by
    unfold r211Near nearKernelRadial
    exact ((measurable_norm.pow_const 2).inv).ite
      (measurableSet_le measurable_norm measurable_const) measurable_const
  apply (integrable_norm_rpow_iff hmeas.aestronglyMeasurable (by norm_num) (by simp)).1
  rw [ENNReal.toReal_ofReal (by norm_num)]
  have hP : AEStronglyMeasurable (fun x : Item14.X => ‖x‖ ^ (-(8/3):ℝ)) volume := by
    simp_rw [Real.rpow_neg (norm_nonneg _)]
    exact (((Real.continuous_rpow_const (q := (8/3:ℝ))).comp continuous_norm).measurable.inv).aestronglyMeasurable
  have h := integrableOn_ball_of_norm_le_rpow (r := 2) (C := 1) (α := 8/3)
    (by norm_num [Item14.X]) (by norm_num [Item14.X]) (f := fun x : Item14.X => ‖x‖ ^ (-(8/3):ℝ))
    (Eventually.of_forall (fun x => by rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul])) hP
  have hi := h.mono_set (show closedBall (0:Item14.X) 1 ⊆ ball 0 2 from closedBall_subset_ball (by norm_num))
  rw [← integrable_indicator_iff measurableSet_closedBall] at hi
  apply hi.congr
  filter_upwards with x
  rw [r211_near_norm_rpow,indicator_apply,mem_closedBall,dist_zero_right]

private theorem r211_far_memLp : MemLp r211Far 2 (volume : Measure Item14.X) := by
  have hmeas : Measurable r211Far := by
    unfold r211Far kernel
    exact ((measurable_norm.pow_const 2).inv).ite
      (measurableSet_lt measurable_const measurable_norm) measurable_const
  apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
  apply (far_kernel_square_integrable 1 zero_lt_one).congr
  filter_upwards with x
  unfold farKernelSquareRadial r211Far kernel
  split_ifs <;> simp only [inv_pow,← pow_mul,show 2*2=4 by decide,zero_pow (by decide : 2 ≠ 0)]

private theorem r211_four_holder : (4/3:ℝ).HolderConjugate 4 := by
  rw [Real.holderConjugate_iff]
  norm_num

private theorem r211_two_holder : (2:ℝ).HolderConjugate 2 := by
  rw [Real.holderConjugate_iff]
  norm_num

set_option maxHeartbeats 1800000 in
theorem r211_actual_potential_Linfty (ρ : Item14.X → ℂ)
    (h₄ : MemLp ρ 4 volume) (h₂ : MemLp ρ 2 volume) (x : Item14.X) :
    ‖potential ρ x‖ ≤
      (∫ y : Item14.X, ‖r211Near y‖ ^ (4/3:ℝ)) ^ (3/4:ℝ)*
        (∫ y : Item14.X, ‖ρ y‖^4) ^ (1/4:ℝ)+
      (∫ y : Item14.X, ‖r211Far y‖^2) ^ (1/2:ℝ)*
        (∫ y : Item14.X, ‖ρ y‖^2) ^ (1/2:ℝ) := by
  let f : Item14.X → ℝ := fun y => ‖ρ (x-y)‖
  have hsub := (volume : Measure Item14.X).measurePreserving_sub_left x
  have hf₄ : MemLp f 4 volume := h₄.norm.comp_measurePreserving hsub
  have hf₂ : MemLp f 2 volume := h₂.norm.comp_measurePreserving hsub
  have hp₄ : ENNReal.ofReal (4:ℝ) = 4 := by norm_num
  have hp₂ : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  let hthreeNear : ENNReal.HolderTriple (ENNReal.ofReal (4/3:ℝ)) 4 1 := by
    simpa only [hp₄] using r211_four_holder.ennrealOfReal
  let hthreeFar : ENNReal.HolderTriple 2 2 1 := by
    simpa only [hp₂] using r211_two_holder.ennrealOfReal
  have hI₄ : Integrable (fun y => ‖r211Near y‖*f y) := r211_near_memLp.norm.integrable_mul hf₄
  have hI₂ : Integrable (fun y => ‖r211Far y‖*f y) := r211_far_memLp.norm.integrable_mul hf₂
  have hfn : ∀ᵐ y, 0 ≤ f y := Eventually.of_forall (fun _ => norm_nonneg _)
  have hNear := integral_mul_le_Lp_mul_Lq_of_nonneg r211_four_holder
    (Eventually.of_forall (fun y => norm_nonneg (r211Near y))) hfn r211_near_memLp.norm
    (by simpa only [hp₄] using hf₄)
  have hFar := integral_mul_le_Lp_mul_Lq_of_nonneg r211_two_holder
    (Eventually.of_forall (fun y => norm_nonneg (r211Far y))) hfn
    (by simpa only [hp₂] using r211_far_memLp.norm) (by simpa only [hp₂] using hf₂)
  have h₄int : (∫ y, f y^4) = ∫ y : Item14.X, ‖ρ y‖^4 :=
    integral_sub_left_eq_self (fun y : Item14.X => ‖ρ y‖^4) volume x
  have h₂int : (∫ y, f y^2) = ∫ y : Item14.X, ‖ρ y‖^2 :=
    integral_sub_left_eq_self (fun y : Item14.X => ‖ρ y‖^2) volume x
  have hrow : potential ρ x = ∫ y : Item14.X, (kernel y:ℂ)*ρ (x-y) := by
    unfold potential
    simpa only [sub_sub_cancel] using
      integral_sub_left_eq_self (fun y : Item14.X => (kernel y:ℂ)*ρ (x-y)) volume x
  rw [hrow]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he : (fun y : Item14.X => ‖(kernel y:ℂ)*ρ (x-y)‖) =
      fun y => ‖r211Near y‖*f y+‖r211Far y‖*f y := by
    funext y
    have hn : 0 ≤ r211Near y := by unfold r211Near nearKernelRadial; split_ifs <;> positivity
    have hf : 0 ≤ r211Far y := by unfold r211Far kernel; split_ifs <;> positivity
    rw [norm_mul,Complex.norm_real,r211_kernel_split y,Real.norm_of_nonneg (add_nonneg hn hf),
      Real.norm_of_nonneg hn,Real.norm_of_nonneg hf,add_mul]
  rw [he,integral_add hI₄ hI₂]
  simp only [Real.rpow_ofNat,h₄int,h₂int,show (1/(4/3):ℝ) = 3/4 by norm_num] at hNear hFar
  exact add_le_add hNear hFar

#print axioms r211_actual_potential_Linfty
end HBL.V7.Item50
end
