import HBL.TypeIIDynamicSelection.WeakTestHessianDrift
import HBL.MonopoleComplexResidual
import HBL.TypeIIDynamicSelection.IntegrableDriftObstruction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-! The local mass current of the original complex radial Hartree equation
on a positive annulus. After two integrations by parts, its contribution
uses only the imaginary amplitude and one locally integrable radial derivative.
The nonlocal Hartree potential cancels exactly. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace HBL.TypeIIDynamicSelection.MassShellObstruction
open HBL.Modulation HBL.Modulation.Monopole

private abbrev lo : ℝ := 5/4
private abbrev hi : ℝ := 7/4
private theorem order : lo ≤ hi := by norm_num [lo,hi]
private theorem shell {x : ℝ} (hx : x ∈ Icc lo hi) : x ∈ Icc (1:ℝ) 2 := by
  constructor <;> linarith [hx.1,hx.2,show (1:ℝ)≤lo by norm_num [lo],show hi≤(2:ℝ) by norm_num [hi] ]

def χ (r : ℝ) := (r-lo)^2*(hi-r)^2
private def χd (r : ℝ) := 2*(r-lo)*(hi-r)^2-2*(r-lo)^2*(hi-r)
private def χdd (r : ℝ) := 2*(hi-r)^2-8*(r-lo)*(hi-r)+2*(r-lo)^2
def w (r : ℝ) := r^2*χ r
private def f (r : ℝ) := r^2*χd r
private def fd (r : ℝ) := 2*r*χd r+r^2*χdd r
private def wd (r : ℝ) := 2*r*χ r +r^2*χd r
private def n (z : ℂ) := z.re^2+z.im^2
private def dn (z v : ℂ) := 2*(z.re*v.re+z.im*v.im)
private def j (z v : ℂ) := z.re*v.im-z.im*v.re

private theorem coeffs (r : ℝ) : HasDerivAt w (wd r) r ∧ HasDerivAt f (fd r) r := by
  have hd := hasDerivAt_id' r
  have ha := hd.sub_const lo
  have hb := (hasDerivAt_const r hi).sub hd
  have ch : HasDerivAt χ (χd r) r := by
    apply ((ha.pow 2).mul (hb.pow 2)).congr_deriv
    dsimp [χd]
    ring
  have dh : HasDerivAt χd (χdd r) r := by
    apply (((ha.const_mul 2).mul (hb.pow 2)).sub (((ha.pow 2).const_mul 2).mul hb)).congr_deriv
    dsimp [χdd]
    ring
  constructor
  · apply ((hd.pow 2).mul ch).congr_deriv
    dsimp [wd]
    ring
  · apply ((hd.pow 2).mul dh).congr_deriv
    dsimp [fd]
    ring

private theorem re_deriv {g : ℝ → ℂ} {v : ℂ} {x : ℝ} (hg : HasDerivAt g v x) :
    HasDerivAt (fun y => (g y).re) v.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg
private theorem im_deriv {g : ℝ → ℂ} {v : ℂ} {x : ℝ} (hg : HasDerivAt g v x) :
    HasDerivAt (fun y => (g y).im) v.im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg

private theorem n_deriv {g : ℝ → ℂ} {v : ℂ} {x : ℝ} (hg : HasDerivAt g v x) :
    HasDerivAt (fun y => n (g y)) (dn (g x) v) x := by
  apply (((re_deriv hg).pow 2).add ((im_deriv hg).pow 2)).congr_deriv
  dsimp only [dn]; ring

private def current (U : ℝ → ℂ) (b r : ℝ) :=
  2*w r*j (U r) (deriv U r) - 2*f r*(U r).re*(U r).im + b*r*w r*n (U r)

private def transport (U : ℝ → ℂ) (r : ℝ) := -(r*wd r)*n (U r)
private def remflux (U : ℝ → ℂ) (r : ℝ) :=
  2*(fd r*(U r).re + 2*f r*(deriv U r).re)*(U r).im

private def timeRow (U : ℝ → ℝ → ℂ) (s r : ℝ) :=
  w r * dn (U s r) (deriv (fun t => U t r) s)
private def residualRow (U : ℝ → ℝ → ℂ) (b s r : ℝ) :=
  2*w r * j (U s r) (complexRadialRenormalizedResidual U b 0 s r)

private theorem current_deriv (U : ℝ → ℝ → ℂ) (b s r : ℝ) (hr : r ≠ 0)
    (hv : DifferentiableAt ℝ (U s) r) (hvv : DifferentiableAt ℝ (deriv (U s)) r) :
    HasDerivAt (current (U s) b)
      (residualRow U b s r - timeRow U s r - b * transport (U s) r - remflux (U s) r) r := by
  have v := hv.hasDerivAt
  have v' := hvv.hasDerivAt
  have ja : HasDerivAt (fun y => j (U s y) (deriv (U s) y)) (j (U s r) (deriv (deriv (U s)) r)) r := by
    apply (((re_deriv v).mul (im_deriv v')).sub ((im_deriv v).mul (re_deriv v'))).congr_deriv
    dsimp [j]; ring
  have h₁ := ((coeffs r).1.const_mul 2).mul ja
  have h₂ := ((((coeffs r).2.const_mul 2).mul (re_deriv v)).mul (im_deriv v))
  have h₃ := (((hasDerivAt_id' r).const_mul b).mul (coeffs r).1).mul (n_deriv v)
  have hd := (h₁.sub h₂).add h₃
  apply hd.congr_deriv
  have he : (2 / (r:ℂ)) = ((2/r : ℝ) : ℂ) := by push_cast; rfl
  simp only [residualRow, timeRow, transport, remflux, complexRadialRenormalizedResidual,
    complexRadialLaplacian, complexRadialHartreeNonlinearity, complexRadialDilation,
    he, Pi.mul_apply, Complex.zero_re, Complex.zero_im, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero,
    Complex.div_ofNat_re, Complex.div_ofNat_im, j, dn, n, w, fd, f, wd]
  field_simp
  all_goals ring

private def mass (U : ℝ → ℝ → ℂ) (s : ℝ) := ∫ r in lo..hi, w r * n (U s r)

private theorem balance (U : ℝ → ℝ → ℂ) (b s : ℝ)
    (hv : ∀ r ∈ Icc lo hi, DifferentiableAt ℝ (U s) r ∧ DifferentiableAt ℝ (deriv (U s)) r)
    (hF : IntervalIntegrable (residualRow U b s) volume lo hi)
    (hT : IntervalIntegrable (timeRow U s) volume lo hi)
    (hD : IntervalIntegrable (transport (U s)) volume lo hi)
    (hJ : IntervalIntegrable (remflux (U s)) volume lo hi) :
    (∫ r in lo..hi, timeRow U s r) + b*(∫ r in lo..hi, transport (U s) r) +
       ((∫ r in lo..hi, remflux (U s) r) - ∫ r in lo..hi, residualRow U b s r) = 0 := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := current (U s) b)
    (f' := fun r => residualRow U b s r - timeRow U s r - b*transport (U s) r - remflux (U s) r)
    (fun r hr => by
      rw [uIcc_of_le order] at hr
      have hr' := shell hr
      exact current_deriv U b s r (by linarith [hr'.1]) (hv r hr).1 (hv r hr).2)
    (((hF.sub hT).sub (hD.const_mul b)).sub hJ)
  rw [intervalIntegral.integral_sub ((hF.sub hT).sub (hD.const_mul b)) hJ,
    intervalIntegral.integral_sub (hF.sub hT) (hD.const_mul b), intervalIntegral.integral_sub hF hT,
    intervalIntegral.integral_const_mul] at eq
  simp [current, w, f, χ, χd] at eq
  linarith


private def Wsq (r : ℝ) := 1/(1+r^2)
private theorem norm_bubble (r : ℝ) : bubble r ^ 2 = Wsq r := by
  unfold bubble Wsq
  rw [inv_pow, Real.sq_sqrt (by positivity),one_div]

private theorem Wpos (r : ℝ) : 0 < bubble r := by unfold bubble; positivity
private theorem Wle (r : ℝ) : bubble r ≤ 1 := by
  unfold bubble
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg r])

private theorem dnegative : (∫ r in lo..hi, -(r*wd r)*Wsq r) < 0 := by
  let L (x : ℝ) := w x * (x^2-1) / (1+x^2)^2
  have hl : Continuous L := by dsimp [L,w,χ]; fun_prop (discharger := intros; positivity)
  have pos : 0 < ∫ x in lo..hi, L x := by
    apply intervalIntegral.integral_pos (by norm_num [lo,hi]) hl.continuousOn
    · intro x hx
      have hx1 : 1 < x := by linarith [hx.1,show (1:ℝ)<lo by norm_num [lo] ]
      have hp : 0 ≤ x^2-1 := by nlinarith
      dsimp [L,w,χ]; positivity
    · refine ⟨3/2,by norm_num [lo,hi],?_⟩
      norm_num [L,w,χ,lo,hi]
  have hW (x : ℝ) : HasDerivAt Wsq (-(2*x)/(1+x^2)^2) x := by
    have hden : (1:ℝ)+x^2 ≠ 0 := by positivity
    apply ((hasDerivAt_const x (1:ℝ)).div (((hasDerivAt_id' x).pow 2).const_add 1) hden).congr_deriv
    dsimp
    ring
  have ff (x : ℝ) : HasDerivAt (fun y => y*w y*Wsq y) (x*wd x*Wsq x - L x) x := by
    apply ((((hasDerivAt_id' x).mul (coeffs x).1).mul (hW x))).congr_deriv
    dsimp [Wsq,L]; field_simp; ring
  have cw : Continuous wd := by unfold wd χ χd; fun_prop
  have cq : Continuous Wsq := by unfold Wsq; fun_prop (discharger := intros; positivity)
  have df := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ff x)
    ((continuous_id.mul cw |>.mul cq |>.sub hl).intervalIntegrable (μ := volume) lo hi)
  have cint : Continuous (fun x : ℝ => x*wd x*Wsq x) := (continuous_id.mul cw).mul cq
  rw [intervalIntegral.integral_sub (cint.intervalIntegrable (μ:=volume) lo hi) (hl.intervalIntegrable ..)] at df
  simp [w,χ] at df
  have eq : (∫ r in lo..hi, -(r*wd r)*Wsq r) = -(∫ r in lo..hi, r*wd r*Wsq r) := by
    simp only [neg_mul, intervalIntegral.integral_neg]
  rw [eq]
  linarith

private theorem cweights : Continuous w ∧ Continuous wd ∧ Continuous f ∧ Continuous fd := by
  exact ⟨by unfold w χ; fun_prop,by unfold wd χ χd; fun_prop,by unfold f χd; fun_prop,by unfold fd χd χdd; fun_prop⟩

private theorem bounded_weight {k : ℝ → ℝ} (hc : Continuous k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc lo hi, |k x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=lo) (b:=hi)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max C 0,le_max_right _ _,fun x hx => (hC x hx).trans (le_max_left _ _)⟩

private theorem n_eq (z : ℂ) : n z = ‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; unfold n; ring

private theorem density_approx {z : ℂ} {x e : ℝ} (hu : ‖z - (bubble x : ℂ)‖ ≤ e) (he : e ≤ 1) :
    ‖z‖ ≤ 2 ∧ |n z - Wsq x| ≤ 3*e := by
  have hr : ‖(bubble x : ℂ)‖ = bubble x := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Wpos _)]
  have hn := abs_norm_sub_norm_le z (bubble x : ℂ)
  rw [hr] at hn
  have hdiff := hn.trans hu
  have hz : ‖z‖ ≤ 2 := by linarith [(abs_le.mp hdiff).2,Wle x]
  refine ⟨hz,?_⟩
  rw [n_eq, ← norm_bubble, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (Wpos _).le)]
  have hsum : ‖z‖+bubble x ≤ 3 := by linarith [Wle x]
  exact mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)

private theorem moment_limit (U : ℝ → ℝ → ℂ) (e : ℝ → ℝ) (k : ℝ → ℝ) (hk : Continuous k)
    (hspace : ∀ᶠ s : ℝ in atTop, ContinuousOn (U s) (Icc lo hi)) (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, ‖U s x - (bubble x : ℂ)‖ ≤ e s) :
    Tendsto (fun s => ∫ r in lo..hi, k r * n (U s r)) atTop (𝓝 (∫ r in lo..hi, k r * Wsq r)) := by
  obtain ⟨K,hK, bd⟩ := bounded_weight hk
  have hW : Continuous Wsq := by unfold Wsq; fun_prop (discharger := intros; positivity)
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun s => (K*3*e s)*|hi-lo|) atTop (𝓝 0) := by simpa using (he.const_mul (K*3)).mul_const |hi-lo|
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hlim
  filter_upwards [hspace,hu,he.eventually_le_const (by norm_num : (0:ℝ)<1)] with s cs hs he1
  have cn : ContinuousOn (fun x => n (U s x)) (Icc lo hi) := by unfold n; fun_prop
  have i1 : IntervalIntegrable (fun r => k r*n (U s r)) volume lo hi := (hk.continuousOn.mul cn).intervalIntegrable_of_Icc order
  have i2 : IntervalIntegrable (fun r => k r*Wsq r) volume lo hi := (hk.mul hW).intervalIntegrable lo hi
  rw [Real.dist_eq, ← intervalIntegral.integral_sub i1 i2]
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hxi : x ∈ Icc lo hi := Ioc_subset_Icc_self ((uIoc_of_le order) ▸ hx)
  rw [← mul_sub,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul (bd x hxi) (density_approx (hs x (shell hxi)) he1).2 (abs_nonneg _) hK).trans_eq (by ring)


private theorem mass_deriv (U : ℝ → ℝ → ℂ) (S : ℝ)
    (hc : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Ioi S ×ˢ Icc (1:ℝ) 2))
    (htc : ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => U t p.2) p.1) (Ioi S ×ˢ Icc (1:ℝ) 2))
    (hd : ∀ t, S < t → ∀ x, x ∈ Icc (1:ℝ) 2 → DifferentiableAt ℝ (fun u => U u x) t) (s : ℝ) (hs : S+1<s) :
    HasDerivAt (mass U) (∫ x in lo..hi, timeRow U s x) s := by
  let F (t x : ℝ) := w x*n (U t x)
  let D (t x : ℝ) := timeRow U t x
  have wc := cweights.1
  have cq : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Ioi S ×ˢ Icc (1:ℝ) 2) := by
    unfold D timeRow dn
    fun_prop
  have cf : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioi S ×ˢ Icc (1:ℝ) 2) := by
    unfold F n
    fun_prop
  have maps (t : ℝ) (hst : S<t) : MapsTo (fun x : ℝ => (t,x)) (Icc lo hi) (Ioi S ×ˢ Icc (1:ℝ) 2) :=
    fun _ hx => ⟨hst,shell hx⟩
  have cc (t : ℝ) (hst : S<t) : ContinuousOn (F t) (Icc lo hi) := cf.comp (continuous_const.prodMk continuous_id).continuousOn (maps t hst)
  have cd (t : ℝ) (hst : S<t) : ContinuousOn (D t) (Icc lo hi) := cq.comp (continuous_const.prodMk continuous_id).continuousOn (maps t hst)
  have region : (Icc (s-1) (s+1)) ×ˢ Icc lo hi ⊆ Ioi S ×ˢ Icc (1:ℝ) 2 := fun p hp => ⟨show S<p.1 by linarith [hp.1.1],shell hp.2⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact ((Icc (s-1) (s+1)) ×ˢ (Icc lo hi))).exists_bound_of_continuousOn (cq.mono region)
  have meas {g : ℝ → ℝ} (h : ContinuousOn g (Icc lo hi)) :
      AEStronglyMeasurable g (volume.restrict (Ι lo hi)) := by
    rw [uIoc_of_le order]
    exact (h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have maj : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι lo hi → ∀ t ∈ Metric.ball s 1, ‖D t x‖ ≤ C := by
    apply Eventually.of_forall
    intro x hx t ht
    have hxt : x ∈ Icc lo hi := Ioc_subset_Icc_self ((uIoc_of_le order) ▸ hx)
    rw [Metric.mem_ball,Real.dist_eq, abs_lt] at ht
    exact hC (t,x) ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,hxt⟩
  have der : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι lo hi → ∀ t ∈ Metric.ball s 1,
      HasDerivAt (fun u => F u x) (D t x) t :=
    Eventually.of_forall fun x hx t hball => (n_deriv (hd t (by rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hball; linarith [hball.1]) x (shell (Ioc_subset_Icc_self ((uIoc_of_le order) ▸ hx)))).hasDerivAt).const_mul (w x)
  have hs0 : S<s := by linarith
  have hmeas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) (volume.restrict (Ι lo hi)) :=
    (lt_mem_nhds hs0).mono fun t ht => meas (cc t ht)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) (μ := volume)
    (s := Metric.ball s 1) (Metric.ball_mem_nhds s one_pos)
    hmeas
    ((cc s hs0).intervalIntegrable_of_Icc order) (meas (cd s hs0)) maj
    (continuous_const.intervalIntegrable ..) der).2

private theorem remflux_bound (U : ℝ → ℝ → ℂ) (e a v : ℝ → ℝ) (C : ℝ)
    (hc : ∀ᶠ s : ℝ in atTop, ContinuousOn (U s) (Icc lo hi) ∧ ContinuousOn (deriv (U s)) (Icc lo hi))
    (hv : ∀ᶠ s : ℝ in atTop, 0 ≤ v s)
    (hiu : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, v s*|(U s x).im| ≤ a s)
    (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, ‖U s x - (bubble x : ℂ)‖ ≤ e s)
    (hb : ∀ᶠ s : ℝ in atTop, (∫ x in lo..hi, ‖deriv (U s) x‖^2) ≤ C) :
    ∃ K : ℝ, ∀ᶠ s : ℝ in atTop, |v s*(∫ x in lo..hi, remflux (U s) x)| ≤ K*a s := by
  obtain ⟨K,hK,kb⟩ := bounded_weight cweights.2.2.1
  obtain ⟨L,hL,lb⟩ := bounded_weight cweights.2.2.2
  let k := 2*L+2*K
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨2*(k+k*C),?_⟩
  filter_upwards [hu,hiu,hb,hc,he.eventually_le_const (by norm_num : (0:ℝ)<1),hv]
    with s uBound iBound gradBound space e1 s0
  have a0 := (mul_nonneg s0 (abs_nonneg _)).trans (iBound 1 ⟨le_rfl,by norm_num⟩)
  have reg : ContinuousOn (remflux (U s)) (Icc lo hi) := by
    have cf := cweights.2.2.1; have cfd := cweights.2.2.2
    obtain ⟨h1,h2⟩ := space; unfold remflux; fun_prop
  let G (x : ℝ) := k + k * ‖deriv (U s) x‖^2
  have gCont : ContinuousOn G (Icc lo hi) := by dsimp [G]; exact continuousOn_const.add (continuousOn_const.mul (space.2.norm.pow 2))
  have mag (x : ℝ) (hx : x ∈ Icc lo hi) : |v s*remflux (U s) x| ≤ (2*a s)*G x := by
    have zu := (Complex.abs_re_le_norm (U s x)).trans (density_approx (uBound x (shell hx)) e1).1
    have av : |(deriv (U s) x).re| ≤ ‖deriv (U s) x‖ := Complex.abs_re_le_norm _
    have E : |fd x * (U s x).re + 2*f x*(deriv (U s) x).re| ≤ G x := by
      apply (abs_add_le _ _).trans
      simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ L*2 + (2*K)*‖deriv (U s) x‖ := add_le_add (mul_le_mul (lb x hx) zu (abs_nonneg _) hL)
          (mul_le_mul (mul_le_mul_of_nonneg_left (kb x hx) (by norm_num))
            av (abs_nonneg _) (by positivity))
        _ ≤ G x := by
          dsimp [G,k]
          have hsq := sq_nonneg (‖deriv (U s) x‖-1)
          nlinarith only [mul_nonneg hK hsq, mul_nonneg hK (sq_nonneg ‖deriv (U s) x‖),
            mul_nonneg hL (sq_nonneg ‖deriv (U s) x‖),hK]
    rw [remflux, abs_mul, abs_mul, abs_mul, abs_of_nonneg s0, abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ = (2*(v s*|(U s x).im|))*|fd x*(U s x).re+2*f x*(deriv (U s) x).re| := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (iBound x (shell hx)) (by norm_num)) E (abs_nonneg _) (by positivity)
  have Gint : (∫ x in lo..hi, G x) ≤ k + k*C := by
    unfold G
    have i2 : IntervalIntegrable (fun x => k*‖deriv (U s) x‖^2) volume lo hi :=
      (continuousOn_const.mul (space.2.norm.pow 2)).intervalIntegrable_of_Icc order
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable ..) i2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,smul_eq_mul]
    have kg := mul_le_mul_of_nonneg_left gradBound hk
    dsimp [hi,lo] at *
    linarith
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ x in lo..hi, |v s*remflux (U s) x| := intervalIntegral.abs_integral_le_integral_abs order
    _ ≤ ∫ x in lo..hi, (2*a s)*G x := intervalIntegral.integral_mono_on order
      ((continuousOn_const.mul reg).abs.intervalIntegrable_of_Icc order) ((continuousOn_const.mul gCont).intervalIntegrable_of_Icc order) mag
    _ ≤ (2*a s)*(k+k*C) := by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left Gint (by positivity)
    _ = _ := by ring

private theorem remflux_limit (U : ℝ → ℝ → ℂ) (e a : ℝ → ℝ) (C : ℝ)
    (hc : ∀ᶠ s : ℝ in atTop, ContinuousOn (U s) (Icc lo hi) ∧ ContinuousOn (deriv (U s)) (Icc lo hi))
    (ha : Tendsto a atTop (𝓝 0))
    (hiu : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, s*|(U s x).im| ≤ a s)
    (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, ‖U s x - (bubble x : ℂ)‖ ≤ e s)
    (hb : ∀ᶠ s : ℝ in atTop, (∫ x in lo..hi, ‖deriv (U s) x‖^2) ≤ C) :
    Tendsto (fun s => s*(∫ x in lo..hi, remflux (U s) x)) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := remflux_bound U e a id C hc (eventually_ge_atTop 0) hiu he hu hb
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hK
  simpa using ha.const_mul K

private theorem residual_limit (U : ℝ → ℝ → ℂ) (e z b : ℝ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, ‖U s x - (bubble x : ℂ)‖ ≤ e s)
    (hz : Tendsto z atTop (𝓝 0))
    (hf : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, s*‖complexRadialRenormalizedResidual U (b s) 0 s x‖ ≤ z s) :
    Tendsto (fun s => s*(∫ x in lo..hi, residualRow U (b s) s x)) atTop (𝓝 0) := by
  obtain ⟨K,hK,kb⟩ := bounded_weight cweights.1
  have upper : Tendsto (fun s => (4*K*z s)*|hi-lo|) atTop (𝓝 0) := by simpa using (hz.const_mul (4*K)).mul_const |hi-lo|
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  change Tendsto (fun s => |s * _|) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ upper
  filter_upwards [hu,hf,he.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (0:ℝ)] with s us fs e1 s0
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hxi : x ∈ Icc lo hi := Ioc_subset_Icc_self ((uIoc_of_le order) ▸ hx)
  let F := complexRadialRenormalizedResidual U (b s) 0 s x
  have jj : |j (U s x) F| ≤ ‖U s x‖*‖F‖ := by
    have h := Complex.abs_im_le_norm ((starRingEnd ℂ (U s x))*F)
    simpa only [j, Complex.mul_im, Complex.conj_im, Complex.conj_re, norm_mul,Complex.norm_conj,
      neg_mul,← sub_eq_add_neg] using h
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg s0]
  change s*|2*w x*j (U s x) F| ≤ _
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ s * ((2*K)*(2*‖F‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (kb x hxi) (by norm_num))
        (jj.trans (mul_le_mul_of_nonneg_right (density_approx (us x (shell hxi)) e1).1 (norm_nonneg _)))
        (abs_nonneg _) (by positivity)) s0
    _ = (4*K)*(s*‖F‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (fs x (shell hxi)) (by positivity)


private theorem projection_integrable (U : ℝ → ℝ → ℂ) (b s : ℝ)
    (hU : ContinuousOn (U s) (Icc lo hi)) (hV : ContinuousOn (deriv (U s)) (Icc lo hi))
    (hW : ContinuousOn (deriv (deriv (U s))) (Icc lo hi)) (hT : ContinuousOn (fun r => deriv (fun t => U t r) s) (Icc lo hi)) :
    IntervalIntegrable (residualRow U b s) volume lo hi := by
  have e (x : ℝ) : residualRow U b s x = timeRow U s x +
      w x * (b * (n (U s x) + x*dn (U s x) (deriv (U s) x))) +
      2*w x*(j (U s x) (deriv (deriv (U s)) x) + (2/x)*j (U s x) (deriv (U s) x)) := by
    have eq : (2/(x:ℂ)) = ((2/x : ℝ):ℂ) := by push_cast; rfl
    simp only [residualRow,timeRow, complexRadialRenormalizedResidual, complexRadialHartreeNonlinearity,
      complexRadialLaplacian,complexRadialDilation,eq,j,n,dn,Complex.add_im,Complex.add_re,
      Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.ofReal_zero,Complex.zero_im,Complex.zero_re,Complex.div_ofNat_re,Complex.div_ofNat_im]
    ring
  apply ContinuousOn.intervalIntegrable_of_Icc order
  change ContinuousOn (fun x => residualRow U b s x) _
  simp only [e]
  have wc := cweights.1
  unfold timeRow j n dn
  fun_prop (discharger := intro x hx; linarith [(shell hx).1])

private theorem balance_late (U : ℝ → ℝ → ℂ) (S : ℝ)
    (hc : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Ioi S ×ˢ Icc (1:ℝ) 2))
    (ht : ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => U t p.2) p.1) (Ioi S ×ˢ Icc (1:ℝ) 2))
    (hd : ∀ t, S<t → ∀ x, x ∈ Icc (1:ℝ) 2 → DifferentiableAt ℝ (fun u => U u x) t)
    (hr : ∀ᶠ s : ℝ in atTop, (∀ x ∈ Icc (1:ℝ) 2, DifferentiableAt ℝ (U s) x ∧ DifferentiableAt ℝ (deriv (U s)) x) ∧
      ContinuousOn (deriv (deriv (U s))) (Icc (1:ℝ) 2))
    : ∀ᶠ s : ℝ in atTop, DifferentiableAt ℝ (mass U) s ∧
        deriv (mass U) s + ((2/3:ℝ)/s)*(∫ r in lo..hi, transport (U s) r) +
        ((∫ r in lo..hi, remflux (U s) r) - ∫ r in lo..hi, residualRow U ((2/3:ℝ)/s) s r) = 0 := by
  have hs : ∀ᶠ s : ℝ in atTop, ContinuousOn (U s) (Icc lo hi) ∧ ContinuousOn (deriv (U s)) (Icc lo hi) :=
    hr.mono fun _ hh => ⟨fun x hx => (hh.1 x (shell hx)).1.continuousAt.continuousWithinAt,
      fun x hx => (hh.1 x (shell hx)).2.continuousAt.continuousWithinAt⟩
  have ht' (s : ℝ) (hs0 : S<s) : ContinuousOn (fun r => deriv (fun t => U t r) s) (Icc lo hi) :=
    ht.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs0,shell hx⟩)
  have wc := cweights.1; have wdc := cweights.2.1
  filter_upwards [hr,hs,eventually_gt_atTop (S+1)] with s h space hsl
  have hs0 : S<s := by linarith
  refine ⟨(mass_deriv U S hc ht hd s hsl).differentiableAt,?_⟩
  rw [(mass_deriv U S hc ht hd s hsl).deriv]
  apply balance U ((2/3:ℝ)/s) s (fun x hx => h.1 x (shell hx))
  · exact projection_integrable U _ s space.1 space.2 (h.2.mono fun _ hx => shell hx) (ht' s hs0)
  · have hs₁ := space.1; have hs₂ := ht' s hs0
    apply ContinuousOn.intervalIntegrable_of_Icc order
    unfold timeRow dn
    fun_prop
  · have hs₁ := space.1
    apply ContinuousOn.intervalIntegrable_of_Icc order
    unfold transport n
    fun_prop
  · have hs₁ := space.1; have hs₂ := space.2
    have f₁ := cweights.2.2.1; have f₂ := cweights.2.2.2
    apply ContinuousOn.intervalIntegrable_of_Icc order
    unfold remflux
    fun_prop


/-- A regular candidate on the frozen clock cannot have all three properties:
uniform approach to W on the observation shell, o(1/s) imaginary amplitude,
and an o(1/s) physical residual there, with bounded local radial energy.
The statement takes no normalized phase jet, asymptotic shape, or phase equation
as a hypothesis. -/
theorem frozen_mass_obstruction_late (U : ℝ → ℝ → ℂ) (S : ℝ)
    (hc : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Ioi S ×ˢ Icc (1:ℝ) 2))
    (ht : ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => U t p.2) p.1) (Ioi S ×ˢ Icc (1:ℝ) 2))
    (hd : ∀ t, S<t → ∀ x, x ∈ Icc (1:ℝ) 2 → DifferentiableAt ℝ (fun u => U u x) t)
    (hr : ∀ᶠ s : ℝ in atTop, (∀ x ∈ Icc (1:ℝ) 2, DifferentiableAt ℝ (U s) x ∧ DifferentiableAt ℝ (deriv (U s)) x) ∧
      ContinuousOn (deriv (deriv (U s))) (Icc (1:ℝ) 2))
    (C : ℝ) (hg : ∀ᶠ s : ℝ in atTop, (∫ x in (5/4:ℝ)..(7/4:ℝ), ‖deriv (U s) x‖^2) ≤ C)
    (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, ‖U s x - (bubble x : ℂ)‖ ≤ e s)
    (z : ℝ → ℝ) (hz : Tendsto z atTop (𝓝 0))
    (hf : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2,
      s*‖complexRadialRenormalizedResidual U ((2/3:ℝ)/s) 0 s x‖ ≤ z s) :
    ¬ ∃ a : ℝ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, s*|(U s x).im| ≤ a s := by
  rintro ⟨a,ha,hiu⟩
  let b := fun s : ℝ => (2/3:ℝ)/s
  let D := fun s : ℝ => ∫ x in lo..hi, transport (U s) x
  let J := fun s : ℝ => ∫ x in lo..hi, remflux (U s) x
  let F := fun s : ℝ => ∫ x in lo..hi, residualRow U (b s) s x
  have hs : ∀ᶠ s : ℝ in atTop, ContinuousOn (U s) (Icc lo hi) ∧ ContinuousOn (deriv (U s)) (Icc lo hi) :=
    hr.mono fun _ hh => ⟨fun x hx => (hh.1 x (shell hx)).1.continuousAt.continuousWithinAt,
      fun x hx => (hh.1 x (shell hx)).2.continuousAt.continuousWithinAt⟩
  have wc := cweights.1; have wdc := cweights.2.1
  have hMass := moment_limit U e w wc (hs.mono fun _ h => h.1) he hu
  have hD := moment_limit U e (fun x => -(x*wd x)) ((continuous_id.mul wdc).neg)
    (hs.mono fun _ h => h.1) he hu
  have hJ := remflux_limit U e a C hs ha hiu he hu hg
  have hF := residual_limit U e z b he hu hz hf
  have hE : Tendsto (fun s => s*(J s - F s)) atTop (𝓝 0) := by
    simpa only [mul_sub,sub_zero] using hJ.sub hF
  apply weak_test_exact_inverse_clock_precludes_limit (mass U) D (fun s => J s - F s)
    (by norm_num : 0 < (2/3:ℝ)) dnegative.ne _ _ hD hE _ hMass
  · exact (balance_late U S hc ht hd hr).mono fun _ h => h.1
  · exact (balance_late U S hc ht hd hr).mono fun _ h => h.2

/-- In particular the obstruction applies to globally defined time regularity. -/
theorem frozen_mass_obstruction (U : ℝ → ℝ → ℂ)
    (hc : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (univ ×ˢ Icc (1:ℝ) 2))
    (ht : ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => U t p.2) p.1) (univ ×ˢ Icc (1:ℝ) 2))
    (hd : ∀ t x, x ∈ Icc (1:ℝ) 2 → DifferentiableAt ℝ (fun u => U u x) t)
    (hr : ∀ᶠ s : ℝ in atTop, (∀ x ∈ Icc (1:ℝ) 2, DifferentiableAt ℝ (U s) x ∧ DifferentiableAt ℝ (deriv (U s)) x) ∧
      ContinuousOn (deriv (deriv (U s))) (Icc (1:ℝ) 2))
    (C : ℝ) (hg : ∀ᶠ s : ℝ in atTop, (∫ x in (5/4:ℝ)..(7/4:ℝ), ‖deriv (U s) x‖^2) ≤ C)
    (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, ‖U s x - (bubble x : ℂ)‖ ≤ e s)
    (z : ℝ → ℝ) (hz : Tendsto z atTop (𝓝 0))
    (hf : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2,
      s*‖complexRadialRenormalizedResidual U ((2/3:ℝ)/s) 0 s x‖ ≤ z s) :
    ¬ ∃ a : ℝ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, s*|(U s x).im| ≤ a s := by
  have subset : Ioi (0:ℝ) ×ˢ Icc (1:ℝ) 2 ⊆ univ ×ˢ Icc (1:ℝ) 2 := fun p hp => ⟨mem_univ _,hp.2⟩
  exact frozen_mass_obstruction_late U 0 (hc.mono subset) (ht.mono subset) (fun t _ => hd t)
    hr C hg e he hu z hz hf

/-- The imaginary amplitude has no integrable time majorant on any final
half-line. Pointwise decay of the Hessian error is not needed in this version. -/
theorem frozen_mass_obstruction_L1 (U : ℝ → ℝ → ℂ) (S : ℝ)
    (hc : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Ioi S ×ˢ Icc (1:ℝ) 2))
    (ht : ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => U t p.2) p.1) (Ioi S ×ˢ Icc (1:ℝ) 2))
    (hd : ∀ t, S<t → ∀ x, x ∈ Icc (1:ℝ) 2 → DifferentiableAt ℝ (fun u => U u x) t)
    (hr : ∀ᶠ s : ℝ in atTop, (∀ x ∈ Icc (1:ℝ) 2, DifferentiableAt ℝ (U s) x ∧ DifferentiableAt ℝ (deriv (U s)) x) ∧
      ContinuousOn (deriv (deriv (U s))) (Icc (1:ℝ) 2))
    (C : ℝ) (hg : ∀ᶠ s : ℝ in atTop, (∫ x in (5/4:ℝ)..(7/4:ℝ), ‖deriv (U s) x‖^2) ≤ C)
    (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, ‖U s x - (bubble x : ℂ)‖ ≤ e s)
    (z : ℝ → ℝ) (hz : Tendsto z atTop (𝓝 0))
    (hf : ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2,
      s*‖complexRadialRenormalizedResidual U ((2/3:ℝ)/s) 0 s x‖ ≤ z s) :
    ¬ ∃ (a : ℝ → ℝ) (T : ℝ), IntegrableOn a (Ici T) ∧
      ∀ᶠ s : ℝ in atTop, ∀ x ∈ Icc (1:ℝ) 2, |(U s x).im| ≤ a s := by
  rintro ⟨a,T,ha,hiu⟩
  let D := fun s : ℝ => ∫ x in lo..hi, transport (U s) x
  let J := fun s : ℝ => ∫ x in lo..hi, remflux (U s) x
  let F := fun s : ℝ => ∫ x in lo..hi, residualRow U ((2/3:ℝ)/s) s x
  let d := ∫ x in lo..hi, -(x*wd x)*Wsq x
  have neg : d < 0 := dnegative
  have hs : ∀ᶠ s : ℝ in atTop, ContinuousOn (U s) (Icc lo hi) ∧ ContinuousOn (deriv (U s)) (Icc lo hi) :=
    hr.mono fun _ hh => ⟨fun x hx => (hh.1 x (shell hx)).1.continuousAt.continuousWithinAt,
      fun x hx => (hh.1 x (shell hx)).2.continuousAt.continuousWithinAt⟩
  have hMass := moment_limit U e w cweights.1 (hs.mono fun _ h => h.1) he hu
  have hD : Tendsto D atTop (𝓝 d) := moment_limit U e (fun x => -(x*wd x)) ((continuous_id.mul cweights.2.1).neg)
    (hs.mono fun _ h => h.1) he hu
  have hF : Tendsto (fun s => s*F s) atTop (𝓝 0) := residual_limit U e z _ he hu hz hf
  obtain ⟨K, boundJ⟩ := remflux_bound U e a (fun _ => 1) C hs (Eventually.of_forall fun _ => zero_le_one)
    (by simpa only [one_mul] using hiu) he hu hg
  have hJ : ∀ᶠ s in atTop, |J s| ≤ K*a s := by simpa only [one_mul,J] using boundJ
  have eq := balance_late U S hc ht hd hr
  apply IntegrableDriftObstruction.integrable_tail_precludes_log_drift (mass U) (fun s => K*a s)
    _ (-d/6) (by linarith) hMass (eq.mono fun _ h => h.1) ⟨T,ha.const_mul K⟩
  filter_upwards [eq,hJ,hD.eventually_lt_const (show d < d/2 by linarith),
    hF.eventually_const_lt (show d/6 < 0 by linarith),eventually_gt_atTop (0:ℝ)] with s hbal bound ds fs pos
  have bal : deriv (mass U) s + ((2/3:ℝ)/s)*D s + (J s-F s) = 0 := hbal.2
  have drift : (-d/6)/s ≤ -(((2/3:ℝ)/s)*D s) + F s := by
    apply (div_le_iff₀ pos).mpr
    have cancel : ((2/3:ℝ)/s*D s)*s = (2/3:ℝ)*D s := by field_simp; all_goals ring
    rw [add_mul,neg_mul,cancel,mul_comm (F s) s]
    linarith
  linarith [le_trans (le_abs_self (J s)) bound]

#print axioms frozen_mass_obstruction_L1
#print axioms frozen_mass_obstruction_late
#print axioms frozen_mass_obstruction

end HBL.TypeIIDynamicSelection.MassShellObstruction
