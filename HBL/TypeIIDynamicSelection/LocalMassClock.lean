import HBL.TypeIIDynamicSelection.LocalFirstMassCrossing
import HBL.TypeIIDynamicSelection.ImplicitMassRadius
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A single calibrated regular mass crossing gives a genuine moving clock,
with universal speed bounds on a nonempty backward interval. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.LocalMassClock
open FirstMassRadius LocalFirstMassCrossing DynamicMassRadius

def defect (F : ℝ→ℝ→ℂ) (K t r : ℝ) : ℝ := massInside F t r-K*r^2

def localClock (F e : ℝ → ℝ → ℂ) (K τ l : ℝ) : Prop :=
  ∃ a d B : ℝ, a<τ ∧ 0<d ∧ d<l ∧ l<B ∧
    let ρ := firstRoot (defect F K) d B
    ρ τ=l ∧ ContinuousOn ρ (Icc a τ) ∧
    (∀ t∈Icc a τ, defect F K t d<0 ∧ 0<defect F K t B ∧ ρ t∈Ioc d B ∧
      massInside F t (ρ t)=K*(ρ t)^2 ∧ transverse K F t (ρ t)<0 ∧
      √(ρ t)/2<effectiveFlux F e t (ρ t)/transverse K F t (ρ t) ∧
      effectiveFlux F e t (ρ t)/transverse K F t (ρ t)<2*√(ρ t)) ∧
    (∀ s t, a≤s → s<t → t≤τ →
      √(ρ t)+(t-s)/2≤√(ρ s) ∧ √(ρ s)≤√(ρ t)+2*(t-s))

theorem localClock_of_calibration {F e : ℝ→ℝ→ℂ} {K τ l : ℝ}
    (cf : Continuous (fun p : ℝ×ℝ => F p.1 p.2))
    (cj : Continuous (fun p : ℝ×ℝ => effectiveFlux F e p.1 p.2))
    (reg : ∀ t r, DifferentiableAt ℝ (fun p : ℝ×ℝ => massInside F p.1 p.2) (t,r) ∧
      HasDerivAt (fun s => massInside F s r) (-2*effectiveFlux F e t r) t)
    (hl : 0<l) (mass : massInside F τ l=K*l^2) (hd : transverse K F τ l<0)
    (low : √l/2<effectiveFlux F e τ l/transverse K F τ l)
    (high : effectiveFlux F e τ l/transverse K F τ l<2*√l) : localClock F e K τ l := by
  let H := defect F K
  let J := fun (p : ℝ×ℝ) => effectiveFlux F e p.1 p.2/transverse K F p.1 p.2
  have slice (t : ℝ) : Continuous (F t) := cf.comp (continuous_const.prodMk continuous_id)
  have cden : Continuous (fun p : ℝ×ℝ => transverse K F p.1 p.2) :=
    (continuous_const.mul continuous_snd).sub (cf.norm.pow 2)
  have cJ : ContinuousAt J (τ,l) := cj.continuousAt.div cden.continuousAt hd.ne
  have cH : Continuous (fun p : ℝ×ℝ => H p.1 p.2) :=
    (show Differentiable ℝ (fun p : ℝ×ℝ => massInside F p.1 p.2) from fun p => (reg p.1 p.2).1).continuous.sub
      (continuous_const.mul (continuous_snd.pow 2))
  have dH (t r : ℝ) : deriv (H t) r= -transverse K F t r := by
    have dr := (radial_mass_derivative (R:=r) (slice t)).sub (((hasDerivAt_id r).pow 2).const_mul K)
    apply HasDerivAt.deriv
    apply dr.congr_deriv
    unfold transverse
    dsimp
    ring
  let P := fun t r => transverse K F t r<0 ∧ √r/2<J (t,r) ∧ J (t,r)<2*√r
  have cs : Continuous (fun p : ℝ×ℝ => √p.2) := Real.continuous_sqrt.comp continuous_snd
  have nD := (cden.tendsto (τ,l)).eventually (Iio_mem_nhds hd)
  have nL : ∀ᶠ p : ℝ×ℝ in 𝓝 (τ,l), √p.2/2<J p :=
    ((cs.div_const 2).continuousAt.eventually_lt cJ low)
  have nU : ∀ᶠ p : ℝ×ℝ in 𝓝 (τ,l), J p<2*√p.2 :=
    cJ.eventually_lt ((continuous_const.mul cs).continuousAt) high
  have near : ∀ᶠ p : ℝ×ℝ in 𝓝 (τ,l), 0<deriv (H p.1) p.2 ∧ P p.1 p.2 := by
    filter_upwards [nD,nL,nU] with p hd' hl' hu'
    exact ⟨dH p.1 p.2 ▸ neg_pos.mpr hd',hd',hl',hu'⟩
  obtain ⟨a,d,B,ha,hpd,hdl,hlb,endpt,hc,hclock⟩ := persistent_first_crossing cH hl (sub_eq_zero.mpr mass) near
  let ρ := firstRoot H d B
  have level (t : ℝ) (ht : t∈Icc a τ) : massInside F t (ρ t)=K*(ρ t)^2 :=
    sub_eq_zero.mp (hclock t ht).2.2.2.1
  refine ⟨a,d,B,ha,hpd,hdl,hlb,endpt,hc,?_,?_⟩
  · intro t ht
    have h := hclock t ht
    exact ⟨h.1,h.2.1,h.2.2.1,level t ht,h.2.2.2.2⟩
  · intro s t has hst htτ
    have inc : Icc s t ⊆ Icc a τ := Icc_subset_Icc has htτ
    have on {x : ℝ} (hx : x∈Ioo s t) : x∈Icc a τ := inc ⟨hx.1.le,hx.2.le⟩
    have lev {x : ℝ} (hx : x∈Ioo s t) : ∀ᶠ y in 𝓝 x, massInside F y (ρ y)=K*(ρ y)^2 :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) (fun y hy => level y (on hy))
    have regρ (x : ℝ) (hx : x∈Ioo s t) : DifferentiableAt ℝ ρ x :=
      mass_radius_differentiableAt (slice x) (reg x (ρ x)).1
        ((hc.mono inc x ⟨hx.1.le,hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2))
        (lev hx) (hclock x (on hx)).2.2.2.2.1.ne
    obtain ⟨lb,ub⟩ := mass_radius_window (K:=K) (c:=1/2) (C:=2) (e:=e) hst (hc.mono inc)
      (fun x hx => hpd.trans (hclock x (on hx)).2.2.1.1)
      (fun x hx => ⟨slice x,(reg x (ρ x)).1,regρ x hx⟩)
      (fun x _ => (reg x (ρ x)).2) (fun x hx => level x (on hx))
      (fun x hx => (hclock x (on hx)).2.2.2.2.1.ne)
      (fun x hx => ⟨by linarith only [(hclock x (on hx)).2.2.2.2.2.1],
          (hclock x (on hx)).2.2.2.2.2.2.le⟩)
    exact ⟨by linarith only [lb],ub⟩

#print axioms localClock_of_calibration
end HBL.TypeIIDynamicSelection.LocalMassClock
