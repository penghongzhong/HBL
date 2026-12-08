import HBL.MonopoleComplexResidual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! The real outer equation in the time-to-blowup variable τ=T−t.
The potential is evaluated on the supplied full field, including its core.
All differential calculations are local at a positive physical radius. -/

noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.AnnularOuterCorrection

def radialLap (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + (2/r) * deriv f r

def core (a r : ℝ) : ℝ := (r^2+a) ^ (-(1/2) : ℝ)
private def coreSlope (a r : ℝ) : ℝ := -r * (r^2+a) ^ (-(3/2) : ℝ)
private def coreSecond (a r : ℝ) : ℝ :=
  -(r^2+a) ^ (-(3/2) : ℝ) + 3*r^2*(r^2+a) ^ (-(5/2) : ℝ)

private theorem base_pow_deriv (a p : ℝ) {r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    HasDerivAt (fun x : ℝ => (x^2+a)^p)
      (p*(r^2+a)^(p-1)*(2*r)) r := by
  have hh : HasDerivAt (fun x : ℝ => x*x+a) (1*r+r*1) r :=
    ((hasDerivAt_id r).mul (hasDerivAt_id r)).add_const a
  have hb : HasDerivAt (fun x : ℝ => x^2+a) (2*r) r := by
    simpa only [pow_two, two_mul, one_mul, mul_one] using hh
  apply (hb.rpow_const (p:=p) (Or.inl (show r^2+a ≠ 0 by positivity))).congr_deriv
  ring

private theorem core_deriv {a r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    HasDerivAt (core a) (coreSlope a r) r := by
  apply (base_pow_deriv a (-(1/2)) hr ha).congr_deriv
  unfold coreSlope
  norm_num
  ring

private theorem slope_deriv {a r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    HasDerivAt (coreSlope a) (coreSecond a r) r := by
  have h := (hasDerivAt_id r).neg.mul (base_pow_deriv a (-(3/2)) hr ha)
  apply h.congr_deriv
  unfold coreSecond
  norm_num
  ring

theorem regularized_coulomb_radial_lap {a r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    radialLap (core a) r = -3*a*(r^2+a)^(-(5/2) : ℝ) := by
  have he : deriv (core a) =ᶠ[𝓝 r] coreSlope a := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (core_deriv hx ha).deriv
  have hpow : (r^2+a)^(-(3/2) : ℝ) = (r^2+a)^(-(5/2) : ℝ)*(r^2+a) := by
    convert Real.rpow_add_one (show r^2+a ≠ 0 by positivity) (-(5/2) : ℝ) using 1
    norm_num
  rw [radialLap, ((slope_deriv hr ha).congr_of_eventuallyEq he).deriv,
    (core_deriv hr ha).deriv, coreSlope, coreSecond, hpow]
  first | solve | field_simp | (field_simp; ring)

theorem zero_core_eq_inv {r : ℝ} (hr : 0 < r) : core 0 r = r⁻¹ := by
  rw [core,add_zero,Real.rpow_neg (sq_nonneg r),← Real.sqrt_eq_rpow,Real.sqrt_sq hr.le]

def realField (D : ℝ → ℝ) (τ r : ℝ) : ℝ :=
  τ * (D r + core (τ^4) r - core 0 r)

def imagField (h K : ℝ → ℝ) (τ r : ℝ) : ℝ := h r + τ^2*K r

theorem realField_lap (D : ℝ → ℝ) (τ : ℝ) {r : ℝ} (hr : 0 < r)
    (hD : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ D x)
    (hDD : DifferentiableAt ℝ (deriv D) r) :
    radialLap (realField D τ) r =
      τ*(radialLap D r - 3*τ^4*(r^2+τ^4)^(-(5/2) : ℝ)) := by
  have ha : 0 ≤ τ^4 := by positivity
  have hfirst (x : ℝ) (hx : 0 < x) :
      HasDerivAt (realField D τ) (τ*(deriv D x + coreSlope (τ^4) x - coreSlope 0 x)) x :=
    (((hD x hx).hasDerivAt.add (core_deriv hx ha)).sub (core_deriv hx le_rfl)).const_mul τ
  have he : deriv (realField D τ) =ᶠ[𝓝 r]
      fun x => τ*(deriv D x + coreSlope (τ^4) x - coreSlope 0 x) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (hfirst x hx).deriv
  have hsec := (((hDD.hasDerivAt.add (slope_deriv hr ha)).sub
    (slope_deriv (a:=0) hr le_rfl)).const_mul τ).congr_of_eventuallyEq he
  have hL (a : ℝ) (h : 0 ≤ a) :
      coreSecond a r + 2/r * coreSlope a r = -3*a*(r^2+a)^(-(5/2) : ℝ) := by
    have he' : deriv (core a) =ᶠ[𝓝 r] coreSlope a := by
      filter_upwards [Ioi_mem_nhds hr] with x hx using (core_deriv hx h).deriv
    simpa only [radialLap, ((slope_deriv hr h).congr_of_eventuallyEq he').deriv,
      (core_deriv hr h).deriv] using regularized_coulomb_radial_lap hr h
  rw [radialLap,hsec.deriv,(hfirst r hr).deriv,radialLap]
  have hzero := hL 0 le_rfl
  simp only [mul_zero,zero_mul] at hzero
  linear_combination τ * (hL (τ^4) ha) - τ * hzero

/-- Real part of i∂ₜu+Δu+N(u) on the outer annulus. The first term has positive
sign since τ=T−t. The full radial field supplies the Hartree density. -/
def realResidual (full : ℝ → ℝ → ℂ) (D h K : ℝ → ℝ) (τ r : ℝ) : ℝ :=
  deriv (fun σ => imagField h K σ r) τ + radialLap (realField D τ) r +
    HBL.Modulation.Monopole.radialHartreePotential (fun x => ‖full τ x‖^4) r *
      ((realField D τ r)^2+(imagField h K τ r)^2) * realField D τ r

private theorem imag_deriv (h K : ℝ → ℝ) (τ r : ℝ) :
    deriv (fun σ => imagField h K σ r) τ = 2*τ*K r := by
  simp [imagField,mul_assoc]

theorem normalized_realResidual_limit (full : ℝ → ℝ → ℂ) (D h K : ℝ → ℝ)
    {r p₀ : ℝ} (hr : 0 < r) (hD : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ D x)
    (hDD : DifferentiableAt ℝ (deriv D) r)
    (hP : Tendsto (fun τ => HBL.Modulation.Monopole.radialHartreePotential
      (fun x => ‖full τ x‖^4) r) (𝓝[>] 0) (𝓝 p₀)) :
    Tendsto (fun τ => realResidual full D h K τ r / τ) (𝓝[>] 0)
      (𝓝 (2*K r + radialLap D r + p₀*(h r)^2*D r)) := by
  let f : Filter ℝ := 𝓝[>] 0
  have ht : Tendsto (fun τ : ℝ => τ) f (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpow (p : ℝ) : Tendsto (fun τ : ℝ => (r^2+τ^4)^p) f (𝓝 ((r^2)^p)) := by
    have hb : Tendsto (fun τ : ℝ => r^2+τ^4) f (𝓝 (r^2)) := by
      simpa using (tendsto_const_nhds (x:=r^2)).add (ht.pow 4)
    exact (Real.continuousAt_rpow_const _ p (Or.inl (pow_ne_zero 2 hr.ne'))).tendsto.comp hb
  have hA : Tendsto (fun τ : ℝ => D r + core (τ^4) r - core 0 r) f (𝓝 (D r)) := by
    have he := ((tendsto_const_nhds (x:=D r)).add (hpow (-(1/2)))).sub
      (tendsto_const_nhds (x:=(r^2)^(-(1/2) : ℝ)))
    rw [show D r + (r^2)^(-(1/2) : ℝ) - (r^2)^(-(1/2) : ℝ) = D r by ring] at he
    simpa [core] using he
  have hR : Tendsto (fun τ : ℝ => realField D τ r) f (𝓝 0) := by
    simpa [realField] using ht.mul hA
  have hI : Tendsto (fun τ : ℝ => imagField h K τ r) f (𝓝 (h r)) := by
    simpa [imagField] using (tendsto_const_nhds (x:=h r)).add
      ((ht.pow 2).mul (tendsto_const_nhds (x:=K r)))
  have hLap : Tendsto (fun τ : ℝ => 3*τ^4*(r^2+τ^4)^(-(5/2) : ℝ)) f (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(3:ℝ))).mul (ht.pow 4)).mul (hpow (-(5/2)))
  have htotal := ((tendsto_const_nhds (x:=2*K r)).add
    ((tendsto_const_nhds (x:=radialLap D r)).sub hLap)).add
    ((hP.mul ((hR.pow 2).add (hI.pow 2))).mul hA)
  apply Tendsto.congr' _ (by simpa using htotal)
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with τ hτ
  have hne : τ ≠ 0 := ne_of_gt hτ
  rw [realResidual,imag_deriv,realField_lap D τ hr hD hDD]
  unfold realField
  apply (eq_div_iff hne).2
  ring

theorem correction_forced (full : ℝ → ℝ → ℂ) (D h K : ℝ → ℝ)
    {r p₀ : ℝ} (hr : 0 < r) (hD : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ D x)
    (hDD : DifferentiableAt ℝ (deriv D) r)
    (hP : Tendsto (fun τ => HBL.Modulation.Monopole.radialHartreePotential
      (fun x => ‖full τ x‖^4) r) (𝓝[>] 0) (𝓝 p₀))
    (hsmall : Tendsto (fun τ => realResidual full D h K τ r / τ) (𝓝[>] 0) (𝓝 0)) :
    K r = -(radialLap D r + p₀*(h r)^2*D r)/2 := by
  have he := tendsto_nhds_unique (normalized_realResidual_limit full D h K hr hD hDD hP) hsmall
  linarith


/-- Real component of the full physical PDE residual in the variable τ=T−t. -/
def physicalRealResidual (full : ℝ → ℝ → ℂ) (τ r : ℝ) : ℝ :=
  deriv (fun σ => (full σ r).im) τ + radialLap (fun x => (full τ x).re) r +
    (HBL.Modulation.Monopole.complexRadialHartreeNonlinearity (full τ) r).re

/-- At a positive radius only local matching of the time and radial germs is needed.
The nonlocal potential throughout is that of the entire actual field. -/
theorem physical_residual_limit (full : ℝ → ℝ → ℂ) (D h K : ℝ → ℝ)
    {r p₀ : ℝ} (hr : 0 < r) (hD : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ D x)
    (hDD : DifferentiableAt ℝ (deriv D) r)
    (hP : Tendsto (fun τ => HBL.Modulation.Monopole.radialHartreePotential
      (fun x => ‖full τ x‖^4) r) (𝓝[>] 0) (𝓝 p₀))
    (hmatch : ∀ᶠ τ in 𝓝[>] (0:ℝ),
      (fun σ => (full σ r).im) =ᶠ[𝓝 τ] (fun σ => imagField h K σ r) ∧
      (fun x => (full τ x).re) =ᶠ[𝓝 r] realField D τ) :
    Tendsto (fun τ => physicalRealResidual full τ r / τ) (𝓝[>] 0)
      (𝓝 (2*K r + radialLap D r + p₀*(h r)^2*D r)) := by
  apply Tendsto.congr' _ (normalized_realResidual_limit full D h K hr hD hDD hP)
  filter_upwards [hmatch] with τ hτ
  have hi : (full τ r).im = imagField h K τ r := hτ.1.eq_of_nhds
  have hre : (full τ r).re = realField D τ r := hτ.2.eq_of_nhds
  have hn : ‖full τ r‖^2 = (realField D τ r)^2 + (imagField h K τ r)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hi, hre]
    ring
  simp only [physicalRealResidual,realResidual,radialLap,
    HBL.Modulation.Monopole.complexRadialHartreeNonlinearity,
    hτ.1.deriv_eq,hτ.2.deriv_eq,hτ.2.deriv.deriv_eq,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,zero_mul,mul_zero,
    add_zero,sub_zero,hn,hre]

theorem physical_correction_forced (full : ℝ → ℝ → ℂ) (D h K : ℝ → ℝ)
    {r p₀ : ℝ} (hr : 0 < r) (hD : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ D x)
    (hDD : DifferentiableAt ℝ (deriv D) r)
    (hP : Tendsto (fun τ => HBL.Modulation.Monopole.radialHartreePotential
      (fun x => ‖full τ x‖^4) r) (𝓝[>] 0) (𝓝 p₀))
    (hmatch : ∀ᶠ τ in 𝓝[>] (0:ℝ),
      (fun σ => (full σ r).im) =ᶠ[𝓝 τ] (fun σ => imagField h K σ r) ∧
      (fun x => (full τ x).re) =ᶠ[𝓝 r] realField D τ)
    (hsmall : Tendsto (fun τ => physicalRealResidual full τ r / τ) (𝓝[>] 0) (𝓝 0)) :
    K r = -(radialLap D r + p₀*(h r)^2*D r)/2 := by
  have he := tendsto_nhds_unique (physical_residual_limit full D h K hr hD hDD hP hmatch) hsmall
  linarith

#print axioms physical_residual_limit
#print axioms physical_correction_forced
#print axioms regularized_coulomb_radial_lap
#print axioms zero_core_eq_inv
#print axioms realField_lap
#print axioms normalized_realResidual_limit
#print axioms correction_forced
end HBL.TypeIIDynamicSelection.AnnularOuterCorrection
