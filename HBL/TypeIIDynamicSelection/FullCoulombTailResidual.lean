import HBL.TypeIIDynamicSelection.CoulombTailPhysical
import HBL.TypeIIDynamicSelection.ExteriorWeightedResidual
import Mathlib.Analysis.Complex.RealDeriv

/-! Unbounded physical tail of the original complex Hartree residual. Local
field equality is used only for the differential and local cubic factors.
The Riesz integral is always taken on the whole, unmodified field. -/

noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.FullCoulombTailResidual
open HBL.TypeIIDynamicSelection.AnnularOuterCorrection
open HBL.TypeIIDynamicSelection.CoulombTailPhysical
open HBL.TypeIIDynamicSelection.ExteriorWeightedResidual

def truePotential (v : ℝ → ℝ → ℂ) (τ r : ℝ) : ℝ :=
  HBL.Modulation.Monopole.radialHartreePotential (fun ρ => ‖v τ ρ‖^4) r

private def timeRow (τ r : ℝ) : ℝ := deriv (fun σ => tail σ r) τ
private def lapRow (τ : ℝ) : ℝ → ℝ := radialLap (tail τ)
private def sourceRows (T L N : ℝ → ℝ) (x : ℝ) : ℂ :=
  -Complex.I*(T x : ℂ)+(L x : ℂ)+(N x : ℂ)

private theorem sourceRows_bound (T L N : ℝ → ℝ) (x : ℝ) :
    ‖sourceRows T L N x‖ ≤ |T x|+|L x|+|N x| := by
  calc
    _ ≤ ‖-Complex.I*(T x : ℂ)+(L x : ℂ)‖+‖(N x : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖-Complex.I*(T x : ℂ)‖+‖(L x : ℂ)‖)+‖(N x : ℂ)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by simp [Real.norm_eq_abs]

private theorem sourceRows_deriv {T L N : ℝ → ℝ} {r : ℝ}
    (ht : DifferentiableAt ℝ T r) (hl : DifferentiableAt ℝ L r)
    (hn : DifferentiableAt ℝ N r) :
    deriv (sourceRows T L N) r = sourceRows (deriv T) (deriv L) (deriv N) r :=
  ((((ht.hasDerivAt.ofReal_comp).const_mul (-Complex.I)).add
    hl.hasDerivAt.ofReal_comp).add hn.hasDerivAt.ofReal_comp).deriv

private theorem row_smooth (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (tail τ)) r ∧ DifferentiableAt ℝ (timeRow τ) r ∧
    DifferentiableAt ℝ (lapRow τ) r := by
  have h₁ : deriv (tail τ) =ᶠ[𝓝 r] fun x => -τ*x*
      ((x^2+τ^4)^(-(3/2):ℝ)-(x^2)^(-(3/2):ℝ)) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (tail_spatial_derivative hx).deriv
  have h₂ : timeRow τ =ᶠ[𝓝 r] fun x => core (τ^4) x-core 0 x-
      2*τ^4*(x^2+τ^4)^(-(3/2):ℝ) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (tail_time_derivative hx).deriv
  have h₃ : lapRow τ =ᶠ[𝓝 r] fun x => -3*τ^5*(x^2+τ^4)^(-(5/2):ℝ) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using tail_lap hx
  constructor
  · apply DifferentiableAt.congr_of_eventuallyEq _ h₁
    fun_prop (disch := positivity)
  constructor
  · apply DifferentiableAt.congr_of_eventuallyEq _ h₂
    unfold core
    fun_prop (disch := positivity)
  · apply DifferentiableAt.congr_of_eventuallyEq _ h₃
    fun_prop (disch := positivity)

private theorem residual_germ (v : ℝ → ℝ → ℂ) {τ R r : ℝ} (hR : 0 < R) (hr : R < r)
    (hmatch : ∀ᶠ σ in 𝓝 τ, ∀ x, R < x → v σ x = (tail σ x : ℂ)) :
    residual v τ =ᶠ[𝓝 r] sourceRows (timeRow τ) (lapRow τ)
      (fun x => truePotential v τ x*(tail τ x)^3) := by
  have hs : ∀ x, R < x → v τ x = (tail τ x : ℂ) := mem_of_mem_nhds hmatch
  have hspace (x : ℝ) (hx : R < x) :
      deriv (v τ) x = ((deriv (tail τ) x : ℝ) : ℂ) := by
    have hloc : v τ =ᶠ[𝓝 x] fun y => (tail τ y : ℂ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hs y hy
    exact hloc.deriv_eq.trans ((tail_spatial_derivative (τ:=τ) (hR.trans hx)).differentiableAt.hasDerivAt.ofReal_comp.deriv)
  filter_upwards [Ioi_mem_nhds hr] with x hx
  have hx0 := hR.trans hx
  have he : (fun σ => v σ x) =ᶠ[𝓝 τ] fun σ => (tail σ x : ℂ) :=
    hmatch.mono fun _ h => h x hx
  have htime : deriv (fun σ => v σ x) τ = (timeRow τ x : ℂ) :=
    he.deriv_eq.trans ((tail_time_derivative (τ:=τ) hx0).differentiableAt.hasDerivAt.ofReal_comp.deriv)
  have he' : deriv (v τ) =ᶠ[𝓝 x] fun y => ((deriv (tail τ) y : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using hspace y hy
  have hsec := he'.deriv_eq.trans (row_smooth τ hx0).1.hasDerivAt.ofReal_comp.deriv
  have hh := hs x hx
  simp only [ExteriorWeightedResidual.residual,sourceRows,HBL.Modulation.Monopole.complexRadialLaplacian,
    HBL.Modulation.Monopole.complexRadialHartreeNonlinearity,truePotential,lapRow,radialLap,
    htime,hsec,hspace x hx,hh,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

private theorem power_le_window {τ r : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ 1) (hr : 1 ≤ r)
    {k n : ℕ} (hk : 4 ≤ k) (hn : 3 ≤ n) : τ^k/r^n ≤ τ^4/r^3 := by
  have hr0 := zero_lt_one.trans_le hr
  exact div_le_div₀ (pow_nonneg hτ 4) (pow_le_pow_of_le_one hτ ht hk) (pow_pos hr0 _) (pow_le_pow_right₀ hr hn)

private theorem power_le_window' {τ r : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ 1) (hr : 1 ≤ r)
    {k n : ℕ} (hk : 4 ≤ k) (hn : 4 ≤ n) : τ^k/r^n ≤ τ^4/r^4 := by
  have hr0 := zero_lt_one.trans_le hr
  exact div_le_div₀ (pow_nonneg hτ 4) (pow_le_pow_of_le_one hτ ht hk) (pow_pos hr0 _) (pow_le_pow_right₀ hr hn)

/-- Full residual and its physical radial derivative on the true exterior.
Only the actual potential and its first derivative need uniform control. -/
theorem full_tail_residual_bounds (v : ℝ → ℝ → ℂ) {τ R r C : ℝ}
    (hτ : 0 < τ) (ht : τ ≤ 1) (hR : 1 ≤ R) (hr : R < r) (hC : 0 ≤ C)
    (hmatch : ∀ᶠ σ in 𝓝 τ, ∀ x, R < x → v σ x = (tail σ x : ℂ))
    (hreg : DifferentiableAt ℝ (truePotential v τ) r)
    (hP : |truePotential v τ r| ≤ C) (hP' : |deriv (truePotential v τ) r| ≤ C/r) :
    ‖residual v τ r‖ ≤ (6+C)*τ^4/r^3 ∧
    ‖deriv (residual v τ) r‖ ≤ (23+10*C)*τ^4/r^4 := by
  have hr1 := hR.trans hr.le
  have hr0 := zero_lt_one.trans_le hr1
  let S := τ^4/r^3
  let G := τ^4/r^4
  let F := tail τ
  let P := truePotential v τ
  let N := fun x => P x*(F x)^3
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hS1 : S ≤ 1 := by
    apply (div_le_iff₀ (pow_pos hr0 3)).2
    exact (pow_le_one₀ hτ.le ht).trans (by simpa using (one_le_pow₀ hr1 (n:=3)))
  have hjet := tail_jet_bounds hτ.le hr0
  have hj := tail_residual_derivative_bounds hτ.le hr0
  have hm {k n : ℕ} (hk : 4 ≤ k) (hn : 3 ≤ n) : τ^k/r^n ≤ S := power_le_window hτ.le ht hr1 hk hn
  have hm' {k n : ℕ} (hk : 4 ≤ k) (hn : 4 ≤ n) : τ^k/r^n ≤ G := power_le_window' hτ.le ht hr1 hk hn
  have hf : |F r| ≤ S := by
    calc
      _ ≤ τ^5/(2*r^3) := hjet.1
      _ = (τ^5/r^3)/2 := by ring
      _ ≤ S := by linarith [hm (k:=5) (n:=3) (by decide) (by decide)]
  have hf1 : |F r| ≤ 1 := hf.trans hS1
  have hf2 : |F r|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hf1
  have hf3 : |F r|^3 ≤ S := by
    calc
      _ = |F r|^2*|F r| := by ring
      _ ≤ 1*S := mul_le_mul hf2 hf (abs_nonneg _) zero_le_one
      _ = S := one_mul S
  have hdF : |deriv F r| ≤ 3*G := by
    calc
      _ ≤ 3*τ^5/(2*r^4) := hjet.2.1
      _ = 3/2*(τ^5/r^4) := by ring
      _ ≤ _ := by linarith [hm' (k:=5) (n:=4) (by decide) (by decide)]
  have hN : |N r| ≤ C*S := by
    dsimp [N]
    rw [abs_mul,abs_pow]
    exact mul_le_mul hP hf3 (by positivity) hC
  have hrF := (tail_spatial_derivative (τ:=τ) hr0).differentiableAt
  have dN : HasDerivAt N (deriv P r*(F r)^3 + P r*(3*(F r)^2*deriv F r)) r := by
    exact hreg.hasDerivAt.mul ((hrF.hasDerivAt).pow 3)
  have hN' : |deriv N r| ≤ 10*C*G := by
    rw [dN.deriv]
    calc
      _ ≤ |deriv P r*(F r)^3| + |P r*(3*(F r)^2*deriv F r)| := abs_add_le _ _
      _ ≤ (C/r)*S + C*(3*1*(3*G)) := by
        simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : 0 < (3:ℝ))]
        have hx : 3*|F r|^2 ≤ 3*1 := mul_le_mul_of_nonneg_left hf2 (by norm_num)
        have hy := mul_le_mul hx hdF (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3*1)
        exact add_le_add (mul_le_mul hP' hf3 (by positivity) (by positivity))
          (mul_le_mul hP hy (by positivity) hC)
      _ = _ := by dsimp [S,G]; field_simp; ring
  have hT : |timeRow τ r| ≤ 5/2*S := by
    calc
      _ ≤ 5*τ^4/(2*r^3) := hjet.2.2.1
      _ = _ := by dsimp [S]; ring
  have hL : |lapRow τ r| ≤ 3*S := by
    calc
      _ ≤ 3*τ^5/r^5 := hjet.2.2.2
      _ = 3*(τ^5/r^5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm (by decide) (by decide)) (by norm_num)
  have hT' : |deriv (timeRow τ) r| ≤ 15/2*G := by
    calc
      _ ≤ 15*τ^4/(2*r^4) := hj.1
      _ = _ := by dsimp [G]; ring
  have hL' : |deriv (lapRow τ) r| ≤ 15*G := by
    calc
      _ ≤ 15*τ^5/r^6 := hj.2
      _ = 15*(τ^5/r^6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm' (by decide) (by decide)) (by norm_num)
  have he := residual_germ v (zero_lt_one.trans_le hR) hr hmatch
  have hregs := row_smooth τ hr0
  constructor
  · rw [he.eq_of_nhds]
    calc
      _ ≤ _ := sourceRows_bound (timeRow τ) (lapRow τ) N r
      _ ≤ (6+C)*S := by linarith
      _ = _ := by dsimp [S]; ring
  · rw [he.deriv_eq,sourceRows_deriv hregs.2.1 hregs.2.2 dN.differentiableAt]
    calc
      _ ≤ _ := sourceRows_bound _ _ _ r
      _ ≤ (23+10*C)*G := by linarith
      _ = _ := by dsimp [G]; ring

#print axioms full_tail_residual_bounds
end HBL.TypeIIDynamicSelection.FullCoulombTailResidual
