import HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
import HBL.TypeIIDynamicSelection.AnnularOuterCorrection

/-! Local core cancellation with the actual radial Laplacian and the
uncut nonlocal coefficients. The potential of a full complex field
enters through its explicit difference from the second-order expansion. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticStaticCore
open HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection.AnnularOuterCorrection (radialLap)
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity (firstOrder)
open HBL.TypeIIDynamicSelection.QuadraticCorePotential (decay)
open HBL.TypeIIDynamicSelection.QuadraticCoreTaylor

def P₁ (W X : ℝ → ℝ) := k 1 + radialHartreePotential (linearDensity W X)
def P₂ (W X T : ℝ → ℝ) := radialHartreePotential (quadraticDensity W X T)
def series (W X T : ℝ → ℝ) (m : ℝ) := k 3*W^2+k m*P₁ W X+k (m^2)*P₂ W X T
def source (W X T V : ℝ → ℝ) (m : ℝ) := radialLap (amplitude W X T m) + V*(amplitude W X T m)^3

/-- The three stationary equations, with their uncut Hartree integrals. -/
structure StationaryCore (W X T : ℝ → ℝ) : Prop where
  smooth (y : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ W y ∧ DifferentiableAt ℝ X y ∧ DifferentiableAt ℝ T y
  smooth' (y : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ (deriv W) y ∧ DifferentiableAt ℝ (deriv X) y ∧ DifferentiableAt ℝ (deriv T) y
  Wrow (y : ℝ) (hy : 0 < y) : radialLap W y = -3*W y^5
  Xrow (y : ℝ) (hy : 0 < y) : radialLap X y = -9*W y^4*X y - P₁ W X y*W y^3
  Trow (y : ℝ) (hy : 0 < y) : radialLap T y =
    -9*W y^4*T y - 9*W y^3*X y^2 - P₂ W X T y*W y^3 - 3*P₁ W X y*W y^2*X y

private theorem lap_amplitude {W X T : ℝ → ℝ} (h : StationaryCore W X T) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    radialLap (amplitude W X T m) r = radialLap W r + m*radialLap X r + m^2*radialLap T r := by
  let d := fun y => deriv W y + m*deriv X y+m^2*deriv T y
  have h1 (y : ℝ) (hy : 0 < y) : HasDerivAt (amplitude W X T m) (d y) y := by
    obtain ⟨dw,dx,dt⟩ := h.smooth y hy
    exact (dw.hasDerivAt.add (dx.hasDerivAt.const_mul m)).add (dt.hasDerivAt.const_mul (m^2))
  have he : deriv (amplitude W X T m) =ᶠ[𝓝 r] d := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using (h1 y hy).deriv
  obtain ⟨dw,dx,dt⟩ := h.smooth' r hr
  have h2 : HasDerivAt d (deriv (deriv W) r+m*deriv (deriv X) r+m^2*deriv (deriv T) r) r :=
    (dw.hasDerivAt.add (dx.hasDerivAt.const_mul m)).add (dt.hasDerivAt.const_mul (m^2))
  simp only [radialLap,he.deriv_eq,h2.deriv,(h1 r hr).deriv,d]
  ring

private def c₁ (W X : ℝ → ℝ) := k 3*W^2*X
private def c₂ (W X T : ℝ → ℝ) := k 3*W^2*T+k 3*W*X^2
private def c₃ (W X T : ℝ → ℝ) (m : ℝ) := k 3*W*T*(k 2*X+k m*T)+(X+k m*T)^3
private def coeff (W X T : ℝ → ℝ) (m : ℝ) :=
  let p := P₁ W X
  let q := P₂ W X T
  let d := c₃ W X T m
  let c := c₂ W X T
  k 3*W^2*d+p*c+q*c₁ W X+k m*(p*d+q*c)+k (m^2)*q*d

private theorem source_expansion {W X T : ℝ → ℝ} (h : StationaryCore W X T) (V : ℝ → ℝ) (m : ℝ)
    {r : ℝ} (hr : 0 < r) : source W X T V m =ᶠ[𝓝 r]
      k (m^3)*coeff W X T m + (V-series W X T m)*(amplitude W X T m)^3 := by
  filter_upwards [Ioi_mem_nhds hr] with y hy
  change radialLap (amplitude W X T m) y + V y*(amplitude W X T m y)^3 = _
  rw [lap_amplitude h m hy,h.Wrow y hy,h.Xrow y hy,h.Trow y hy]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,k,amplitude,series,coeff,c₁,c₂,c₃]
  ring

/-- Cubic stationary error plus the exact potential discrepancy of the
supplied field. The estimate includes the first spatial derivative. -/
theorem true_static_core_source (W X T : ℝ → ℝ) (v : ℝ → ℂ) (m C : ℝ) {r : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (h : StationaryCore W X T) (hm : |m| ≤ decay r)
    (hw : firstOrder W r ≤ C*decay r) (hx : firstOrder X r ≤ C) (ht : firstOrder T r ≤ C)
    (hp : Bound r (P₁ W X) (C^2)) (hq : Bound r (P₂ W X T) (C^2))
    (hd : DifferentiableAt ℝ (radialHartreePotential (fun y => ‖v y‖^4) - series W X T m) r) :
    let V := radialHartreePotential (fun y => ‖v y‖^4)
    firstOrder (source W X T V m) r ≤
      |m|^3*(100*C^5)*decay r + firstOrder (V-series W X T m) r*(3*C*decay r)^3 := by
  let u := decay r
  have hu : 0 ≤ u := by dsimp [u,decay]; positivity
  have hu1 : u ≤ 1 := by dsimp [u,decay]; apply (div_le_one (by positivity)).2; linarith
  have hu2 : u^2 ≤ u := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)]
  have hwu : C*u ≤ C := (mul_le_mul_of_nonneg_left hu1 hC).trans_eq (mul_one _)
  obtain ⟨dw,dx,dt⟩ := h.smooth r hr
  have Wb : Bound r W (C*u) := ⟨dw,hw⟩
  have Xb : Bound r X C := ⟨dx,hx⟩
  have Tb : Bound r T C := ⟨dt,ht⟩
  have M : Bound r (k m) u := (Bconst r m).change hm
  have M1 := M.change hu1
  have M2 : Bound r (k (m^2)) u := by
    apply (Bconst r (m^2)).change
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hm 2).trans hu2
  have WA := Wb.change hwu
  have W2 : Bound r (W^2) (C^2*u) := by
    apply (Wb.pow 2).change
    nlinarith only [mul_le_mul_of_nonneg_left hu2 (sq_nonneg C)]
  have c1 : Bound r (c₁ W X) (3*C^3*u) := by
    exact (((Bnat r 3).mul W2).mul Xb).change (by push_cast; ring_nf; rfl)
  have c2 : Bound r (c₂ W X T) (6*C^3*u) := by
    exact ((((Bnat r 3).mul W2).mul Tb).add (((Bnat r 3).mul Wb).mul (Xb.pow 2))).change
      (by push_cast; ring_nf; rfl)
  have d := (Xb.add (M1.mul Tb)).change (show C+1*C ≤ 2*C by linarith)
  have c3 : Bound r (c₃ W X T m) (17*C^3) := by
    exact (((((Bnat r 3).mul WA).mul Tb).mul (((Bnat r 2).mul Xb).add (M1.mul Tb))).add (d.pow 3)).change
      (by push_cast; ring_nf; rfl)
  have c2' := c2.change ((mul_le_mul_of_nonneg_left hu1 (show 0 ≤ 6*C^3 by positivity)).trans_eq (mul_one _))
  have poly : Bound r (coeff W X T m) (100*C^5*u) := by
    apply (((((((Bnat r 3).mul W2).mul c3).add (hp.mul c2)).add (hq.mul c1)).add
      (M.mul ((hp.mul c3).add (hq.mul c2')))).add ((M2.mul hq).mul c3)).change
    push_cast
    ring_nf
    rfl
  have A : Bound r (amplitude W X T m) (3*C*u) := by
    apply ((Wb.add (M.mul Xb)).add (M2.mul Tb)).change
    ring_nf
    rfl
  let V := radialHartreePotential (fun y => ‖v y‖^4)
  have E : Bound r (V-series W X T m) (firstOrder (V-series W X T m) r) := ⟨hd,le_rfl⟩
  have b := (((Bconst r (m^3)).mul poly).add (E.mul (A.pow 3))).bound
  have he := source_expansion h V m hr
  have hj : firstOrder (source W X T V m) r = _ := congrArg₂ (fun a b : ℝ => |a|+|r*b|)
    he.eq_of_nhds he.deriv_eq
  change firstOrder (source W X T V m) r ≤ _
  rw [hj]
  simpa only [firstOrder,abs_pow,mul_assoc,u,V] using b

#print axioms true_static_core_source
end HBL.TypeIIDynamicSelection.QuadraticStaticCore
