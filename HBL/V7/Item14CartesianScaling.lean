import HBL.V7.Item19PhysicalRieszRow
import HBL.V7.DotItem19.Original19CartesianLaplacian
import HBL.AffineTailPlusAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Prescribed-rate v7, item 14. Spatial covariance on the actual
Cartesian space, with the full inverse-square Hartree integral. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace HBL.V7.Item14
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Field := X → ℂ
abbrev Flow := ℝ → Field

def densityRow (v : Field) (x y : X) : ℝ :=
  physicalHartreeKernel (y-x) * ‖v y‖ ^ 4

def hartree (v : Field) (x : X) : ℂ :=
  ((hartreeKappa * ∫ y : X, densityRow v x y : ℝ) : ℂ) *
    (‖v x‖ ^ 2 : ℝ) * v x

def dil (v : Field) (x : X) : ℂ :=
  v x / 2 + fderiv ℝ v x x

def phase (g : ℝ) : ℂ := Complex.exp (Complex.I * (g : ℂ))

def scaled (l g : ℝ) (v : Field) : Field :=
  fun x => phase g * (Real.sqrt l : ℂ) * v (l • x)

theorem phase_norm (g : ℝ) : ‖phase g‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem scaled_norm_sq (l g : ℝ) (hl : 0 < l) (v : Field) (x : X) :
    ‖scaled l g v x‖ ^ 2 = l * ‖v (l • x)‖ ^ 2 := by
  simp only [scaled,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,Real.sq_sqrt hl.le]

theorem density_scaled (l g : ℝ) (hl : 0 < l) (v : Field) (x y : X) :
    densityRow (scaled l g v) x y = l^4 * densityRow v (l • x) (l • y) := by
  have hp : ‖scaled l g v y‖ ^ 4 = l ^ 2 * ‖v (l • y)‖ ^ 4 := by
    rw [show (4 : ℕ) = 2*2 by rfl,pow_mul,scaled_norm_sq l g hl,mul_pow,pow_mul]
  unfold densityRow physicalHartreeKernel
  rw [hp,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hl,mul_pow,mul_inv]
  field_simp [hl.ne']

theorem hartree_scale (l g : ℝ) (hl : 0 < l) (v : Field) (x : X) :
    hartree (scaled l g v) x =
      phase g * (Real.sqrt l : ℂ) * (l : ℂ)^2 * hartree v (l • x) := by
  have hpot : (∫ y : X, densityRow (scaled l g v) x y) =
      l * ∫ y : X, densityRow v (l • x) y := by
    simp_rw [density_scaled l g hl v x]
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg
      (volume : Measure X) (densityRow v (l • x)) l (hR := hl.le)]
    have hd : Module.finrank ℝ X = 3 := by simp [X]
    rw [hd,smul_eq_mul]
    field_simp [hl.ne']
  unfold hartree
  rw [hpot,scaled_norm_sq l g hl v x]
  unfold scaled
  push_cast
  ring

theorem lap_scale (l g : ℝ) (v : Field) (hv : ContDiff ℝ 2 v) (x : X) :
    Laplacian.laplacian (scaled l g v) x =
      phase g * (Real.sqrt l : ℂ) * (l : ℂ)^2 * Laplacian.laplacian v (l • x) := by
  let L : X →L[ℝ] X := l • ContinuousLinearMap.id ℝ X
  let a : ℂ := phase g * (Real.sqrt l : ℂ)
  have hL : ContDiff ℝ 2 (v ∘ L) := hv.comp L.contDiff
  change Laplacian.laplacian (a • (v ∘ L)) x =
    a * (l : ℂ)^2 * Laplacian.laplacian v (L x)
  rw [laplacian_smul a (hL.contDiffAt),smul_eq_mul,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [L.iteratedFDeriv_comp_right hv x (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let e := stdOrthonormalBasis ℝ X i
  have he : (fun j => L (![e,e] j)) = ![l • e,l • e] := by
    funext j
    fin_cases j <;> rfl
  change a * iteratedFDeriv ℝ 2 v (L x) (fun j => L (![e,e] j)) =
    a * (l : ℂ)^2 * iteratedFDeriv ℝ 2 v (L x) ![e,e]
  rw [he,iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,map_smul,
    smul_apply,Complex.real_smul]
  ring

def scale (T ν t : ℝ) : ℝ := (T-t) ^ (-(1/2+ν))
def clock (T ν t : ℝ) : ℝ := (T-t) ^ (-2*ν) / (2*ν)
def angle (T γ t : ℝ) : ℝ := γ * Real.log (T-t)
def beta (ν : ℝ) : ℝ := (1+2*ν)/(4*ν)
def omega (ν γ : ℝ) : ℝ := γ/(2*ν)

theorem clock_jets (T ν γ t : ℝ) (hν : 1 < ν) (ht : t < T) :
    0 < scale T ν t ∧ 0 < clock T ν t ∧
    HasDerivAt (clock T ν) (scale T ν t ^ 2) t ∧
    HasDerivAt (scale T ν) ((beta ν / clock T ν t) * scale T ν t ^ 3) t ∧
    HasDerivAt (angle T γ) (-(omega ν γ / clock T ν t) * scale T ν t ^ 2) t := by
  have hn : 0 < ν := by linarith
  have hτ : 0 < T-t := sub_pos.mpr ht
  have hd : HasDerivAt (fun x : ℝ => T-x) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub T
  have hscale : 0 < scale T ν t := Real.rpow_pos_of_pos hτ _
  have hclock : 0 < clock T ν t := by unfold clock; positivity
  have hsq : scale T ν t ^ 2 = (T-t)^(-2*ν) / (T-t) := by
    unfold scale
    rw [← Real.rpow_mul_natCast hτ.le,← Real.rpow_sub_one hτ.ne']
    congr 1
    push_cast
    ring
  refine ⟨hscale,hclock,?_,?_,?_⟩
  · have h := (hd.rpow_const (p := -2*ν) (Or.inl hτ.ne')).div_const (2*ν)
    rw [hsq]
    convert h using 1
    · rfl
    rw [Real.rpow_sub_one hτ.ne']
    field_simp
  · have h := hd.rpow_const (p := -(1/2+ν)) (Or.inl hτ.ne')
    rw [pow_succ,hsq]
    convert h using 1
    · rfl
    rw [Real.rpow_sub_one hτ.ne']
    unfold clock beta scale
    have hp := Real.rpow_pos_of_pos hτ (-2*ν)
    field_simp
    ring
  · have h := (hd.log hτ.ne').const_mul γ
    rw [hsq]
    convert h using 1
    · rfl
    unfold clock omega
    have hp := Real.rpow_pos_of_pos hτ (-2*ν)
    field_simp

#print axioms hartree_scale
#print axioms lap_scale
#print axioms clock_jets
end HBL.V7.Item14
