import Mathlib

/-! R28: exact numerical spectral bounds, the revised exponent ledger,
and the relative-rate inference on actual normed spaces. This is not
the existence theorem. The analytic construction and its interfaces
must be supplied by M1--M5; no new axiom is introduced. -/

open Filter MeasureTheory
open scoped Topology

namespace HBL.V7.R28
noncomputable section

def plusEigen (n : ℕ) : ℝ :=
  4*(n:ℝ)*((n:ℝ)+2)-6-12/((n:ℝ)+1)

def minusEigen (n : ℕ) : ℝ := 4*(n:ℝ)*((n:ℝ)+2)

def dirichletEigen (n : ℕ) : ℝ := 4*(n:ℝ)*((n:ℝ)+2)+3

theorem plus_modes : plusEigen 0 = -18 ∧ plusEigen 1 = 0 := by
  norm_num [plusEigen]

theorem plus_gap (n : ℕ) (hn : 2 ≤ n) :
    (22/35:ℝ)*dirichletEigen n ≤ plusEigen n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)+1 := by positivity
  have hrec : 12/((n:ℝ)+1) ≤ (4:ℝ) := by
    apply (div_le_iff₀ hd).2
    linarith
  have hprod : (8:ℝ) ≤ (n:ℝ)*((n:ℝ)+2) := by
    nlinarith [sq_nonneg ((n:ℝ)-2)]
  unfold dirichletEigen plusEigen
  nlinarith

theorem minus_gap (n : ℕ) (hn : 1 ≤ n) :
    (4/5:ℝ)*dirichletEigen n ≤ minusEigen n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hprod : (3:ℝ) ≤ (n:ℝ)*((n:ℝ)+2) := by
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  unfold dirichletEigen minusEigen
  nlinarith

theorem exponent_ledger :
    (27/25:ℝ)-3/4 > 0 ∧
    2*(27/25:ℝ)-3/2 > 0 ∧
    (25/12:ℝ)-1-27/25 > 0 ∧
    (5/4:ℝ)-27/25 > 0 ∧
    (83/100:ℝ)+1/2-5/4 > 0 ∧
    2*(83/100:ℝ)-5/4 > 0 ∧
    (83/100:ℝ)+1/2-27/25 > 0 ∧
    2*(83/100:ℝ)-27/25 > 0 ∧
    (1001/1000:ℝ)-2/3 > 0 ∧
    2*(1001/1000:ℝ)-1-1001/1000 > 0 ∧
    (5/4:ℝ)+83/100-1-1001/1000 > 0 ∧
    (5/4:ℝ)-1 > 0 ∧
    (83/100:ℝ)+(79/500)*(8-1/2)-1-1001/1000 > 0 ∧
    (27/25:ℝ)+(79/500)/2-1001/1000 > 0 ∧
    (25/12:ℝ)-1-1001/1000 > 0 ∧
    (83/100:ℝ) > 0 ∧
    2*(27/25:ℝ)-79/500 = 2*(1001/1000:ℝ) := by
  norm_num

def rateConstant : ℝ := 3 * Real.sqrt 5 * Real.pi / 8

theorem rateConstant_pos : 0 < rateConstant := by
  unfold rateConstant
  positivity

theorem rateConstant_sq : rateConstant^2 = 45*Real.pi^2/64 := by
  unfold rateConstant
  calc
    _ = (9/64:ℝ) * (Real.sqrt 5)^2 * Real.pi^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]; ring

/-- Actual three-dimensional Haar scaling of the squared L2 norm of
a rescaled Laplacian. For a smooth spatial field the relation between
the two Laplacians is proved by Item14CartesianScaling.lap_scale;
weak Sobolev extension is a separate analytic task. -/
abbrev X := EuclideanSpace ℝ (Fin 3)

theorem lap_energy_scale (l : ℝ) (hl : 0 < l) (f : X → ℂ) :
    (∫ x : X, ‖(Real.sqrt l : ℂ) * (l : ℂ)^2 * f (l • x)‖^2) =
      l^2 * (∫ x : X, ‖f x‖^2) := by
  have hs : ∀ x : X, ‖(Real.sqrt l : ℂ) * (l : ℂ)^2 * f (l • x)‖^2 =
      l^5 * ‖f (l • x)‖^2 := by
    intro x
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg l), abs_of_pos hl, mul_pow]
    rw [Real.sq_sqrt hl.le]
    ring
  simp_rw [hs]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg
    (volume : Measure X) (fun x : X => ‖f x‖^2) l (hR := hl.le)]
  have hd : Module.finrank ℝ X = 3 := by simp [X]
  rw [hd, smul_eq_mul]
  field_simp [hl.ne']

/-- M6 terminal inference: once the scaled Laplacian relation and
convergence are supplied, no absolute second-order trace is needed. -/
theorem relative_rate {α E : Type*} [NormedAddCommGroup E] {L : Filter α}
    (w : E) (q : α → E) (τ n : α → ℝ)
    (hw : ‖w‖ = rateConstant)
    (hq : Tendsto q L (𝓝 0))
    (hscale : ∀ᶠ i in L, τ i ^ 2 * n i = ‖w + q i‖) :
    Tendsto (fun i => τ i ^ 2 * n i) L (𝓝 rateConstant) := by
  have h : Tendsto (fun i => ‖w + q i‖) L (𝓝 ‖w‖) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hq).norm
  rw [hw] at h
  exact h.congr' (hscale.mono fun i hi => hi.symm)

#print axioms plus_modes
#print axioms plus_gap
#print axioms minus_gap
#print axioms exponent_ledger
#print axioms rateConstant_pos
#print axioms rateConstant_sq
#print axioms lap_energy_scale
#print axioms relative_rate
end
end HBL.V7.R28
