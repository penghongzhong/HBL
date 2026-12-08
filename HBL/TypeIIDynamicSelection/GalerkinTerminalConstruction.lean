import HBL.TypeIIDynamicSelection.GalerkinRadiationLimit
import HBL.TypeIIDynamicSelection.QuadraticGalerkinVanishingMass

/-! Genuine finite Hartree terminal data with fixed macroscopic radiation,
bounded conserved physical mass and quantitative core concentration. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GalerkinTerminalConstruction
open QuadraticGalerkinTests QuadraticGalerkinHierarchy QuadraticGalerkinPhysicalMass
open QuadraticGalerkinVanishingMass GalerkinRadiationLimit GalerkinRadiativeData QuadraticGalerkinEnergyDensity

theorem terminal_construction {d : ℝ → ℝ} (hd : Continuous d) (τ : ℕ → ℝ)
    (hp : ∀ n, 0<d (τ n)) (hl : Tendsto (fun n => (d (τ n))⁻¹) atTop atTop) :
    ∃ j : ℕ, family j ≠ 0 ∧ ∃ δ : ℝ, 0<δ ∧ 0<δ^2*(∫ r, (family j r)^2) ∧
      ∃ m : ℕ → ℕ, StrictMono m ∧ terminalBehavior d τ hp j δ m := by
  obtain ⟨j,hj⟩ := exists_nonzero_family
  let D := ‖smoothRay (family j) (family_test j)‖
  let δ := (1/512:ℝ)/(D+1)
  have posD : 0<D+1 := by dsimp [D]; positivity
  have posδ : 0<δ := div_pos (by norm_num) posD
  have small : ‖radiation j δ‖ < 1/512 := by
    rw [radiation,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos posδ]
    change δ*D<1/512
    calc δ*D < δ*(D+1) := mul_lt_mul_of_pos_left (by linarith) posδ
         _ = 1/512 := div_mul_cancel₀ _ posD.ne'
  obtain ⟨m,hm,hdepth,x,he,eng,ms⟩ := vanishing_mass_data
    (fun n => inv_pos.mpr (hp n)) hl (fun _ => j+1) (show (0:ℝ)<1/512 by norm_num)
  exact ⟨j,hj,δ,posδ,mul_pos (pow_pos posδ 2) (family_mass_pos j hj),m,hm,
    join_vanishing_cores hd τ hp j δ small hdepth x he eng ms⟩

/-- The quadratic terminal sequence exists for every sequence of preterminal
times tending to T. The physical mass tends to a strictly positive finite
number along all moving observation times. -/
theorem quadratic_terminal_construction {T : ℝ} (τ : ℕ → ℝ)
    (ht : ∀ n, τ n<T) (hτ : Tendsto τ atTop (𝓝 T)) :
    ∃ j : ℕ, family j ≠ 0 ∧ ∃ δ : ℝ, 0<δ ∧ 0<δ^2*(∫ r, (family j r)^2) ∧
      ∃ m : ℕ → ℕ, StrictMono m ∧
        terminalBehavior (fun t => (T-t)^2) τ (fun n => pow_pos (sub_pos.mpr (ht n)) 2) j δ m := by
  have hz : Tendsto (fun n => (T-τ n)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=T)).sub hτ).pow 2
  apply terminal_construction (by fun_prop)
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hz,Eventually.of_forall (fun n => pow_pos (sub_pos.mpr (ht n)) 2)⟩)

#print axioms terminal_construction
#print axioms quadratic_terminal_construction
end HBL.TypeIIDynamicSelection.GalerkinTerminalConstruction
