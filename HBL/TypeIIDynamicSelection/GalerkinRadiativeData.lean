import HBL.TypeIIDynamicSelection.QuadraticGalerkinPhysicalMass
import HBL.TypeIIDynamicSelection.QuadraticGalerkinTerminalOrbit
import HBL.TypeIIDynamicSelection.QuadraticGalerkinTerminal

/-! At arbitrarily small prescribed widths the finite solutions can carry a
single fixed, nonzero, imaginary radiation field at their terminal times.
Its physical mass gives a common positive lower bound for the physical mass
of every exact finite orbit throughout its evolution. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace HBL.TypeIIDynamicSelection.GalerkinRadiativeData
open TerminalMassRigidity QuadraticTypeII QuadraticBubbleCoordinate QuadraticGalerkinTests
open QuadraticGalerkinHartree QuadraticGalerkinFlow QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open QuadraticGalerkinPhysicalMass QuadraticGalerkinGroundCutoff QuadraticGalerkinEnergyDensity
open QuadraticGalerkinTerminal QuadraticGalerkinTerminalOrbit

private theorem nonzero_test : ∃ j, family j ≠ 0 := by
  have core : shell 1 1=1 := by norm_num [shell,Real.smoothTransition.one_of_one_le (show (1:ℝ)≤4-2 by norm_num)]
  obtain ⟨k,hk,hd⟩ := dense_tests (shell_test (l:=1) one_pos)
  have inside : (1:ℝ)∈QuadraticGalerkinTests.window k := hk (subset_tsupport _ (by simp [Function.mem_support,core]))
  obtain ⟨j,_,h⟩ := hd (1/4) (by norm_num)
  refine ⟨j,?_⟩
  intro hz
  have a := (h 1 inside).1
  norm_num [core,hz] at a

private def joined {ι : Type*} (x y : ι → ℝ) (δ : ℝ) (j : ι) : ℂ :=
  (x j:ℂ)+(Complex.I*(δ:ℂ))*(y j:ℂ)

private theorem joined_model {ι : Type*} [Fintype ι] (E : Frame ι) (x y : ι → ℝ) (δ : ℝ) :
    model E (joined x y δ) = model E (fun j => (x j:ℂ)) +
      (Complex.I*(δ:ℂ)) • model E (fun j => (y j:ℂ)) := by
  simp only [model,joined,add_smul,Finset.sum_add_distrib,Finset.smul_sum,mul_smul]

private theorem joined_mass {ι : Type*} [Fintype ι] (x y : ι → ℝ) (δ : ℝ) :
    QuadraticGalerkinODE.mass (joined x y δ) = QuadraticGalerkinODE.mass (fun j => (x j:ℂ)) +
      δ^2*QuadraticGalerkinODE.mass (fun j => (y j:ℂ)) := by
  simp only [QuadraticGalerkinODE.mass,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [joined,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

def radiation (j : ℕ) (δ : ℝ) : RayL2 := (Complex.I*(δ:ℂ)) • smoothRay (family j) (family_test j)

private theorem data_at_level (j : ℕ) (δ : ℝ) {l ε : ℝ} (hl : 0<l) (he : 0<ε) :
    ∀ᶠ k in atTop, ∃ z : Fin (count k) → ℂ,
      ‖model (frame k) z-(ground hl+radiation j δ)‖<ε ∧
      δ^2*(∫r, (family j r)^2) ≤ QuadraticGalerkinODE.mass z := by
  filter_upwards [eventually_approximate_ground_real hl he,eventually_gt_atTop j] with n hn hj
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,_,hm,hp⟩ := represented_mass_ray_real j n hj
  refine ⟨joined x y δ,?_,?_⟩
  · simpa only [joined_model,hm,radiation,add_sub_add_right_eq_sub] using hx
  · rw [joined_mass,hp]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The same macroscopic radiation works for every width, resolution and
terminal time. Each finite orbit also satisfies the two moving-radius tests
in a genuine neighbourhood of its endpoint. -/
theorem radiative_orbits {d : ℝ → ℝ} (hd : Continuous d) (τ ε : ℕ → ℝ)
    (hp : ∀ n, 0<d (τ n)) (he : ∀ n, 0<ε n) :
    ∃ j : ℕ, family j ≠ 0 ∧ ∃ δ μ : ℝ, 0<δ ∧ 0<μ ∧
      ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ z : (n : ℕ) → Fin (count (m n)) → ℂ, ∀ n,
        ‖orbit (m n) (τ n) (z n) (τ n) -
          (ground (inv_pos.mpr (hp n))+radiation j δ)‖ < ε n ∧
        (∀ t : ℝ, μ≤∫r, ‖energyPrimitive (orbit (m n) (τ n) (z n) t) r‖^2) ∧
        ∀ᶠ t in 𝓝 (τ n),
          1/2≤probe (energyPrimitive (orbit (m n) (τ n) (z n) t)) (d t) ∧
          ∀ r : ℝ, 0<r → (r<(1/16)*d t ∨ 16*d t<r) →
            probe (energyPrimitive (orbit (m n) (τ n) (z n) t)) r≤3/8 := by
  obtain ⟨j,hj⟩ := nonzero_test
  let D := ‖smoothRay (family j) (family_test j)‖
  let δ := (1/512:ℝ)/(D+1)
  have posD : 0<D+1 := by dsimp [D]; positivity
  have posδ : 0<δ := div_pos (by norm_num) posD
  have small : ‖radiation j δ‖ < 1/512 := by
    rw [radiation,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos posδ]
    change δ*D<1/512
    calc δ*D < δ*(D+1) := mul_lt_mul_of_pos_left (by linarith) posδ
         _ = 1/512 := div_mul_cancel₀ _ posD.ne'
  let l (n : ℕ) := (d (τ n))⁻¹
  have hl (n : ℕ) : 0<l n := inv_pos.mpr (hp n)
  choose K hK using fun n => eventually_atTop.mp
    (data_at_level j δ (hl n) (lt_min (he n) (by norm_num : (0:ℝ)<1/512)))
  let m : ℕ → ℕ := Nat.rec (K 0) (fun n a => max (a+1) (K (n+1)))
  have hm : StrictMono m := strictMono_nat_of_lt_succ (fun n =>
    (Nat.lt_succ_self (m n)).trans_le (le_max_left _ _))
  have enough (n : ℕ) : K n ≤ m n := by cases n with
    | zero => rfl
    | succ n => exact le_max_right _ _
  choose z hz massbd using fun n => hK n (m n) (enough n)
  refine ⟨j,hj,δ,_,posδ,mul_pos (pow_pos posδ 2) (family_mass_pos j hj),m,hm,z,?_⟩
  intro n
  let U := orbit (m n) (τ n) (z n)
  have eqstart : U (τ n)=model (frame (m n)) (z n) := orbit_start _ _ _
  have hstart : ‖U (τ n) - (ground (hl n)+radiation j δ)‖ < min (ε n) (1/512) := eqstart ▸ hz n
  refine ⟨hstart.trans_le (min_le_left _ _),fun t => (orbit_physical_mass _ _ _ t).symm ▸ massbd n,?_⟩
  have close : ‖U (τ n)-ground (hl n)‖<1/64 := by
    have tri := norm_sub_le_norm_sub_add_norm_sub (U (τ n)) (ground (hl n)+radiation j δ) (ground (hl n))
    rw [add_sub_cancel_left] at tri
    linarith [hstart.trans_le (min_le_right _ _)]
  have near : ∀ᶠ t in 𝓝 (τ n), ‖U t-ground (hl n)‖<1/64 :=
    (((orbit_continuous _ _ _).sub continuous_const).norm.continuousAt).eventually_lt_const close
  have lc : Continuous (fun t => l n*d t) := continuous_const.mul hd
  have center : l n*d (τ n)=1 := inv_mul_cancel₀ (hp n).ne'
  have lo : (1/2:ℝ)<l n*d (τ n) := by rw [center]; norm_num
  have hi : l n*d (τ n)<2 := by rw [center]; norm_num
  filter_upwards [near,lc.continuousAt.eventually_const_lt lo,lc.continuousAt.eventually_lt_const hi] with t h a b
  exact detection_near_ground (hl n) h.le a.le b.le

#print axioms radiative_orbits
end HBL.TypeIIDynamicSelection.GalerkinRadiativeData
