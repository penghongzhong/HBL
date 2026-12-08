import HBL.TypeIIDynamicSelection.GalerkinRadiativeData
import HBL.TypeIIDynamicSelection.QuadraticMatchedRadiationData
import HBL.TypeIIDynamicSelection.QuadraticGalerkinMatchedDensity
import HBL.TypeIIDynamicSelection.QuadraticGalerkinVanishingMass

/-! Genuine globally solved finite orbits with one prescribed radiation in
both physical norms. The core has asymptotically vanishing radial mass. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinMatchedOrbit
open TerminalMassRigidity QuadraticTypeII QuadraticBubbleCoordinate QuadraticGalerkinTests
open QuadraticGalerkinHartree QuadraticGalerkinFlow QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open QuadraticGalerkinPhysicalMass QuadraticGalerkinJointDensity QuadraticGalerkinVanishingMass
open GalerkinRadiativeData
open QuadraticGalerkinODE (mass)

private theorem mass_join {ι : Type*} [Fintype ι] (E : Frame ι) (x y : ι → ℝ) :
    primitiveModel E (joined x y 1) = primitiveModel E (fun j => (x j:ℂ)) +
      Complex.I • primitiveModel E (fun j => (y j:ℂ)) := by
  apply Lp.ext
  filter_upwards [primitiveModel_ae E (joined x y 1),
    Lp.coeFn_add (primitiveModel E (fun j => (x j:ℂ))) (Complex.I • primitiveModel E (fun j => (y j:ℂ))),
    Lp.coeFn_smul Complex.I (primitiveModel E (fun j => (y j:ℂ))),
    primitiveModel_ae E (fun j => (x j:ℂ)), primitiveModel_ae E (fun j => (y j:ℂ))] with r hj hsum hs hx hy
  simp only [hj,hsum,Pi.add_apply,hs,Pi.smul_apply,hx,hy,smul_eq_mul,massField,joined,
    Complex.ofReal_one,mul_one,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

private theorem norm_squared (v : RayL2) : ‖v‖^2=∫r, ‖v r‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- A fixed energy coordinate R and its fixed positive-ray primitive H are
approximated together before they are joined to the real concentrating core. -/
theorem orbits_with_radiation {d : ℝ → ℝ} (hd : Continuous d) (τ : ℕ → ℝ)
    (hp : ∀ n, 0<d (τ n)) (hl : Tendsto (fun n => (d (τ n))⁻¹) atTop atTop)
    (R H : RayL2) (small : ‖R‖<1/512)
    (approx : ∀ ε : ℝ, 0<ε → ∀ᶠ k in atTop, ∃ y : Fin (count k) → ℝ,
      ‖model (frame k) (fun i => (y i:ℂ))-R‖<ε ∧
      ‖primitiveModel (frame k) (fun i => (y i:ℂ))-H‖<ε) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ z : ∀ n, Fin (count (m n)) → ℂ,
      Tendsto (fun n => ‖orbit (m n) (τ n) (z n) (τ n)-
        (ground (inv_pos.mpr (hp n))+Complex.I • R)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫r, ‖energyPrimitive (orbit (m n) (τ n) (z n) (τ n)) r-Complex.I*H r‖^2)
        atTop (𝓝 0) ∧
      (∀ s : ℕ → ℝ, Tendsto (fun n => ∫r, ‖energyPrimitive (orbit (m n) (τ n) (z n) (s n)) r‖^2)
          atTop (𝓝 (‖H‖^2))) ∧
      ∀ n, ∀ᶠ t in 𝓝 (τ n), 1/2≤probe (energyPrimitive (orbit (m n) (τ n) (z n) t)) (d t) ∧
        ∀ r : ℝ, 0<r → (r<(1/16)*d t ∨ 16*d t<r) → probe (energyPrimitive (orbit (m n) (τ n) (z n) t)) r≤3/8 := by
  let ε (n : ℕ) := min (1/512:ℝ) (1/((n:ℝ)+1))
  have ep (n : ℕ) : 0<ε n := lt_min (by norm_num) (by positivity)
  have ez : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun n => (ep n).le) (fun _ => min_le_right _ _)
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose N hN using fun n => eventually_atTop.mp (approx (ε n) (ep n))
  obtain ⟨m,mono,depth,x,cap,ex,mx⟩ := vanishing_mass_data (fun n => inv_pos.mpr (hp n)) hl N (show (0:ℝ)<1/512 by norm_num)
  choose y ey my using fun n => hN n (m n) (depth n)
  let z := fun n => joined (x n) (y n) 1
  let U := fun n => orbit (m n) (τ n) (z n)
  let X (n : ℕ) := model (frame (m n)) (fun i => (x n i:ℂ))
  let Y (n : ℕ) := model (frame (m n)) (fun i => (y n i:ℂ))
  let W (n : ℕ) := ground (inv_pos.mpr (hp n))
  let P (n : ℕ) := primitiveModel (frame (m n)) (z n)
  let B (n : ℕ) := primitiveModel (frame (m n)) (fun i => (x n i:ℂ))
  let G (n : ℕ) := primitiveModel (frame (m n)) (fun i => (y n i:ℂ))
  have start (n : ℕ) : U n (τ n)=X n+Complex.I • Y n := by
    simp only [U,orbit_start,z,joined_model,Complex.ofReal_one,mul_one,X,Y]
  have mass_start (n : ℕ) : P n=B n+Complex.I • G n := mass_join _ _ _
  have Ebound (n : ℕ) : ‖U n (τ n)-(W n+Complex.I • R)‖≤ ‖X n-W n‖+ε n := by
    rw [start,show X n+Complex.I • Y n-(W n+Complex.I • R)=
      (X n-W n)+Complex.I • (Y n-R) by rw [smul_sub]; abel]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Complex.norm_I,one_mul]
    exact add_le_add le_rfl (ey n).le
  have Plimit : Tendsto (fun n => ‖P n-Complex.I • H‖) atTop (𝓝 0) := by
    have BL : Tendsto (fun n => ‖B n‖) atTop (𝓝 0) := by
      simpa only [B,norm_primitiveModel,Real.sqrt_zero] using mx.sqrt
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa only [zero_add] using BL.add ez)
    intro n
    rw [mass_start,show B n+Complex.I • G n-Complex.I • H=B n+Complex.I • (G n-H) by rw [smul_sub]; abel]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Complex.norm_I,one_mul]
    exact add_le_add le_rfl (my n).le
  have Plp : Tendsto P atTop (𝓝 (Complex.I • H)) := by
    exact tendsto_iff_norm_sub_tendsto_zero.mpr Plimit
  have integral_err (n : ℕ) : ‖P n-Complex.I • H‖^2 = ∫ r, ‖energyPrimitive (U n (τ n)) r-Complex.I*H r‖^2 := by
    rw [norm_squared]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (P n) (Complex.I • H),Lp.coeFn_smul Complex.I H,
      primitiveModel_ae (frame (m n)) (z n)] with r hh hs hp'
    simp only [hh,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul,P,hp',U,orbit_start,primitive_model]
  have masslim : Tendsto (fun n => mass (z n)) atTop (𝓝 (‖H‖^2)) := by
    have massreal (n : ℕ) : 0≤mass (z n) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simpa only [P,norm_primitiveModel,Real.sq_sqrt (massreal _),norm_smul,Complex.norm_I,one_mul] using Plp.norm.pow 2
  refine ⟨m,mono,z,?_,?_,?_,?_⟩
  · exact squeeze_zero (fun _ => norm_nonneg _) Ebound (by simpa only [zero_add] using ex.add ez)
  · simpa only [integral_err,zero_pow (by decide : 2≠0),U] using Plimit.pow 2
  · intro s
    simpa only [orbit_physical_mass] using masslim
  · intro n
    apply detect_near_endpoint (orbit_continuous _ _ _) hd (hp n)
    change ‖U n (τ n)-W n‖<_
    have tr := norm_sub_le_norm_sub_add_norm_sub (U n (τ n)) (W n+Complex.I • R) (W n)
    rw [add_sub_cancel_left,norm_smul,Complex.norm_I,one_mul] at tr
    have c : ‖X n-W n‖<1/512 := cap n
    have e : ε n≤1/512 := min_le_left _ _
    linarith [Ebound n]

open QuadraticMatchedRadiationData QuadraticRadiationCoordinate

/-- The physical mass coordinate of radiation on the positive ray, with its
canonical zero extension. -/
def radiationMassField (δ b : ℝ) : ℝ → ℂ :=
  (Ioi (0:ℝ)).indicator (fun r => ((r*QuadraticTerminalRadiation.radiation δ b r:ℝ):ℂ))

def matchedBehavior (d : ℝ → ℝ) (τ : ℕ → ℝ) (hp : ∀ n, 0<d (τ n)) {δ : ℝ}
    (hδ : 0<δ) (b : ℝ) (m : ℕ → ℕ) (z : ∀ n, Fin (count (m n)) → ℂ) : Prop :=
  Tendsto (fun n => ‖orbit (m n) (τ n) (z n) (τ n)-
    (ground (inv_pos.mpr (hp n))+Complex.I • radiationCoordinate hδ b)‖) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫r, ‖energyPrimitive (orbit (m n) (τ n) (z n) (τ n)) r-
    Complex.I*radiationMassField δ b r‖^2) atTop (𝓝 0) ∧
  (∀ s : ℕ → ℝ, Tendsto (fun n => ∫r, ‖energyPrimitive (orbit (m n) (τ n) (z n) (s n)) r‖^2)
    atTop (𝓝 (physicalMass δ b))) ∧
  ∀ n, ∀ᶠ t in 𝓝 (τ n), 1/2≤probe (energyPrimitive (orbit (m n) (τ n) (z n) t)) (d t) ∧
    ∀ r : ℝ, 0<r → (r<(1/16)*d t ∨ 16*d t<r) → probe (energyPrimitive (orbit (m n) (τ n) (z n) t)) r≤3/8

private theorem norm_mass_field {H : RayL2} {δ b : ℝ}
    (rep : (H : ℝ → ℂ)=ᵐ[volume] radiationMassField δ b) :
    ‖H‖^2 = physicalMass δ b := by
  rw [norm_squared,physicalMass,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [rep] with r hr
  by_cases h : r∈Ioi (0:ℝ)
  · simp only [hr,radiationMassField,indicator_of_mem h,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · simp only [hr,radiationMassField,indicator_of_notMem h,norm_zero,zero_pow (by decide : 2≠0)]

private theorem assemble {d : ℝ → ℝ} (hd : Continuous d) (τ : ℕ → ℝ) (hp : ∀ n, 0<d (τ n))
    (hl : Tendsto (fun n => (d (τ n))⁻¹) atTop atTop) {δ b : ℝ} {hδ : 0<δ} (data : Data hδ b)
    (H : RayL2) (rep : (H : ℝ → ℂ)=ᵐ[volume] radiationMassField δ b)
    (approx : ∀ ε : ℝ, 0<ε → ∀ᶠ k in atTop, ∃ y : Fin (count k) → ℝ,
      ‖model (frame k) (fun i => (y i:ℂ))-radiationCoordinate hδ b‖<ε ∧
      ‖primitiveModel (frame k) (fun i => (y i:ℂ))-H‖<ε) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ z : ∀ n, Fin (count (m n)) → ℂ, matchedBehavior d τ hp hδ b m z := by
  obtain ⟨m,hm,z,e,p,ms,det⟩ := orbits_with_radiation hd τ hp hl (radiationCoordinate hδ b) H
    (data.energy_small.trans (by norm_num)) approx
  refine ⟨m,hm,z,e,?_,?_,det⟩
  · apply p.congr
    intro n
    apply integral_congr_ae
    filter_upwards [rep] with r hr
    rw [hr]
  · simpa only [norm_mass_field rep] using ms

/-- Existence of one fixed genuinely matched radiation and a strictly
increasing hierarchy of genuine global finite-dimensional Hartree orbits. -/
theorem matched_terminal_orbits {d : ℝ → ℝ} (hd : Continuous d) (τ : ℕ → ℝ)
    (hp : ∀ n, 0<d (τ n)) (hl : Tendsto (fun n => (d (τ n))⁻¹) atTop atTop) :
    ∃ δ : ℝ, ∃ hδ : 0<δ, ∃ b : ℝ, Data hδ b ∧ ∃ m : ℕ → ℕ, StrictMono m ∧
      ∃ z : ∀ n, Fin (count (m n)) → ℂ, matchedBehavior d τ hp hδ b m z := by
  obtain ⟨δ,hδ,b,data⟩ := exists_small_matched
  refine ⟨δ,hδ,b,data,?_⟩
  apply assemble hd τ hp hl data (QuadraticGalerkinMatchedDensity.matchedPrimitive hδ b)
    (QuadraticGalerkinMatchedDensity.matchedPrimitive_ae hδ b)
  exact fun _ he => QuadraticGalerkinMatchedDensity.eventually_approximate_matched hδ b he

/-- Every prescribed sequence of strict preterminal times tending to T
allows the quadratic physical width, with one time-independent radiation. -/
theorem quadratic_matched_orbits {T : ℝ} (τ : ℕ → ℝ)
    (ht : ∀ n, τ n<T) (hτ : Tendsto τ atTop (𝓝 T)) :
    ∃ δ : ℝ, ∃ hδ : 0<δ, ∃ b : ℝ, Data hδ b ∧ ∃ m : ℕ → ℕ, StrictMono m ∧
      ∃ z : ∀ n, Fin (count (m n)) → ℂ,
        matchedBehavior (fun t => (T-t)^2) τ (fun n => pow_pos (sub_pos.mpr (ht n)) 2) hδ b m z := by
  have hz : Tendsto (fun n => (T-τ n)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=T)).sub hτ).pow 2
  apply matched_terminal_orbits (by fun_prop)
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hz,Eventually.of_forall (fun n => pow_pos (sub_pos.mpr (ht n)) 2)⟩)

#print axioms matched_terminal_orbits
#print axioms quadratic_matched_orbits
#print axioms orbits_with_radiation
end HBL.TypeIIDynamicSelection.QuadraticGalerkinMatchedOrbit
