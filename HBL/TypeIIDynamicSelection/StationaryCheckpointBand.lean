import HBL.TypeIIDynamicSelection.GroundMassThreshold
import HBL.TypeIIDynamicSelection.GalerkinFluxCriterion
import HBL.TypeIIDynamicSelection.ActualHartreeCriticalRadialLaplacianScaling
import HBL.TypeIIDynamicSelection.ActualHartreeCriticalNonlinearityScaling

/-! A genuine stationary solution at a single chosen scale realizes the
quadratic-radius observations on one dyadic interval of time to the endpoint.
Two successive intervals force a change away from a single stationary scale. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.StationaryCheckpointBand
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open QuadraticBubbleCoordinate QuadraticTypeII TerminalMassRigidity

def physical (λ₀ : ℝ) := rescalePhysicalRadiation λ₀ (fun r => (bubble r : ℂ))

theorem stationary_equation {λ₀ r : ℝ} (hλ : 0<λ₀) (hr : 0<r) :
    complexRadialLaplacian (physical λ₀) r+complexRadialHartreeNonlinearity (physical λ₀) r=0 := by
  let W := fun x : ℝ => (bubble x : ℂ)
  have smo : ContDiff ℝ (⊤ : ℕ∞) W := Complex.ofRealCLM.contDiff.comp bubble_contDiff_infty
  have ds := contDiff_infty_iff_deriv.mp smo
  have dr := contDiff_infty_iff_deriv.mp bubble_contDiff_infty
  have hb := bubble_radialHartree_stationary (mul_pos hλ hr)
  have base : complexRadialLaplacian W (λ₀*r)+complexRadialHartreeNonlinearity W (λ₀*r)=0 := by
    dsimp only [W]
    rw [complexRadialLaplacian_ofReal bubble (fun x _ => dr.1 x) (mul_pos hλ hr)
      ((contDiff_infty_iff_deriv.mp dr.2).1 _),complexRadialHartreeNonlinearity_ofReal]
    exact_mod_cast hb
  change complexRadialLaplacian (rescalePhysicalRadiation λ₀ W) r+_=_
  rw [actual_Hartree_critical_rescaled_radial_Laplacian λ₀ r hλ hr W (fun x => ds.1 _)
    ((contDiff_infty_iff_deriv.mp ds.2).1 _)]
  change _+complexRadialHartreeNonlinearity (rescalePhysicalRadiation λ₀ W) r=_
  rw [actual_Hartree_critical_scaled_nonlinearity λ₀ r hλ W,←mul_add,base,mul_zero]

theorem physical_eq_rayField {λ₀ r : ℝ} (hλ : 0<λ₀) (hr : 0<r) :
    rayField (ground hλ) r=physical λ₀ r := by
  rw [rayField,ground_primitive hλ hr]
  unfold physical rescalePhysicalRadiation bubbleMassField
  push_cast
  field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']

theorem ground_signal_eq {λ₀ r : ℝ} (hλ : 0<λ₀) (hr : 0<r) :
    (probe (energyPrimitive (ground hλ)) r)^2*(1+(λ₀*r)^2)=λ₀*r := by
  have w : 0≤bubbleMassField λ₀ r := by unfold bubbleMassField bubble; positivity
  rw [probe,ground_primitive hλ hr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg w]
  unfold bubbleMassField bubble
  rw [div_pow,mul_pow,mul_pow,inv_pow,Real.sq_sqrt hλ.le,Real.sq_sqrt hr.le,Real.sq_sqrt (by positivity)]
  field_simp

theorem one_dyadic_band {T d : ℝ} (hd : 0<d) :
    ∃ λ₀ : ℝ, ∃ hλ : 0<λ₀, ‖ground hλ‖≤Real.sqrt Real.pi ∧
      (∀ r : ℝ, 0<r → complexRadialLaplacian (physical λ₀) r+
        complexRadialHartreeNonlinearity (physical λ₀) r=0) ∧
      ∀ t∈Icc (T-d) (T-d/2), let r := (T-t)^2
        Real.sqrt (2/5:ℝ)≤(T-t)*‖physical λ₀ r‖ ∧
        (T-t)*‖physical λ₀ r‖≤Real.sqrt (1/2:ℝ) := by
  let l := 2/d^2
  have hl : 0<l := by dsimp [l]; positivity
  refine ⟨l,hl,ground_bound hl,fun _ hr => stationary_equation hl hr,?_⟩
  intro t ht
  let r := (T-t)^2
  have low : d/2≤T-t := by linarith [ht.2]
  have high : T-t≤d := by linarith [ht.1]
  have hp := (half_pos hd).trans_le low
  have hr : 0<r := sq_pos_of_pos hp
  have hmul : l*r=2*r/d^2 := by dsimp only [l]; ring
  have xl : 1/2≤l*r := by
    rw [hmul,le_div_iff₀ (sq_pos_of_pos hd)]
    nlinarith only [(sq_le_sq₀ (half_pos hd).le hp.le).2 low]
  have xu : l*r≤2 := by
    rw [hmul,div_le_iff₀ (sq_pos_of_pos hd)]
    nlinarith only [(sq_le_sq₀ hp.le hd.le).2 high]
  let g := probe (energyPrimitive (ground hl)) r
  have gpos : 0≤g := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have ident : g^2*(1+(l*r)^2)=l*r := ground_signal_eq hl hr
  have good : 2/5≤g^2 := by
    by_contra! bad
    nlinarith only [ident,mul_pos (sub_pos.mpr bad) (by positivity : 0<1+(l*r)^2),
      mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr xu)]
  have cap : g≤Real.sqrt (1/2:ℝ) := GroundMassThreshold.ground_probe_bound hl hr
  have equal := GalerkinFluxCriterion.amplitude_probe_identity (ground hl) hr
  rw [physical_eq_rayField hl hr, show Real.sqrt r=T-t from Real.sqrt_sq hp.le,mul_comm] at equal
  change _≤(T-t)*‖physical l r‖ ∧ (T-t)*‖physical l r‖≤_
  rw [equal]
  exact ⟨(Real.sqrt_le_sqrt good).trans_eq (Real.sqrt_sq gpos),cap⟩

private theorem signal_scale {λ₀ r : ℝ} (hλ : 0<λ₀) (hr : 0<r)
    (h : 1/2≤probe (energyPrimitive (ground hλ)) r) : 1/4<λ₀*r ∧ λ₀*r<4 := by
  let g := probe (energyPrimitive (ground hλ)) r
  let x := λ₀*r
  have iden : g^2*(1+x^2)=x := ground_signal_eq hλ hr
  have h' : (1/2:ℝ)≤g := h
  have sq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (by linarith : 0≤g)).2 h'
  have q : 1+x^2≤4*x := by nlinarith only [iden,mul_le_mul_of_nonneg_right sq (by positivity : 0≤1+x^2)]
  have xp : 0<x := mul_pos hλ hr
  constructor
  · nlinarith only [q,sq_pos_of_pos xp]
  · by_contra! bad
    nlinarith only [q,mul_nonneg (sub_nonneg.mpr bad) xp.le]

theorem no_two_dyadic_bands {λ₀ d : ℝ} (hλ : 0<λ₀) (hd : 0<d) :
    ¬(1/2≤probe (energyPrimitive (ground hλ)) (d^2) ∧
      1/2≤probe (energyPrimitive (ground hλ)) ((d/4)^2)) := by
  rintro ⟨h₁,h₂⟩
  have hi := (signal_scale hλ (sq_pos_of_pos hd) h₁).2
  have lo := (signal_scale hλ (sq_pos_of_pos (by positivity)) h₂).1
  nlinarith only [hi,lo]

#print axioms stationary_equation
#print axioms ground_signal_eq
#print axioms one_dyadic_band
#print axioms no_two_dyadic_bands
end HBL.TypeIIDynamicSelection.StationaryCheckpointBand
