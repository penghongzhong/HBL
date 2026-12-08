import HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Integration by parts for the canonical radial energy primitive at the Dirichlet endpoint. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticPrimitivePairing
open TerminalMassRigidity QuadraticWeakLimit QuadraticSourcePrimitive

private theorem ftc {f d : ℝ → ℂ} {a b : ℝ} (h : AbsolutelyContinuousOnInterval f a b)
    (hi : IntervalIntegrable d volume a b) (hj : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt f (d x) x) :
    (∫x in a..b, d x) = f b-f a := by
  have scalar (L : ℂ →L[ℝ] ℝ) : L (∫x in a..b, d x) = L (f b-f a) := by
    rw [← L.intervalIntegral_comp_comm hi,map_sub]
    change _ = (L ∘ f) b - (L ∘ f) a
    rw [← (L.lipschitzWith.comp_absolutelyContinuousOnInterval h).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hj] with x hx hp
    exact (L.hasFDerivAt.comp_hasDerivAt x (hx (uIoc_subset_uIcc hp))).deriv.symm
  exact Complex.ext (scalar Complex.reCLM) (scalar Complex.imCLM)

set_option maxHeartbeats 1600000 in
/-- A smooth real test may take any value at the origin. -/
theorem primitive_parts (q : RayL2) (η : ℝ → ℝ) (hs : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    testedField (deriv η) q = -(∫r in Ioi (0:ℝ), q r*(η r : ℂ)) := by
  obtain ⟨R,hR⟩ := hc.bddAbove
  let b := |R|+1
  have hb : 0≤b := by dsimp [b]; positivity
  have out (r : ℝ) (hr : b≤r) : η r=0 ∧ deriv η r=0 := by
    have hn : r ∉ tsupport η := fun h => by have := hR h; dsimp [b] at hr; linarith [le_abs_self R]
    exact ⟨image_eq_zero_of_notMem_tsupport hn,by_contra fun h => hn (support_deriv_subset h)⟩
  have qI : IntervalIntegrable (fun r => q r) volume 0 b :=
    (((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  let f := fun r : ℝ => energyPrimitive q r*(η r : ℂ)
  let A := fun r : ℝ => q r*(η r : ℂ)
  let B := fun r : ℝ => energyPrimitive q r*((deriv η r : ℝ):ℂ)
  have ia : IntervalIntegrable A volume 0 b := qI.mul_continuousOn (Complex.continuous_ofReal.comp hs.continuous).continuousOn
  have ib : IntervalIntegrable B volume 0 b := ((continuous_primitive _).mul
    (Complex.continuous_ofReal.comp (hs.continuous_deriv (by simp)))).intervalIntegrable _ _
  have acη : AbsolutelyContinuousOnInterval η 0 b := (hs.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have ac : AbsolutelyContinuousOnInterval f 0 b := (acη.fun_smul (primitive_AC q le_rfl hb)).congr (by intro y _; simp [f,Complex.real_smul,mul_comm])
  have z : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
  have eq := ftc (f:=f) (d:=A+B) ac (ia.add ib) (by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (primitive_jet q),z] with r h hn hr
    have hpos := lt_of_le_of_ne ((uIcc_of_le hb ▸ hr).1) (Ne.symm hn)
    exact (h hpos).mul (hs.differentiable (by simp) r).hasDerivAt.ofReal_comp)
  have eA : (∫r in Ioi (0:ℝ), A r) = ∫r in (0:ℝ)..b, A r := by
    rw [intervalIntegral.integral_of_le hb]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ h => h.1)
    intro r hr
    have ht : b≤r := le_of_lt (lt_of_not_ge (fun h => hr.2 ⟨hr.1,h⟩))
    simp [A,(out r ht).1]
  have eB : testedField (deriv η) q = ∫r in (0:ℝ)..b, B r := by
    rw [intervalIntegral.integral_of_le hb]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    by_cases hp : 0<r
    · simp [B,(out r (le_of_lt (lt_of_not_ge (fun h => hr ⟨hp,h⟩)))).2]
    · simp [B,energyPrimitive,Ioc_eq_empty_of_le (le_of_not_gt hp)]
  change testedField (deriv η) q = -(∫r in Ioi (0:ℝ), A r)
  rw [eA,eB]
  simp only [Pi.add_apply] at eq
  rw [intervalIntegral.integral_add ia ib] at eq
  have fb : f b=0 := by simp [f,(out b le_rfl).1]
  have f0 : f 0=0 := by simp [f,energyPrimitive]
  rw [fb,f0,sub_zero] at eq
  exact eq_neg_of_add_eq_zero_right eq

#print axioms primitive_parts
end HBL.TypeIIDynamicSelection.QuadraticPrimitivePairing
