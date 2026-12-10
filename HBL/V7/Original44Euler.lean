module
public import HBL.V7.Original44Action
public import HBL.V7.Original29Coordinates

/-! The k = -1 channel. A prescribed singular subtraction and a complex
trace specify the branch, even when the unsubtracted source diverges. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology
namespace HBL.V7.Item44

abbrev Row := ℝ → ℂ
def factor (a : ℂ) (r : ℝ) := exp (a*(Real.log r : ℂ))
def euler (a : ℂ) (p : Row) (r : ℝ) := (r:ℂ)*deriv p r + a*p r
def integrand (a : ℂ) (p F : Row) (r : ℝ) :=
  factor a r * (F r - euler a p r) / (r:ℂ)
def primitive (a : ℂ) (p F : Row) (r : ℝ) :=
  ∫ x in (0:ℝ)..r, integrand a p F x
def coord (a b : ℂ) (p g : Row) (r : ℝ) := factor a r * (g r - p r) - b

def blank (g : Row) := ∀ r : ℝ, r ≤ 0 → g r = 0

structure Source (a : ℂ) (p F : Row) : Prop where
  diff : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ p r
  cont : ContinuousOn (integrand a p F) (Ioi 0)
  int : ∀ r : ℝ, 0 < r → IntegrableOn (integrand a p F) (Ioc 0 r)

structure EulerRow (a b : ℂ) (p F g : Row) : Prop where
  van : blank g
  diff : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ g r
  eqn : ∀ r : ℝ, 0 < r → euler a g r = F r
  trace : Tendsto (coord a b p g) (𝓝[>] 0) (𝓝 0)

variable {a b : ℂ} {p g F : Row} {r : ℝ}

theorem factor_deriv (a : ℂ) (hr : 0 < r) :
    HasDerivAt (factor a) (factor a r * (a/(r:ℂ))) r := by
  simpa only [factor,Complex.ofReal_inv,div_eq_mul_inv] using!
    ((Real.hasDerivAt_log hr.ne').ofReal_comp.const_mul a).cexp

theorem coord_deriv (a b : ℂ) (hr : 0 < r) (hp : DifferentiableAt ℝ p r)
    (hg : DifferentiableAt ℝ g r) :
    HasDerivAt (coord a b p g) (integrand a p (euler a g) r) r := by
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  apply (((factor_deriv a hr).mul (hg.hasDerivAt.sub hp.hasDerivAt)).sub_const b).congr_deriv
  unfold integrand euler
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem primitive_deriv (h : Source a p F) (hr : 0 < r) :
    HasDerivAt (primitive a p F) (integrand a p F r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr (h.int r hr))
    (h.cont.stronglyMeasurableAtFilter isOpen_Ioi r hr) (h.cont.continuousAt (lt_mem_nhds hr))

theorem primitive_zero (h : Source a p F) :
    Tendsto (primitive a p F) (𝓝[>] 0) (𝓝 0) := by
  have hi : IntegrableOn (integrand a p F) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioc]
    exact h.int 1 one_pos
  have hh : Tendsto (primitive a p F) (𝓝[>] 0) (𝓝 (primitive a p F 0)) :=
    (intervalIntegral.continuousOn_primitive_interval hi _ left_mem_uIcc).mono_left
      (nhdsWithin_le_of_mem (by rw [uIcc_of_le zero_le_one]
                                exact mem_of_superset (Ioc_mem_nhdsGT zero_lt_one)
                                  Ioc_subset_Icc_self))
  simpa only [primitive,intervalIntegral.integral_same] using hh

def inverseEuler (a b : ℂ) (p F : Row) (r : ℝ) :=
  if 0 < r then p r + (b + primitive a p F r)/factor a r else 0

theorem recovered (a b : ℂ) (p F : Row) (hr : 0 < r) :
    coord a b p (inverseEuler a b p F) r = primitive a p F r := by
  have hf : factor a r ≠ 0 := exp_ne_zero _
  unfold coord inverseEuler
  rw [ite_eq_left hr,add_sub_cancel_left,mul_div_cancel₀ _ hf,add_sub_cancel_left]

theorem inverse_spec (h : Source a p F) (b : ℂ) :
    EulerRow a b p F (inverseEuler a b p F) := by
  have hd (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ (inverseEuler a b p F) x := by
    have hf : factor a x ≠ 0 := exp_ne_zero _
    apply ((h.diff x hx).add (((primitive_deriv h hx).differentiableAt.const_add b).div
      (factor_deriv a hx).differentiableAt hf)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ite_eq_left hy
  refine ⟨fun x hx => ite_eq_right (not_lt.mpr hx),hd,?_,?_⟩
  · intro x hx
    have hc := coord_deriv a b hx (h.diff x hx) (hd x hx)
    have hk : HasDerivAt (coord a b p (inverseEuler a b p F)) (integrand a p F x) x := by
      apply (primitive_deriv h hx).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hx] with y hy using recovered _ _ _ _ hy
    have he := hc.unique hk
    unfold integrand at he
    exact sub_left_inj.mp (mul_left_cancel₀ (show factor a x ≠ 0 from exp_ne_zero _)
      (div_left_inj' (Complex.ofReal_ne_zero.mpr hx.ne') |>.mp he))
  · apply (primitive_zero h).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (recovered _ _ _ _ hy).symm

theorem EulerRow.identify (h : Source a p F) (hg : EulerRow a b p F g) :
    g = inverseEuler a b p F := by
  have he : EqOn (coord a b p g) (primitive a p F) (Ioi 0) := by
    refine Original29.pin (l := 𝓝[>] (0:ℝ)) (d := integrand a p F) ?_ (fun _ hx => primitive_deriv h hx)
      self_mem_nhdsWithin hg.trace (primitive_zero h)
    intro x hx
    apply (coord_deriv a b hx (h.diff x hx) (hg.diff x hx)).congr_deriv
    unfold integrand
    rw [hg.eqn x hx]
  funext x
  by_cases hx : 0 < x
  · have heq := (he hx).trans (recovered a b p F hx).symm
    unfold coord at heq
    exact sub_left_inj.mp (mul_left_cancel₀ (show factor a x ≠ 0 from exp_ne_zero _)
      (sub_left_inj.mp heq))
  · exact (hg.van x (le_of_not_gt hx)).trans (ite_eq_right hx).symm

#print axioms coord_deriv
#print axioms primitive_zero
#print axioms inverse_spec
#print axioms EulerRow.identify

end HBL.V7.Item44
