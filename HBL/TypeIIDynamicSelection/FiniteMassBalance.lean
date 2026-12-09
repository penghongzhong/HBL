import HBL.TypeIIDynamicSelection.DynamicMassRadius

/-! Ball mass and the projected residual for a field with finitely many spatial modes. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.FiniteMassBalance
open DynamicMassRadius
variable {ι : Type*} [Fintype ι]

def synthesis (φ : ι → ℝ → ℝ) (X : ℝ → ι → ℂ) (t r : ℝ) : ℂ :=
  ∑ i, X t i * (φ i r : ℂ)

def projectionResidual (φ : ι → ℝ → ℝ) (X D : ℝ → ι → ℂ) (t r : ℝ) : ℂ :=
  synthesis φ D t r - Complex.I * synthesis (fun i => deriv (deriv (φ i))) X t r

private def weight (X : ℝ → ι → ℂ) (t : ℝ) (q : ι × ι) : ℝ :=
  (X t q.1).re * (X t q.2).re + (X t q.1).im * (X t q.2).im

private theorem density_expansion (φ : ι → ℝ → ℝ) (X : ℝ → ι → ℂ) (t r : ℝ) :
    ‖synthesis φ X t r‖^2 = ∑ q : ι × ι, weight X t q * (φ q.1 r * φ q.2 r) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [synthesis,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,Finset.sum_mul,Finset.mul_sum,
    Fintype.sum_prod_type,weight]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem joint_mass_regular {φ : ι → ℝ → ℝ} {X D : ℝ → ι → ℂ}
    (hφ : ∀ i, Continuous (φ i)) (hX : ∀ t, HasDerivAt X (D t) t) (t R : ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => massInside (synthesis φ X) p.1 p.2) (t,R) := by
  let g := fun (q : ι × ι) (r : ℝ) => φ q.1 r * φ q.2 r
  have cg (q : ι × ι) : Continuous (g q) := (hφ q.1).mul (hφ q.2)
  have eq (s b : ℝ) : massInside (synthesis φ X) s b =
      ∑ q : ι × ι, weight X s q * ∫ r in (0:ℝ)..b, g q r := by
    unfold massInside
    simp_rw [density_expansion]
    change (∫ r in (0:ℝ)..b, ∑ q : ι × ι, weight X s q * g q r) = _
    have int (i : ι × ι) (_ : i ∈ (Finset.univ : Finset (ι × ι))) :
        IntervalIntegrable (fun r => weight X s i * g i r) volume 0 b :=
      (cg i).intervalIntegrable _ _ |>.const_mul _
    rw [intervalIntegral.integral_finsetSum int]
    simp_rw [intervalIntegral.integral_const_mul]
  simp_rw [eq]
  have hXi (j : ι) : DifferentiableAt ℝ (fun p : ℝ × ℝ => X p.1 j) (t,R) :=
    (show DifferentiableAt ℝ (fun s => X s j) t from
      (hasDerivAt_pi.mp (hX t) j).differentiableAt).comp (f:=Prod.fst) (t,R) differentiableAt_fst
  have hRe (j : ι) : DifferentiableAt ℝ (fun p : ℝ × ℝ => (X p.1 j).re) (t,R) :=
    Complex.reCLM.differentiableAt.comp _ (hXi j)
  have hIm (j : ι) : DifferentiableAt ℝ (fun p : ℝ × ℝ => (X p.1 j).im) (t,R) :=
    Complex.imCLM.differentiableAt.comp _ (hXi j)
  apply DifferentiableAt.fun_sum
  intro q _
  have d := intervalIntegral.integral_hasDerivAt_right
    ((cg q).intervalIntegrable (μ:=volume) 0 R) ((cg q).stronglyMeasurableAtFilter _ _)
    (cg q).continuousAt
  exact (((hRe q.1).mul (hRe q.2)).add ((hIm q.1).mul (hIm q.2))).mul
      (d.differentiableAt.comp (f:=Prod.snd) (g:=fun B : ℝ => ∫ r in (0:ℝ)..B, g q r) (t,R) differentiableAt_snd)

private theorem synth_continuous {φ : ι → ℝ → ℝ} {X : ℝ → ι → ℂ}
    (hφ : ∀ i, Continuous (φ i)) (hX : Continuous X) :
    Continuous (fun p : ℝ × ℝ => synthesis φ X p.1 p.2) := by
  unfold synthesis
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp hX).comp continuous_fst).mul
    (Complex.continuous_ofReal.comp ((hφ i).comp continuous_snd))

private theorem synth_space_deriv {φ : ι → ℝ → ℝ} (hφ : ∀ i, Differentiable ℝ (φ i))
    (X : ℝ → ι → ℂ) (t r : ℝ) :
    HasDerivAt (synthesis φ X t) (synthesis (fun i => deriv (φ i)) X t r) r := by
  unfold synthesis
  apply HasDerivAt.fun_sum
  intro i _
  exact (((hφ i r).hasDerivAt).ofReal_comp).const_mul _

private theorem synth_time_deriv {X D : ℝ → ι → ℂ} (hX : ∀ t, HasDerivAt X (D t) t)
    (φ : ι → ℝ → ℝ) (t r : ℝ) :
    HasDerivAt (fun s => synthesis φ X s r) (synthesis φ D t r) t := by
  unfold synthesis
  apply HasDerivAt.fun_sum
  intro i _
  exact (hasDerivAt_pi.mp (hX t) i).mul_const _

/-- The actual coefficient equation and twice continuously differentiable
basis functions give the mass balance at every time and every radius. -/
theorem finite_regularity_balance {φ : ι → ℝ → ℝ} {X D : ℝ → ι → ℂ}
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hφ' : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hφ'' : ∀ i, Continuous (deriv (deriv (φ i))))
    (hX : ∀ t, HasDerivAt X (D t) t) (hD : Continuous D) (t R : ℝ) :
    Continuous (synthesis φ X t) ∧
    DifferentiableAt ℝ (fun p : ℝ × ℝ => massInside (synthesis φ X) p.1 p.2) (t,R) ∧
    HasDerivAt (fun s => massInside (synthesis φ X) s R)
      (-2 * effectiveFlux (synthesis φ X) (projectionResidual φ X D) t R) t := by
  have cx : Continuous X := continuous_iff_continuousAt.mpr (fun s => (hX s).continuousAt)
  let A := synthesis (fun i => deriv (deriv (φ i))) X
  have cf := synth_continuous (fun i => (hφ i).continuous) cx
  have ct := synth_continuous (fun i => (hφ i).continuous) hD
  have ca := synth_continuous hφ'' cx
  have ce : Continuous (fun p : ℝ × ℝ => projectionResidual φ X D p.1 p.2) :=
    ct.sub (continuous_const.mul ca)
  have cf' (s : ℝ) : Continuous (synthesis φ X s) :=
    cf.comp (continuous_const.prodMk continuous_id)
  refine ⟨cf' t,joint_mass_regular (fun i => (hφ i).continuous) hX t R,?_⟩
  apply local_mass_balance_of_equation (A:=A) (V:=fun _ _ => 0) (δ:=1) (by norm_num)
    (fun s _ => cf' s) (ce.comp (continuous_const.prodMk continuous_id))
    (ca.comp (continuous_const.prodMk continuous_id))
  · simp only [Complex.ofReal_zero,zero_mul,add_zero]
    change ContinuousOn (fun p : ℝ × ℝ => 2 * (star (synthesis φ X p.1 p.2) *
      (Complex.I * synthesis (fun i => deriv (deriv (φ i))) X p.1 p.2 +
        projectionResidual φ X D p.1 p.2)).re) _
    apply Continuous.continuousOn
    exact continuous_const.mul (Complex.continuous_re.comp
      (cf.star.mul ((continuous_const.mul ca).add ce)))
  · intro r _
    have eq : deriv (synthesis φ X t) = synthesis (fun i => deriv (φ i)) X t :=
      funext (fun x => (synth_space_deriv hφ X t x).deriv)
    rw [eq]
    exact ⟨(synth_space_deriv hφ X t r).differentiableAt,synth_space_deriv hφ' X t r⟩
  · intro s _ r _
    simpa [A,projectionResidual] using synth_time_deriv hX φ s r

/-- A real multiplication potential drops out pointwise from the integrated
mass source, including for an unbounded spatial potential. -/
theorem effectiveFlux_of_realPotential (F e : ℝ → ℝ → ℂ) (V : ℝ → ℝ → ℝ)
    (t R : ℝ) :
    effectiveFlux F (fun s r => e s r - Complex.I * (V s r : ℝ) * F s r) t R =
      effectiveFlux F e t R := by
  unfold effectiveFlux
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  ring

#print axioms joint_mass_regular
#print axioms finite_regularity_balance
#print axioms effectiveFlux_of_realPotential
end HBL.TypeIIDynamicSelection.FiniteMassBalance
