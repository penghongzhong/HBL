import HBL.V7.Item14CartesianScaling

/-! Exact time-dependent pullback, without assuming either PDE. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace HBL.V7.Item14

def lift (T ν γ : ℝ) (v : Flow) : Flow :=
  fun t => scaled (scale T ν t) (angle T γ t) (v (clock T ν t))

def physicalResidual (u : Flow) (t : ℝ) (x : X) : ℂ :=
  Complex.I * deriv (fun r => u r x) t + Laplacian.laplacian (u t) x + hartree (u t) x

def normalizedResidual (ν γ : ℝ) (v : Flow) (s : ℝ) (y : X) : ℂ :=
  physicalResidual v s y +
    Complex.I * ((beta ν / s : ℝ) : ℂ) * dil (v s) y +
    ((omega ν γ / s : ℝ) : ℂ) * v s y

def JointRegular (v : Flow) (s : ℝ) (y : X) : Prop :=
  DifferentiableAt ℝ (fun p : ℝ × X => v p.1 p.2) (s,y)

theorem joint_chain (v : Flow) (s l : ℝ → ℝ) (t ds dl : ℝ) (x : X)
    (hs : HasDerivAt s ds t) (hl : HasDerivAt l dl t)
    (hv : JointRegular v (s t) (l t • x)) :
    HasDerivAt (fun r => v (s r) (l r • x))
      ((ds : ℂ)*deriv (fun r => v r (l t • x)) (s t) +
       (dl : ℂ)*fderiv ℝ (v (s t)) (l t • x) x) t := by
  let F := fun p : ℝ × X => v p.1 p.2
  let L := fderiv ℝ F (s t,l t • x)
  have h : HasFDerivAt F L (s t,l t • x) := hv.hasFDerivAt
  have ht : HasDerivAt (fun z => v z (l t • x)) (L (1,0)) (s t) := by
    have h0 := (hasDerivAt_id' (s t)).prodMk (hasDerivAt_const (s t) (l t • x))
    exact h.comp_hasDerivAt (s t) h0
  have hx : fderiv ℝ (v (s t)) (l t • x) x = L (0,x) := by
    have h0 := (hasFDerivAt_const (s t) (l t • x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (l t • x))
    have h1 := h.comp (l t • x) h0
    change fderiv ℝ (F ∘ Prod.mk (s t)) (l t • x) x = _
    rw [h1.fderiv]
    simp
  have hc := h.comp_hasDerivAt t (hs.prodMk (hl.smul_const x))
  have he : (ds, dl • x) = ds • ((1,0) : ℝ × X) + dl • ((0,x) : ℝ × X) := by
    ext <;> simp
  rw [ht.deriv,hx]
  have hj : L (ds,dl • x) = (ds : ℂ) * L (1,0) + (dl : ℂ) * L (0,x) := by
    rw [he,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  rw [← hj]
  exact hc

theorem phase_jet (g : ℝ → ℝ) (t dg : ℝ) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun r => phase (g r)) (phase (g t) * Complex.I * (dg : ℂ)) t := by
  have h := (Complex.hasDerivAt_exp (Complex.I * (g t : ℂ))).comp t
    (hg.ofReal_comp.const_mul Complex.I)
  rw [mul_assoc]
  exact h

private theorem time_algebra (l b w : ℝ) (hl : 0 < l) (P z zt zx : ℂ) :
    Complex.I * ((P * Complex.I * ((-w*l^2 : ℝ) : ℂ) * (Real.sqrt l : ℂ) +
      P * ((b*l^3/(2*Real.sqrt l) : ℝ) : ℂ)) * z +
      P * (Real.sqrt l : ℂ) * (((l^2 : ℝ) : ℂ)*zt + ((b*l^3 : ℝ) : ℂ)*zx)) =
      P * (Real.sqrt l : ℂ) * (l : ℂ)^2 *
        (Complex.I * zt + Complex.I * (b : ℂ) * (z/2 + (l : ℂ)*zx) + (w : ℂ)*z) := by
  have hs : b*l^3/(2*Real.sqrt l) = b*l^2*Real.sqrt l/2 := by
    have hn := (Real.sqrt_pos.mpr hl).ne'
    field_simp
    rw [Real.sq_sqrt hl.le]
  rw [hs]
  push_cast
  ring_nf
  norm_num [Complex.I_sq]

theorem time_pullback (T ν γ t : ℝ) (v : Flow) (x : X)
    (hν : 1 < ν) (ht : t < T)
    (hv : JointRegular v (clock T ν t) (scale T ν t • x)) :
    let s := clock T ν t
    let l := scale T ν t
    let y := l • x
    Complex.I * deriv (fun z => lift T ν γ v z x) t =
      phase (angle T γ t) * (Real.sqrt l : ℂ) * (l : ℂ)^2 *
      (Complex.I * deriv (fun z => v z y) s +
        Complex.I * ((beta ν/s : ℝ) : ℂ) * dil (v s) y +
        ((omega ν γ/s : ℝ) : ℂ)*v s y) := by
  obtain ⟨hl,_,hs',hl',hg'⟩ := clock_jets T ν γ t hν ht
  have hc := joint_chain v (clock T ν) (scale T ν) t _ _ x hs' hl' hv
  have hp := phase_jet (angle T γ) t _ hg'
  have hD := ((hp.mul (hl'.sqrt hl.ne').ofReal_comp).mul hc).deriv
  change deriv (fun z => lift T ν γ v z x) t = _ at hD
  dsimp only
  rw [hD]
  unfold dil
  rw [map_smul,Complex.real_smul]
  exact time_algebra _ _ _ hl _ _ _ _

theorem residual_identity (T ν γ t : ℝ) (v : Flow) (x : X)
    (hν : 1 < ν) (ht : t < T)
    (hv : JointRegular v (clock T ν t) (scale T ν t • x))
    (hv2 : ContDiff ℝ 2 (v (clock T ν t))) :
    physicalResidual (lift T ν γ v) t x =
      phase (angle T γ t) * (Real.sqrt (scale T ν t) : ℂ) * (scale T ν t : ℂ)^2 *
      normalizedResidual ν γ v (clock T ν t) (scale T ν t • x) := by
  have hl := (clock_jets T ν γ t hν ht).1
  unfold physicalResidual
  rw [time_pullback T ν γ t v x hν ht hv]
  change _ + Laplacian.laplacian (scaled (scale T ν t) (angle T γ t)
    (v (clock T ν t))) x + hartree (scaled (scale T ν t) (angle T γ t)
    (v (clock T ν t))) x = _
  rw [lap_scale _ _ _ hv2 x,hartree_scale _ _ hl]
  unfold normalizedResidual physicalResidual
  ring

theorem physical_iff_normalized (T ν γ t : ℝ) (v : Flow)
    (hν : 1 < ν) (ht : t < T)
    (hv : ∀ y : X, JointRegular v (clock T ν t) y)
    (hv2 : ContDiff ℝ 2 (v (clock T ν t))) :
    (∀ x : X, physicalResidual (lift T ν γ v) t x = 0) ↔
      ∀ y : X, normalizedResidual ν γ v (clock T ν t) y = 0 := by
  have hl := (clock_jets T ν γ t hν ht).1
  have he (x : X) : physicalResidual (lift T ν γ v) t x = 0 ↔
      normalizedResidual ν γ v (clock T ν t) (scale T ν t • x) = 0 := by
    rw [residual_identity T ν γ t v x hν ht (hv _) hv2]
    have hp : phase (angle T γ t) ≠ 0 := Complex.exp_ne_zero _
    have hc : (scale T ν t : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have hs : (Real.sqrt (scale T ν t) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hl).ne'
    exact mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero hp hs) (pow_ne_zero 2 hc))
  constructor
  · intro hu y
    have hy := (he ((scale T ν t)⁻¹ • y)).mp (hu _)
    rwa [smul_inv_smul₀ hl.ne'] at hy
  · intro hv' x
    exact (he x).mpr (hv' _)

#print axioms joint_chain
#print axioms time_pullback
#print axioms residual_identity
#print axioms physical_iff_normalized
end HBL.V7.Item14
