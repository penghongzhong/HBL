import HBL.TypeIIDynamicSelection.MovingHartreeWork
/-! Quadratic cancellation and a quantitative bound on the true moving
background work. The cross terms of the two density variables cancel after
swapping the symmetric radial kernel. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.HartreeBackgroundRemainder
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
open HBL.TypeIIDynamicSelection.MovingHartreeWork

private structure Terms where
  base : ℝ
  first : ℝ
  rest : ℝ

private def Terms.total (p : Terms) := p.base + p.first + p.rest
private def Terms.mul (p q : Terms) : Terms := ⟨p.base*q.base,
  p.first*q.base + p.base*q.first,
  p.rest*q.base + p.total*q.rest + (p.first+p.rest)*q.first⟩

private theorem total_mul (p q : Terms) : (p.mul q).total = p.total*q.total := by
  dsimp [Terms.total,Terms.mul]
  ring

private structure Bounds (p : Terms) (e A n m : ℝ) : Prop where
  pos : 0 ≤ A
  lin_pos : 0 ≤ n
  rest_pos : 0 ≤ m
  h0 : |p.base| ≤ A
  h1 : |p.first| ≤ (n*e)*A
  h2 : |p.rest| ≤ (m*e^2)*A

private theorem bounds_mul {p q : Terms} {e A B n m k l : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (P : Bounds p e A n m) (Q : Bounds q e B k l) :
    Bounds (p.mul q) e (A*B) (n+k) (m+(1+n+m)*l+(n+m)*k) := by
  have hA := P.pos
  have hB := Q.pos
  have hn := P.lin_pos
  have hm := P.rest_pos
  have hk := Q.lin_pos
  have hl := Q.rest_pos
  have he2 : e^2 ≤ e := by nlinarith [mul_nonneg he (sub_nonneg.mpr he')]
  have hsum : |p.first+p.rest| ≤ (n+m)*e*A := by
    calc
      _ ≤ |p.first|+|p.rest| := abs_add_le _ _
      _ ≤ (n*e)*A+(m*e^2)*A := add_le_add P.h1 P.h2
      _ ≤ (n*e)*A+(m*e)*A := by gcongr
      _ = _ := by ring
  have htot : |p.total| ≤ (1+n+m)*A := by
    calc
      _ = |p.base+(p.first+p.rest)| := by rw [Terms.total,add_assoc]
      _ ≤ |p.base|+|p.first+p.rest| := abs_add_le _ _
      _ ≤ A+(n+m)*e*A := add_le_add P.h0 hsum
      _ ≤ A+(n+m)*1*A := by gcongr
      _ = _ := by ring
  refine ⟨by positivity,by positivity,by positivity,?_,?_,?_⟩
  · dsimp [Terms.mul]
    rw [abs_mul]
    gcongr
    · exact P.h0
    · exact Q.h0
  · dsimp [Terms.mul]
    calc
      _ ≤ |p.first*q.base|+|p.base*q.first| := abs_add_le _ _
      _ ≤ (n*e*A)*B + A*(k*e*B) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul P.h1 Q.h0 (abs_nonneg _) (by positivity))
          (mul_le_mul P.h0 Q.h1 (abs_nonneg _) hA)
      _ = _ := by ring
  · dsimp only [Terms.mul]
    calc
      _ ≤ (|p.rest*q.base|+|p.total*q.rest|) + |(p.first+p.rest)*q.first| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ (m*e^2*A)*B + ((1+n+m)*A)*(l*e^2*B) + ((n+m)*e*A)*(k*e*B) := by
        simp only [abs_mul]
        exact add_le_add (add_le_add (mul_le_mul P.h2 Q.h0 (abs_nonneg _) (by positivity))
          (mul_le_mul htot Q.h2 (abs_nonneg _) (by positivity)))
          (mul_le_mul hsum Q.h1 (abs_nonneg _) (by positivity))
      _ = _ := by ring

private def squareTerms (a h : ℂ) : Terms := ⟨‖a‖^2, 2*⟪a,h⟫_ℝ, ‖h‖^2⟩
private def pairingTerms (a h d : ℂ) : Terms := ⟨⟪a,d⟫_ℝ,⟪h,d⟫_ℝ,0⟩

private theorem square_total (a h : ℂ) : (squareTerms a h).total = ‖a+h‖^2 := by
  rw [norm_add_sq_real]
  rfl

private theorem pairing_total (a h d : ℂ) : (pairingTerms a h d).total = ⟪a+h,d⟫_ℝ := by
  simp [pairingTerms,Terms.total,inner_add_left]

private theorem square_bounds {a h : ℂ} {e A : ℝ} (_he : 0 ≤ e) (ha : ‖a‖ ≤ A) (hh : ‖h‖ ≤ e*A) :
    Bounds (squareTerms a h) e (A^2) 2 1 := by
  have hA := (norm_nonneg _).trans ha
  refine ⟨sq_nonneg _,by norm_num,zero_le_one,?_,?_,?_⟩
  · dsimp [squareTerms]
    rw [abs_of_nonneg (sq_nonneg _)]
    gcongr
  · dsimp [squareTerms]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*(A*(e*A)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (Real.norm_eq_abs _ ▸ (norm_inner_le_norm _ _)).trans (mul_le_mul ha hh (norm_nonneg _) hA)
      _ = _ := by ring
  · dsimp [squareTerms]
    rw [abs_of_nonneg (sq_nonneg _),one_mul,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hh _

private theorem pairing_bounds {a h d : ℂ} {e A : ℝ} (he : 0 ≤ e) (ha : ‖a‖ ≤ A)
    (hh : ‖h‖ ≤ e*A) (hd : ‖d‖ ≤ A) :
    Bounds (pairingTerms a h d) e (A^2) 1 0 := by
  have hA := (norm_nonneg _).trans ha
  refine ⟨sq_nonneg _,zero_le_one,le_rfl,?_,?_,by simp [pairingTerms]⟩
  · dsimp [pairingTerms]
    rw [pow_two]
    exact (Real.norm_eq_abs _ ▸ (norm_inner_le_norm _ _)).trans (mul_le_mul ha hd (norm_nonneg _) hA)
  · dsimp [pairingTerms]
    calc
      _ ≤ (e*A)*A := (Real.norm_eq_abs _ ▸ (norm_inner_le_norm _ _)).trans
        (mul_le_mul hh hd (norm_nonneg _) (by positivity))
      _ = _ := by ring

private theorem half_taylor {v g d : ℝ → ℂ} {E : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hv : ∀ r, ‖v r‖ ≤ E r) (hg : ∀ r, ‖g r‖ ≤ e * E r) (hd : ∀ r, ‖d r‖ ≤ E r) (z : ℝ × ℝ) :
    |half (fun x => v x + g x) d z - half v d z - halfBackground v g d z| ≤ 120*e^2*envelope E z := by
  let X := squareTerms (v z.1) (g z.1)
  let L := pairingTerms (v z.1) (g z.1) (d z.1)
  let Y := squareTerms (v z.2) (g z.2)
  let P := ((X.mul L).mul Y).mul Y
  have hX := square_bounds he (hv z.1) (hg z.1)
  have hL := pairing_bounds he (hv z.1) (hg z.1) (hd z.1)
  have hY := square_bounds he (hv z.2) (hg z.2)
  have hr := (bounds_mul he he' (bounds_mul he he' (bounds_mul he he' hX hL) hY) hY).h2
  have hr' : |P.rest| ≤ 120*e^2*(E z.1^4*E z.2^4) := by
    apply hr.trans_eq
    ring
  have hsum : kernel z * P.total = half (fun x => v x + g x) d z := by
    dsimp only [P]
    rw [total_mul,total_mul,total_mul,square_total,pairing_total,square_total]
    unfold half
    ring
  have hbase : kernel z * P.base = half v d z := by
    dsimp [P,X,L,Y,Terms.mul,squareTerms,pairingTerms,half]
    ring
  have hlin : kernel z * P.first = halfBackground v g d z := by
    dsimp [P,X,L,Y,Terms.mul,squareTerms,pairingTerms,halfBackground]
    ring
  rw [← hsum,← hbase,← hlin,show kernel z * P.total - kernel z * P.base - kernel z * P.first =
      kernel z * P.rest by unfold Terms.total; ring,abs_mul]
  calc
    _ ≤ |kernel z| *(120*e^2*(E z.1^4*E z.2^4)) := mul_le_mul_of_nonneg_left hr' (abs_nonneg _)
    _ = _ := by unfold envelope; ring


private theorem kernel_swap (z : ℝ × ℝ) : kernel z.swap = kernel z := by
  unfold kernel hartreeRadialLog
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [abs_sub_comm z.2 z.1,add_comm z.2 z.1]
  ring

/-- Symmetry of the Hessian of the true symmetric potential. The two row
densities individually need not be symmetric in the test functions. -/
theorem integrated_background_symmetric (v d g : ℝ → ℂ)
    (hA : Integrable (halfBackground v d g) (rayMeasure.prod rayMeasure))
    (hB : Integrable (halfBackground v g d) (rayMeasure.prod rayMeasure)) :
    (∫z, halfBackground v d g z ∂rayMeasure.prod rayMeasure) =
      (∫z, halfBackground v g d z ∂rayMeasure.prod rayMeasure) := by
  have hsym (z : ℝ × ℝ) :
      halfBackground v d g z + halfBackground v d g z.swap =
        halfBackground v g d z + halfBackground v g d z.swap := by
    unfold halfBackground
    rw [kernel_swap]
    simp only [Prod.fst_swap,Prod.snd_swap]
    rw [real_inner_comm (d z.1) (g z.1),real_inner_comm (d z.2) (g z.2)]
    ring
  have hswA : Integrable (fun z => halfBackground v d g z.swap) (rayMeasure.prod rayMeasure) := hA.swap
  have hswB : Integrable (fun z => halfBackground v g d z.swap) (rayMeasure.prod rayMeasure) := hB.swap
  have hh := integral_congr_ae (μ:=rayMeasure.prod rayMeasure) (Eventually.of_forall hsym)
  rw [integral_add hA hswA,integral_add hB hswB,integral_prod_swap,integral_prod_swap] at hh
  linarith

/-- The moving work is a genuine second-order remainder. The estimate
has no residual constant or linear term at zero error. -/
theorem quadratic_background_work {v g d : ℝ → ℂ} {E : ℝ → ℝ} {e : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1)
    (mv : Measurable v) (mg : Measurable g) (md : Measurable d)
    (hE : Integrable (envelope E) (rayMeasure.prod rayMeasure))
    (hv : ∀ r, ‖v r‖ ≤ E r) (hg : ∀ r, ‖g r‖ ≤ e * E r) (hd : ∀ r, ‖d r‖ ≤ E r) :
    |backgroundWork v d g| ≤ 120*e^2*(∫z, envelope E z ∂rayMeasure.prod rayMeasure) := by
  let W := fun r => v r + g r
  have hgE (r : ℝ) : ‖g r‖ ≤ E r := (hg r).trans (mul_le_of_le_one_left ((norm_nonneg _).trans (hv r)) he')
  have hi {a b : ℝ → ℂ} (ma : Measurable a) (mb : Measurable b)
      (ha : ∀ r, ‖a r‖ ≤ E r) (hb : ∀ r, ‖b r‖ ≤ E r) :
      Integrable (half a b) (rayMeasure.prod rayMeasure) :=
    hE.mono' (half_meas ma mb).aestronglyMeasurable (Eventually.of_forall (half_bound ha hb))
  have bi {a b : ℝ → ℂ} (ma : Measurable a) (mb : Measurable b)
      (ha : ∀ r, ‖a r‖ ≤ E r) (hb : ∀ r, ‖b r‖ ≤ E r) :
      Integrable (halfBackground v a b) (rayMeasure.prod rayMeasure) :=
    (hE.const_mul 7).mono' (background_meas mv ma mb).aestronglyMeasurable
      (Eventually.of_forall (background_bound hv ha hb))
  have hE0 (r : ℝ) := (norm_nonneg _).trans (hv r)
  have bW (r : ℝ) : ‖W r‖ ≤ 2*E r :=
    (norm_add_le _ _).trans (by linarith [hv r,hgE r])
  have bd (r : ℝ) : ‖d r‖ ≤ 2*E r := (hd r).trans (by linarith [hE0 r])
  have h2E (z : ℝ × ℝ) : envelope (fun r => 2*E r) z = 256*envelope E z := by
    unfold envelope
    ring
  have iW : Integrable (half W d) (rayMeasure.prod rayMeasure) :=
    (hE.const_mul 256).mono' (half_meas (mv.add mg) md).aestronglyMeasurable
      (Eventually.of_forall fun z => (half_bound bW bd z).trans_eq (h2E z))
  have iV := hi mv md hv hd
  have iB := bi mg md hgE hd
  have hs := integrated_background_symmetric v d g (bi md mg hd hgE) iB
  let T := fun z => half W d z - half v d z - halfBackground v g d z
  have iT : Integrable T (rayMeasure.prod rayMeasure) := (iW.sub iV).sub iB
  have hsplit : work (nonlinDiff v g) d = work (complexRadialHartreeNonlinearity W) d -
      work (complexRadialHartreeNonlinearity v) d := by
    unfold work nonlinDiff
    simp only [inner_sub_left,mul_sub]
    exact integral_sub (force_integrable iW) (force_integrable iV)
  have hh : backgroundWork v d g = -(∫z, T z ∂rayMeasure.prod rayMeasure) := by
    unfold T backgroundWork
    have hsub := integral_sub (iW.sub iV) iB
    simp only [Pi.sub_apply] at hsub
    rw [hs,hsplit,hsub,integral_sub iW iV,half_as_force _ _ iW,half_as_force _ _ iV]
    unfold work
    ring
  rw [hh,abs_neg]
  calc
    _ ≤ ∫z, ‖T z‖ ∂rayMeasure.prod rayMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫z, 120*e^2*envelope E z ∂rayMeasure.prod rayMeasure := by
      apply integral_mono iT.norm (hE.const_mul _)
      intro z
      exact half_taylor he he' hv hg hd z
    _ = _ := integral_const_mul _ _


/-- Exact linearity in the true background velocity, including the
convolution contribution from each variable. -/
theorem background_velocity_smul (v d g : ℝ → ℂ) (c : ℝ) :
    backgroundWork v (fun r => c • d r) g = c*backgroundWork v d g := by
  have hh (z : ℝ × ℝ) : halfBackground v (fun r => c • d r) g z = c * halfBackground v d g z := by
    unfold halfBackground
    simp only [real_inner_smul_left,real_inner_smul_right]
    ring
  unfold backgroundWork work
  simp only [hh,real_inner_smul_right]
  simp_rw [show ∀ r : ℝ, r ^ 2 * (c * ⟪nonlinDiff v g r, d r⟫_ℝ) =
    c * (r ^ 2 * ⟪nonlinDiff v g r, d r⟫_ℝ) by intro r; ring]
  rw [integral_const_mul, integral_const_mul]
  ring

/-- If the velocity is a small multiple of a controlled profile, the
background work gains both the speed and the square of the error. -/
theorem background_work_speed_bound {v g d : ℝ → ℂ} {E : ℝ → ℝ} {e : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1)
    (mv : Measurable v) (mg : Measurable g) (md : Measurable d)
    (hE : Integrable (envelope E) (rayMeasure.prod rayMeasure))
    (hv : ∀ r, ‖v r‖ ≤ E r) (hg : ∀ r, ‖g r‖ ≤ e * E r) (hd : ∀ r, ‖d r‖ ≤ E r)
    (c : ℝ) : |backgroundWork v (fun r => c • d r) g| ≤
      |c| * (120*e^2*(∫z, envelope E z ∂rayMeasure.prod rayMeasure)) := by
  rw [background_velocity_smul,abs_mul]
  exact mul_le_mul_of_nonneg_left (quadratic_background_work he he' mv mg md hE hv hg hd) (abs_nonneg _)

#print axioms background_work_speed_bound

#print axioms integrated_background_symmetric
#print axioms quadratic_background_work

end HBL.TypeIIDynamicSelection.HartreeBackgroundRemainder
