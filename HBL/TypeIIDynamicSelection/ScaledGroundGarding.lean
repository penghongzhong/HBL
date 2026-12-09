import HBL.TypeIIDynamicSelection.GroundRelativeEnergy

/-! At each prescribed positive scale the lower-order Hessian of the
ground state is compact relative to critical kinetic energy. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.ScaledGroundGarding
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open TerminalMassRigidity QuadraticTypeII QuadraticBubbleCoordinate QuadraticStaticHessian
open MovingHartreeWork RadialHartreePotentialEnergy CriticalHartreeEnvelope CriticalHartreeTaylor
open CompactHartreeHessian

private theorem bubble_nn (r : ℝ) : 0≤bubble r := by unfold bubble; positivity

private theorem scale_majorant {l : ℝ} (hl : 0<l) : ∃ A : ℝ, 0<A ∧ ∀ r : ℝ, 0<r →
    ‖rayField (ground hl) r‖≤A*bubble r := by
  let a := (1+l)/l
  have ha : 1≤a := (le_div_iff₀ hl).mpr (by linarith)
  have hpos : 0<a := zero_lt_one.trans_le ha
  have eq : a*l=1+l := div_mul_cancel₀ _ hl.ne'
  refine ⟨√l*a,mul_pos (Real.sqrt_pos.mpr hl) hpos,?_⟩
  intro r hr
  have br : r≤(a*l)*r := by rw [eq]; nlinarith only [mul_nonneg hl.le hr.le]
  have root : √(1+r^2)≤a*√(1+(l*r)^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith only [pow_le_pow_left₀ hr.le br 2,pow_le_pow_left₀ zero_le_one ha 2]
  have cmp : bubble (l*r)≤a*bubble r := by
    unfold bubble
    rw [←div_eq_mul_inv,inv_eq_one_div]
    exact (div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))).mpr
      (by simpa only [one_mul] using root)
  have field : rayField (ground hl) r=((√l*bubble (l*r):ℝ):ℂ) := by
    rw [rayField,ground_primitive hl hr]
    unfold bubbleMassField
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  rw [field,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (bubble_nn _)),mul_assoc]
  exact mul_le_mul_of_nonneg_left cmp (Real.sqrt_nonneg _)

private theorem positive_pair_bound {v : ℝ→ℂ} (q : RayL2) {A : ℝ} (hA : 0<A)
    (hb : ∀ r : ℝ, 0<r → ‖v r‖≤A*bubble r) (z : ℝ×ℝ) (hx : 0<z.1) (hy : 0<z.2) :
    halfBackground v (rayField q) (rayField q) z ≤ A^6*halfBackground (fun r => (bubble r:ℂ))
      (fun r => (‖rayField q r‖:ℂ)) (fun r => (‖rayField q r‖:ℂ)) z := by
  let u := rayField q
  let I := fun r => ⟪v r,u r⟫_ℝ
  let f := fun r => ‖u r‖
  let b := bubble
  have bnn r : 0≤b r := bubble_nn r
  have Kn : 0≤kernel z := by
    have := hartreeRadialLog_nonneg _ _ hx hy
    unfold kernel hartreeKappa
    positivity
  have cmp (r : ℝ) (hr : 0<r) : |I r|≤A*b r*f r :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg _))
  have xx : I z.1^2≤(A*b z.1*f z.1)^2 := by
    rw [←sq_abs (I z.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (cmp _ hx) 2
  have xy : I z.1*I z.2≤(A*b z.1*f z.1)*(A*b z.2*f z.2) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (cmp _ hx) (cmp _ hy) (abs_nonneg _) ((abs_nonneg _).trans (cmp _ hx))
  let X := z.1
  let Y := z.2
  have id : halfBackground v u u z=kernel z*(
      (2*I X^2+‖v X‖^2*(f X)^2)*‖v Y‖^4 + (I X*I Y)*(4*‖v X‖^2*‖v Y‖^2)) := by
    simp only [halfBackground,I,f,X,Y,real_inner_self_eq_norm_sq]
    ring
  have rn (r : ℝ) : ‖(b r:ℂ)‖=b r := by rw [Complex.norm_real,Real.norm_of_nonneg (bnn _)]
  have ir (s t : ℝ) : ⟪(s:ℂ),(t:ℂ)⟫_ℝ=s*t := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
    simp
  have id' : halfBackground (fun r => (bubble r:ℂ)) (fun r => (f r:ℂ)) (fun r => (f r:ℂ)) z=
      kernel z*(3*(b X)^2*(f X)^2*(b Y)^4+4*(b X)^3*(f X)*(b Y)^3*(f Y)) := by
    dsimp only [halfBackground]
    change kernel z*((2*⟪(b X:ℂ),(f X:ℂ)⟫_ℝ*⟪(b X:ℂ),(f X:ℂ)⟫_ℝ+
      ‖(b X:ℂ)‖^2*⟪(f X:ℂ),(f X:ℂ)⟫_ℝ)*‖(b Y:ℂ)‖^4+
      (‖(b X:ℂ)‖^2*⟪(b X:ℂ),(f X:ℂ)⟫_ℝ)*(4*(‖(b Y:ℂ)‖^2*⟪(b Y:ℂ),(f Y:ℂ)⟫_ℝ)))=_
    simp only [ir,rn]
    ring
  change halfBackground v u u z ≤ A^6*halfBackground _ (fun r => (f r:ℂ)) _ z
  rw [id,id']
  have ux : ‖v X‖≤A*b X := hb _ hx
  have uy : ‖v Y‖≤A*b Y := hb _ hy
  have posx : 0≤A*b X := (norm_nonneg _).trans ux
  have posy : 0≤A*b Y := (norm_nonneg _).trans uy
  have fx : 0≤f X := norm_nonneg _
  have fy : 0≤f Y := norm_nonneg _
  have first : (2*I X^2+‖v X‖^2*(f X)^2)*‖v Y‖^4≤
      (2*(A*b X*f X)^2+(A*b X)^2*(f X)^2)*(A*b Y)^4 := by
    exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left xx (by norm_num))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ux 2) (sq_nonneg _)))
      (pow_le_pow_left₀ (norm_nonneg _) uy 4) (by positivity) (by positivity)
  have last : (I X*I Y)*(4*‖v X‖^2*‖v Y‖^2)≤
      ((A*b X*f X)*(A*b Y*f Y))*(4*(A*b X)^2*(A*b Y)^2) := by
    apply mul_le_mul xy _ (by positivity) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ux 2) (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) uy 2) (sq_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add first last) Kn).trans_eq (by ring)

theorem exists_compact_pair {l : ℝ} (hl : 0<l) :
    ∃ L : ℝ, 0<L ∧ ∀ η : ℝ, 0<η → ∃ R : ℝ, 0<R ∧ ∀ q : RayL2,
      pair (rayField (ground hl)) (rayField q) (rayField q)≤L*localMass q R+η*‖q‖^2 := by
  obtain ⟨A,hA,major⟩ := scale_majorant hl
  let L := 21*A^6
  have hp : 0<L := by dsimp [L]; positivity
  refine ⟨L,hp,?_⟩
  intro η hη
  let R := L/η+1
  have hr : 1≤R := by dsimp [R]; linarith only [div_nonneg hp.le hη.le]
  have hR := zero_lt_one.trans_le hr
  have hrη : η*R=L+η := by dsimp [R]; field_simp [hη.ne']
  have tail : L/(2*(1+R^2))≤η := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hrη,hη.le,mul_nonneg hη.le (mul_nonneg hR.le (sub_nonneg.mpr hr)),mul_nonneg hη.le (sq_nonneg R)]
  refine ⟨R,hR,?_⟩
  intro q
  let f := fun r => ‖rayField q r‖
  let v := rayField (ground hl)
  let u := rayField q
  let H := halfBackground v u u
  let B := halfBackground (fun r => (bubble r:ℂ)) (fun r => (f r:ℂ)) (fun r => (f r:ℂ))
  have mf : Measurable f := (field_meas q).norm
  have pos : ∀ᵐ r : ℝ ∂rayMeasure, 0<r := ae_restrict_mem measurableSet_Ioi
  have eq : (massDensity f)=ᵐ[rayMeasure] density q := by
    filter_upwards [pos] with r h
    have prod : r^2*f r^2=‖energyPrimitive q r‖^2 := by
      dsimp [f,rayField]
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.le,div_pow]
      field_simp
    unfold massDensity density
    rw [show bubble r^4=(bubble r^2)^2 by ring,bubble_sq,←prod]
    field_simp [show 1+r^2≠0 by positivity]
  obtain ⟨iden,den⟩ := density_bound q hR.le
  have iF := iden.congr eq.symm
  have zI : Integrable (massDensity (fun _ => 0)) rayMeasure := by
    change Integrable (fun r : ℝ => r^2*bubble r^4*(0:ℝ)^2) rayMeasure
    simp
  have zero : mass (fun _ : ℝ => 0)=0 := by simp [mass,massDensity]
  have form := physical_hessian_identity f (fun _ => 0) mf measurable_const iF zI
  have iB : Integrable B (rayMeasure.prod rayMeasure) := form.1
  have Feq : kinetic f + kinetic (fun _ => 0) - (∫z,B z ∂rayMeasure.prod rayMeasure)=
      realForm f+imagForm (fun _ => 0) := form.2
  have gard := hessian_lower_bounds f (fun _ => 0) mf iF
  have bd : (∫z,B z ∂rayMeasure.prod rayMeasure)≤21*mass f := by linarith only [Feq,gard.1,gard.2,zero]
  have env := (kernel_cover (a:=ground hl) (b:=q) (c:=q) (M:=max ‖ground hl‖ ‖q‖)
    (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)).1
  have bounds := cover_bounds (ground hl) q q
  have iH : Integrable H (rayMeasure.prod rayMeasure) := (env.const_mul 7).mono'
    (background_meas (field_meas _) (field_meas _) (field_meas _)).aestronglyMeasurable
    (.of_forall (background_bound (fun r => (bounds r).1) (fun r => (bounds r).2.1) (fun r => (bounds r).2.2)))
  have upper : ∀ᵐ z ∂rayMeasure.prod rayMeasure, H z≤A^6*B z := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=rayMeasure) (ν:=rayMeasure)).ae pos,
      (Measure.quasiMeasurePreserving_snd (μ:=rayMeasure) (ν:=rayMeasure)).ae pos] with z hx hy
    exact positive_pair_bound q hA major z hx hy
  have int := integral_mono_ae iH (iB.const_mul (A^6)) upper
  rw [integral_const_mul] at int
  change (∫z,H z ∂rayMeasure.prod rayMeasure) ≤ _
  have measure : mass f=∫r,density q r ∂rayMeasure := integral_congr_ae eq
  rw [←measure] at den
  have cap := mul_le_mul_of_nonneg_left den hp.le
  have c := mul_le_mul_of_nonneg_right tail (sq_nonneg ‖q‖)
  calc
    _ ≤ A^6*(21*mass f) := int.trans (mul_le_mul_of_nonneg_left bd (by positivity))
    _ = L*mass f := by dsimp [L]; ring
    _ ≤ L*(localMass q R+‖q‖^2/(2*(1+R^2))) := cap
    _ ≤ _ := by
      rw [mul_add,show L*(‖q‖^2/(2*(1+R^2)))=(L/(2*(1+R^2)))*‖q‖^2 by ring]
      exact add_le_add le_rfl c

#print axioms exists_compact_pair
end HBL.TypeIIDynamicSelection.ScaledGroundGarding
