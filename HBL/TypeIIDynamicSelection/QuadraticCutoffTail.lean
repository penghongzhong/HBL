import HBL.TypeIIDynamicSelection.QuadraticMatchedShellResidual

/-! The far physical Hartree residual for a fixed real multiplier of the
regularized Coulomb tail. This applies to smooth compact spatial cutoffs. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticCutoffTail
open HBL.TypeIIDynamicSelection.AnnularOuterCorrection
open HBL.TypeIIDynamicSelection.CoulombTailPhysical
open HBL.TypeIIDynamicSelection.ExteriorWeightedResidual
open HBL.TypeIIDynamicSelection.FullCoulombTailResidual
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity
open HBL.TypeIIDynamicSelection.QuadraticMatchedShellResidual
open HBL.Modulation.Monopole

private theorem pack_hasDerivAt {f g : ℝ → ℝ} {f' g' r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun x => pack (f x) (g x)) (pack f' g') r :=
  hf.ofReal_comp.add (hg.ofReal_comp.const_mul _)

private theorem tail_smooth' {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    DifferentiableAt ℝ (deriv (tail τ)) x := by
  have he : deriv (tail τ) =ᶠ[𝓝 x] fun y =>
      -τ*y*((y^2+τ^4)^(-(3/2):ℝ)-(y^2)^(-(3/2):ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (tail_spatial_derivative (τ:=τ) hy).deriv
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  fun_prop (disch := positivity)

private theorem time_lap_smooth {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    DifferentiableAt ℝ (timeTail τ) x ∧ DifferentiableAt ℝ (radialLap (tail τ)) x := by
  have he : timeTail τ =ᶠ[𝓝 x] fun y =>
      core (τ^4) y-core 0 y - 2*τ^4*(y^2+τ^4)^(-(3/2):ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (tail_time_derivative (τ:=τ) hy).deriv
  have hL : radialLap (tail τ) =ᶠ[𝓝 x] fun y => -3*τ^5*(y^2+τ^4)^(-(5/2):ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using tail_lap (τ:=τ) hy
  constructor
  · apply DifferentiableAt.congr_of_eventuallyEq _ he
    unfold core
    fun_prop (disch := positivity)
  · apply DifferentiableAt.congr_of_eventuallyEq _ hL
    fun_prop (disch := positivity)

private theorem euler_add {f g : ℝ → ℝ} {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    firstOrder (fun x => f x + g x) r ≤ firstOrder f r + firstOrder g r := by
  simp only [firstOrder,deriv_fun_add hf hg,mul_add]
  linarith [abs_add_le (f r) (g r),abs_add_le (r*deriv f r) (r*deriv g r)]

private theorem euler_neg (f : ℝ → ℝ) (r : ℝ) :
    firstOrder (-f) r = firstOrder f r := by
  simp [firstOrder]

private theorem euler_scale (f : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    firstOrder (fun x => c*f x) r = c*firstOrder f r := by
  unfold firstOrder
  rw [deriv_const_mul_field,show r*(c*deriv f r)=c*(r*deriv f r) by ring]
  simp only [abs_mul,abs_of_nonneg hc,mul_add]

private theorem pair_control {q : ℝ → ℂ} {f g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (he : q =ᶠ[𝓝 r] fun x => pack (f x) (g x)) (hf : DifferentiableAt ℝ f r)
    (hg : DifferentiableAt ℝ g r) :
    ‖q r‖ + r*‖deriv q r‖ ≤ firstOrder f r + firstOrder g r := by
  have h p v : ‖pack p v‖ ≤ |p|+|v| := by
    simpa only [pack,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      using norm_add_le (p:ℂ) (Complex.I*(v:ℂ))
  rw [he.eq_of_nhds,he.deriv_eq,(pack_hasDerivAt hf.hasDerivAt hg.hasDerivAt).deriv]
  simp only [firstOrder,abs_mul,abs_of_pos hr]
  nlinarith [h (f r) (g r),mul_le_mul_of_nonneg_left (h (deriv f r) (deriv g r)) hr.le]

private theorem euler_mul {f g : ℝ → ℝ} {r : ℝ} (hf : DifferentiableAt ℝ f r)
    (hg : DifferentiableAt ℝ g r) : firstOrder (f*g) r ≤ firstOrder f r*firstOrder g r := by
  unfold firstOrder
  rw [deriv_mul hf hg,Pi.mul_apply,abs_mul,show r*(deriv f r*g r+f r*deriv g r) =
    (r*deriv f r)*g r+f r*(r*deriv g r) by ring]
  have h := abs_add_le ((r*deriv f r)*g r) (f r*(r*deriv g r))
  rw [abs_mul (r*deriv f r),abs_mul (f r)] at h
  nlinarith only [h,mul_nonneg (abs_nonneg (r*deriv f r)) (abs_nonneg (r*deriv g r))]

private structure J (f : ℝ → ℝ) (r a : ℝ) : Prop where
  diff : DifferentiableAt ℝ f r
  bound : firstOrder f r ≤ a

private theorem J.nonneg {f : ℝ → ℝ} {r a : ℝ} (hf : J f r a) : 0 ≤ a :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hf.bound

private theorem J.add {f g : ℝ → ℝ} {r a b : ℝ} (hf : J f r a) (hg : J g r b) : J (f+g) r (a+b) :=
  ⟨hf.diff.add hg.diff, (euler_add hf.diff hg.diff).trans (add_le_add hf.bound hg.bound)⟩

private theorem J.mul {f g : ℝ → ℝ} {r a b : ℝ} (hf : J f r a) (hg : J g r b) : J (f*g) r (a*b) :=
  ⟨hf.diff.mul hg.diff, (euler_mul hf.diff hg.diff).trans (mul_le_mul hf.bound hg.bound
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) hf.nonneg)⟩

private theorem J.mon {f : ℝ → ℝ} {r a b : ℝ} (hf : J f r a) (h : a ≤ b) : J f r b :=
  ⟨hf.diff,hf.bound.trans h⟩

/-- A fixed spatial multiplier and the derivatives occurring in the third
spatial derivative of its product with the tail. -/
structure CutoffRows (θ : ℝ → ℝ) (R B : ℝ) : Prop where
  diff : ∀ x, R < x → DifferentiableAt ℝ θ x
  diff' : ∀ x, R < x → DifferentiableAt ℝ (deriv θ) x
  diffLap : ∀ x, R < x → DifferentiableAt ℝ (radialLap θ) x
  bound : ∀ x, R < x → firstOrder θ x ≤ B
  bound' : ∀ x, R < x → firstOrder (deriv θ) x ≤ B
  boundLap : ∀ x, R < x → firstOrder (radialLap θ) x ≤ B

private def reRow (θ F P : ℝ → ℝ) : ℝ → ℝ :=
  θ*radialLap F+radialLap θ*F+(deriv θ*deriv F+deriv θ*deriv F)+P*(θ*F)*(θ*F)*(θ*F)

private theorem lap_product {θ F : ℝ → ℝ} {x : ℝ} (dθ : DifferentiableAt ℝ θ x)
    (dF : DifferentiableAt ℝ F x) (ddθ : DifferentiableAt ℝ (deriv θ) x)
    (ddF : DifferentiableAt ℝ (deriv F) x)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ θ y ∧ DifferentiableAt ℝ F y) :
    radialLap (θ*F) x = θ x*radialLap F x+radialLap θ x*F x+
      (deriv θ x*deriv F x+deriv θ x*deriv F x) := by
  have he : deriv (θ*F) =ᶠ[𝓝 x] (deriv θ*F+θ*deriv F) :=
    hg.mono (fun y h => deriv_mul h.1 h.2)
  unfold radialLap
  rw [he.deriv_eq,deriv_add (ddθ.mul dF) (dθ.mul ddF),deriv_mul ddθ dF,deriv_mul dθ ddF,
    deriv_mul dθ dF]
  ring

private theorem cutoff_germ (v : ℝ → ℝ → ℂ) (θ : ℝ → ℝ) {τ R B r : ℝ}
    (hR : 1 ≤ R) (hr : R < r) (hθ : CutoffRows θ R B)
    (hm : ∀ᶠ σ in 𝓝 τ, ∀ x, R < x → v σ x = ((θ x*tail σ x : ℝ) : ℂ)) :
    residual v τ =ᶠ[𝓝 r] fun x => pack (reRow θ (tail τ) (truePotential v τ) x)
      ((-(θ*timeTail τ)) x) := by
  let F := tail τ
  have near {x : ℝ} (hx : R<x) : ∀ᶠ y in 𝓝 x, R<y := Ioi_mem_nhds hx
  have h0 {x : ℝ} (hx : R < x) : 0 < x := (zero_lt_one.trans_le hR).trans hx
  have hF {x : ℝ} (hx : R < x) : DifferentiableAt ℝ F x := (tail_spatial_derivative (h0 hx)).differentiableAt
  have hsp {x : ℝ} (hx : R < x) : deriv (v τ) x = ((deriv (θ*F) x : ℝ) : ℂ) := by
    have h : v τ =ᶠ[𝓝 x] fun y => (((θ*F) y : ℝ) : ℂ) :=
      (near hx).mono (fun y hy => (mem_of_mem_nhds hm) y hy)
    exact h.deriv_eq.trans (((hθ.diff x hx).mul (hF hx)).hasDerivAt.ofReal_comp.deriv)
  filter_upwards [Ioi_mem_nhds hr] with x hx
  have hfr := hF hx
  have hmr := (mem_of_mem_nhds hm) x hx
  have hτ : deriv (fun σ => v σ x) τ = ((θ x*timeTail τ x : ℝ) : ℂ) := by
    have he : (fun σ => v σ x) =ᶠ[𝓝 τ] fun σ => ((θ x*tail σ x : ℝ) : ℂ) := hm.mono (fun _ h => h x hx)
    exact he.deriv_eq.trans (((tail_time_derivative (τ:=τ) (h0 hx)).differentiableAt.hasDerivAt.const_mul (θ x)).ofReal_comp.deriv)
  have dd : DifferentiableAt ℝ (deriv (θ*F)) x := by
    have he : deriv (θ*F) =ᶠ[𝓝 x] (deriv θ*F+θ*deriv F) := (near hx).mono
      (fun y hy => deriv_mul (hθ.diff y hy) (hF hy))
    exact (((hθ.diff' x hx).mul hfr).add ((hθ.diff x hx).mul (tail_smooth' (h0 hx) τ))).congr_of_eventuallyEq he
  have hsec : deriv (deriv (v τ)) x = ((deriv (deriv (θ*F)) x : ℝ) : ℂ) := by
    have he : deriv (v τ) =ᶠ[𝓝 x] fun y => ((deriv (θ*F) y : ℝ) : ℂ) :=
      (near hx).mono (fun _ hy => hsp hy)
    exact he.deriv_eq.trans dd.hasDerivAt.ofReal_comp.deriv
  have hl := lap_product (hθ.diff x hx) hfr (hθ.diff' x hx) (tail_smooth' (h0 hx) τ)
    ((near hx).mono (fun y hy => ⟨hθ.diff y hy,hF hy⟩))
  unfold radialLap at hl
  unfold ExteriorWeightedResidual.residual complexRadialLaplacian complexRadialHartreeNonlinearity
  change -Complex.I*deriv (fun σ => v σ x) τ + (deriv (deriv (v τ)) x+(2/(x:ℂ))*deriv (v τ) x)+
    (truePotential v τ x : ℂ)*((‖v τ x‖^2 : ℝ) : ℂ)*v τ x = _
  rw [hτ,hsec,hsp hx,hmr,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    show (2:ℂ)/(x:ℂ) = ((2/x:ℝ):ℂ) from (Complex.ofReal_div 2 x).symm]
  change _ = pack (reRow θ F (truePotential v τ) x) ((-(θ*timeTail τ)) x)
  apply Complex.ext
  · simp only [pack,reRow,radialLap,Pi.mul_apply,Pi.neg_apply,Pi.add_apply,Complex.add_re,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_re,Complex.neg_im]
    dsimp only [F] at *
    linear_combination hl
  · simp [pack,pow_two]

private theorem far_tail_rows {τ r : ℝ} (ht : 0 ≤ τ) (ht1 : τ ≤ 1) (hr : 1 ≤ r) :
    let w := τ^4/r^3
    J (tail τ) r (2*w) ∧ J (deriv (tail τ)) r (8*w) ∧ J (timeTail τ) r (10*w) ∧
      J (radialLap (tail τ)) r (18*w) := by
  let F := tail τ
  have hr0 := zero_lt_one.trans_le hr
  obtain ⟨ha,hb,hc,hd⟩ := tail_jet_bounds ht hr0
  obtain ⟨he,hf⟩ := tail_residual_derivative_bounds ht hr0
  have hdeg {n : ℕ} (hn : 3 ≤ n) : τ^5/r^n ≤ τ^4/r^3 :=
    div_le_div₀ (pow_nonneg ht 4) (pow_le_pow_of_le_one ht ht1 (by decide : 4 ≤ 5))
      (pow_pos hr0 3) (pow_le_pow_right₀ hr hn)
  have smooth := time_lap_smooth hr0 τ
  refine ⟨⟨(tail_spatial_derivative hr0).differentiableAt,?_⟩,⟨tail_smooth' hr0 τ,?_⟩,
    ⟨smooth.1,?_⟩,⟨smooth.2,?_⟩⟩
  · unfold firstOrder
    rw [abs_mul,abs_of_pos hr0]
    calc
      _ ≤ τ^5/(2*r^3)+r*(3*τ^5/(2*r^4)) := add_le_add ha (mul_le_mul_of_nonneg_left hb hr0.le)
      _ = 2*(τ^5/r^3) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdeg (by decide)) (by norm_num)
  · have hId : r*deriv (deriv F) r = r*radialLap F r -2*deriv F r := by
      unfold radialLap
      field_simp
      ring
    have ht' := abs_add_le (r*radialLap F r) (-(2*deriv F r))
    rw [← sub_eq_add_neg,← hId,abs_neg,abs_mul r (radialLap F r),abs_mul (2:ℝ),abs_of_pos hr0,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht'
    change |deriv F r|+|r*deriv (deriv F) r| ≤ _
    calc
      _ ≤ r*|radialLap F r|+3*|deriv F r| := by linarith only [ht']
      _ ≤ r*(3*τ^5/r^5)+3*(3*τ^5/(2*r^4)) := add_le_add
        (mul_le_mul_of_nonneg_left hd hr0.le) (mul_le_mul_of_nonneg_left hb (by norm_num))
      _ = (15/2)*(τ^5/r^4) := by field_simp; ring
      _ ≤ 8*(τ^4/r^3) := by nlinarith only [hdeg (n:=4) (by decide),div_nonneg (pow_nonneg ht 4) (pow_nonneg hr0.le 3)]
  · unfold firstOrder timeTail
    rw [abs_mul,abs_of_pos hr0]
    calc
      _ ≤ 5*τ^4/(2*r^3)+r*(15*τ^4/(2*r^4)) := add_le_add hc (mul_le_mul_of_nonneg_left he hr0.le)
      _ = _ := by field_simp; ring
  · unfold firstOrder
    rw [abs_mul,abs_of_pos hr0]
    calc
      _ ≤ 3*τ^5/r^5+r*(15*τ^5/r^6) := add_le_add hd (mul_le_mul_of_nonneg_left hf hr0.le)
      _ = 18*(τ^5/r^5) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdeg (by decide)) (by norm_num)

/-- Value and radial derivative of the original Hartree residual of the
full spatially cut off field beyond the fixed radiation radius. -/
theorem cutoff_tail_residual_bounds (v : ℝ → ℝ → ℂ) (θ : ℝ → ℝ) {τ r R B C : ℝ}
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hR : 1 ≤ R) (hr : R < r) (hθ : CutoffRows θ R B)
    (hm : ∀ᶠ σ in 𝓝 τ, ∀ x, R < x → v σ x = ((θ x*tail σ x : ℝ) : ℂ))
    (hp : DifferentiableAt ℝ (truePotential v τ) r) (hP : firstOrder (truePotential v τ) r ≤ C) :
    let M := 46*B+8*C*B^3
    ‖residual v τ r‖ ≤ M*τ^4/r^3 ∧ ‖deriv (residual v τ) r‖ ≤ M*τ^4/r^4 := by
  let w := τ^4/r^3
  have hr1 := hR.trans hr.le
  have hr0 := zero_lt_one.trans_le hr1
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 := by
    apply (div_le_one (pow_pos hr0 3)).2
    exact (pow_le_one₀ ht.le ht1).trans (one_le_pow₀ hr1)
  have mw : w*w*w ≤ w := by
    nlinarith only [mul_nonneg hw0 (sub_nonneg.mpr hw1),
      mul_nonneg (mul_nonneg hw0 hw0) (sub_nonneg.mpr hw1)]
  obtain ⟨f,df,t,l⟩ := far_tail_rows ht.le ht1 hr1
  have θj : J θ r B := ⟨hθ.diff r hr,hθ.bound r hr⟩
  have θd : J (deriv θ) r B := ⟨hθ.diff' r hr,hθ.bound' r hr⟩
  have θL : J (radialLap θ) r B := ⟨hθ.diffLap r hr,hθ.boundLap r hr⟩
  have pj : J (truePotential v τ) r C := ⟨hp,hP⟩
  have z := θj.mul f
  have cross := θd.mul df
  have realRow := (((θj.mul l).add (θL.mul f)).add (cross.add cross)).add (((pj.mul z).mul z).mul z)
  have imRow := θj.mul t
  have pair := pair_control hr0 (cutoff_germ v θ hR hr hθ hm) realRow.diff imRow.diff.neg
  rw [euler_neg] at pair
  have bound : ‖residual v τ r‖+r*‖deriv (residual v τ) r‖ ≤ (46*B+8*C*B^3)*w := by
    apply pair.trans
    apply (add_le_add realRow.bound imRow.bound).trans
    change (B*(18*w)+B*(2*w)+(B*(8*w)+B*(8*w))+C*(B*(2*w))*(B*(2*w))*(B*(2*w)))+B*(10*w) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left mw (mul_nonneg pj.nonneg (pow_nonneg θj.nonneg 3))]
  constructor
  · calc
      _ ≤ (46*B+8*C*B^3)*w := by linarith only [bound,mul_nonneg hr0.le (norm_nonneg (deriv (residual v τ) r))]
      _ = _ := by dsimp [w]; ring
  · apply (le_div_iff₀ (pow_pos hr0 4)).2
    have hd : r*‖deriv (residual v τ) r‖ ≤ (46*B+8*C*B^3)*w := by linarith only [bound,norm_nonneg (residual v τ r)]
    have k := mul_le_mul_of_nonneg_right hd (pow_nonneg hr0.le 3)
    dsimp only [w] at k
    rw [show (46*B+8*C*B^3)*(τ^4/r^3)*r^3 = (46*B+8*C*B^3)*τ^4 by field_simp] at k
    linarith only [k]

#print axioms cutoff_tail_residual_bounds
end HBL.TypeIIDynamicSelection.QuadraticCutoffTail
