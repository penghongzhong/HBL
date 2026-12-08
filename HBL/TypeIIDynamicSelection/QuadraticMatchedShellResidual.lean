import HBL.TypeIIDynamicSelection.FullCoulombTailResidual
import HBL.TypeIIDynamicSelection.QuadraticShellCubic

/-! Real and imaginary cancellation in the original complex physical residual.
Only the local differential and cubic factors use a shell representation.
The potential of v is always evaluated on the full field. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticMatchedShellResidual
open HBL.TypeIIDynamicSelection.AnnularOuterCorrection
open HBL.TypeIIDynamicSelection.CoulombTailPhysical
open HBL.TypeIIDynamicSelection.ExteriorWeightedResidual
open HBL.TypeIIDynamicSelection.FullCoulombTailResidual
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity
open HBL.TypeIIDynamicSelection.QuadraticShellCubic
open HBL.Modulation.Monopole

def pack (x y : ℝ) : ℂ := (x : ℂ) + Complex.I * (y : ℂ)

def shellReal (τ : ℝ) (D : ℝ → ℝ) (x : ℝ) := τ*D x+tail τ x
def shellImag (τ : ℝ) (h K : ℝ → ℝ) (x : ℝ) := h x+τ^2*K x
def shellField (D h K : ℝ → ℝ) (τ x : ℝ) := pack (shellReal τ D x) (shellImag τ h K x)

def timeTail (τ x : ℝ) := deriv (fun σ => tail σ x) τ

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

private def cReal (P P₀ : ℝ → ℝ) (τ : ℝ) (D h K : ℝ → ℝ) : ℝ → ℝ :=
  cubicRe P P₀ (shellReal τ D) (shellImag τ h K) (fun x => τ*D x) h

private def cImag (P P₀ : ℝ → ℝ) (τ : ℝ) (D h K : ℝ → ℝ) : ℝ → ℝ :=
  cubicIm P P₀ (shellReal τ D) (shellImag τ h K) h

private theorem residual_germ (v : ℝ → ℝ → ℂ) (D h K P₀ : ℝ → ℝ) {τ r : ℝ}
    (hr : 0 < r) (U : Set ℝ) (hOpen : IsOpen U) (hUr : r ∈ U)
    (hmatch : ∀ᶠ σ in 𝓝 τ, ∀ x ∈ U, v σ x = shellField D h K σ x)
    (hs : ∀ x ∈ U, DifferentiableAt ℝ D x ∧ DifferentiableAt ℝ (deriv D) x ∧
      DifferentiableAt ℝ h x ∧ DifferentiableAt ℝ (deriv h) x ∧
      DifferentiableAt ℝ K x ∧ DifferentiableAt ℝ (deriv K) x)
    (hcancel : ∀ x ∈ U, D x = radialLap h x+P₀ x*(h x)^3 ∧
      2*K x+radialLap D x+P₀ x*D x*(h x)^2=0) :
    residual v τ =ᶠ[𝓝 r] fun x =>
      pack (radialLap (tail τ) x+cReal (truePotential v τ) P₀ τ D h K x)
        (-timeTail τ x+τ^2*radialLap K x+cImag (truePotential v τ) P₀ τ D h K x) := by
  have hv := mem_of_mem_nhds hmatch
  have hspace {x : ℝ} (hx : x ∈ U) (hx0 : 0 < x) :
      deriv (v τ) x =
        pack (τ*deriv D x+deriv (tail τ) x) (deriv h x+τ^2*deriv K x) := by
    have he : v τ =ᶠ[𝓝 x] shellField D h K τ := by
      filter_upwards [hOpen.mem_nhds hx] with y hy using hv y hy
    obtain ⟨hd,_,hh,_,hk,_⟩ := hs x hx
    exact he.deriv_eq.trans (pack_hasDerivAt
      ((hd.hasDerivAt.const_mul τ).add (tail_spatial_derivative (τ:=τ) hx0).differentiableAt.hasDerivAt)
      (hh.hasDerivAt.add (hk.hasDerivAt.const_mul (τ^2)))).deriv
  filter_upwards [hOpen.mem_nhds hUr,Ioi_mem_nhds hr] with x hx hx0
  obtain ⟨_,hd,_,hh,_,hk⟩ := hs x hx
  have he' : deriv (v τ) =ᶠ[𝓝 x] fun y =>
      pack (τ*deriv D y+deriv (tail τ) y) (deriv h y+τ^2*deriv K y) := by
    filter_upwards [hOpen.mem_nhds hx,Ioi_mem_nhds hx0] with y hy hy0 using hspace hy hy0
  have hsec := he'.deriv_eq.trans (pack_hasDerivAt
      ((hd.hasDerivAt.const_mul τ).add (tail_smooth' hx0 τ).hasDerivAt)
      (hh.hasDerivAt.add (hk.hasDerivAt.const_mul (τ^2)))).deriv
  have he : (fun σ => v σ x) =ᶠ[𝓝 τ] fun σ => shellField D h K σ x :=
    hmatch.mono (fun _ hw => hw x hx)
  have htime : deriv (fun σ => v σ x) τ =
      pack (D x + timeTail τ x) (2*τ*K x) := by
    apply he.deriv_eq.trans
    have h1 : HasDerivAt (fun σ => σ*D x+tail σ x) (D x+timeTail τ x) τ := by
      have ht : HasDerivAt (fun σ : ℝ => σ*D x+tail σ x) (1*D x+timeTail τ x) τ :=
        ((hasDerivAt_id τ).mul_const (D x)).add (tail_time_derivative (τ:=τ) hx0).differentiableAt.hasDerivAt
      rwa [one_mul] at ht
    have h2 : HasDerivAt (fun σ : ℝ => h x+σ^2*K x) (2*τ*K x) τ := by
      simpa using (((hasDerivAt_pow 2 τ).mul_const (K x)).const_add (h x))
    exact (pack_hasDerivAt h1 h2).deriv
  have hnorm : ‖v τ x‖^2 = (shellReal τ D x)^2+(shellImag τ h K x)^2 := by
    rw [hv x hx,Complex.sq_norm]
    simp [shellField,pack,Complex.normSq_apply,pow_two]
  have hval := hv x hx
  obtain ⟨hDcancel,hKcancel⟩ := hcancel x hx
  dsimp only [radialLap] at hDcancel hKcancel
  unfold ExteriorWeightedResidual.residual complexRadialLaplacian complexRadialHartreeNonlinearity
  change -Complex.I*deriv (fun σ => v σ x) τ + (deriv (deriv (v τ)) x + (2/(x:ℂ))*deriv (v τ) x)
    + (truePotential v τ x : ℂ)*((‖v τ x‖^2 : ℝ) : ℂ)*v τ x = _
  rw [htime,hsec,hspace hx hx0,hnorm,hval]
  rw [show (2 : ℂ)/(x : ℂ) = ((2/x : ℝ) : ℂ) from (Complex.ofReal_div 2 x).symm]
  apply Complex.ext
  · simp only [cReal,cubicRe,pack,shellField,radialLap,shellReal,shellImag,Pi.mul_apply,
      Pi.add_apply,Pi.sub_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    linear_combination τ*hKcancel
  · simp only [cImag,cubicIm,pack,shellField,radialLap,shellReal,shellImag,Pi.mul_apply,
      Pi.add_apply,Pi.sub_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    linear_combination -hDcancel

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

private theorem tail_rows {τ r : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ 1) (hr : 0 < r) (htr : τ ≤ r^2) :
    firstOrder (tail τ) r ≤ 2*(τ^5/r^3) ∧
    firstOrder (timeTail τ) r ≤ 10*(τ^2/r) ∧
    firstOrder (radialLap (tail τ)) r ≤ 18*(τ^2/r) := by
  obtain ⟨ha,hb,hc,hd⟩ := tail_jet_bounds hτ hr
  obtain ⟨he,hf⟩ := tail_residual_derivative_bounds hτ hr
  have h2 : τ^2 ≤ r^2 := (by nlinarith [mul_nonneg hτ (sub_nonneg.mpr ht)] : τ^2 ≤ τ).trans htr
  have h3 : τ^3 ≤ r^4 := by
    have h3a : τ^3 ≤ τ^2 := by nlinarith [mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr ht)]
    exact h3a.trans ((pow_le_pow_left₀ hτ htr 2).trans_eq (by ring))
  have h4r : τ^4/r^3 ≤ τ^2/r := by
    rw [div_le_div_iff₀ (pow_pos hr 3) hr]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg τ) hr.le) (sub_nonneg.mpr h2)]
  have h5r : τ^5/r^5 ≤ τ^2/r := by
    rw [div_le_div_iff₀ (pow_pos hr 5) hr]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg τ) hr.le) (sub_nonneg.mpr h3)]
  unfold firstOrder
  simp only [abs_mul, abs_of_pos hr,timeTail]
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ τ^5/(2*r^3)+r*(3*τ^5/(2*r^4)) := add_le_add ha (mul_le_mul_of_nonneg_left hb hr.le)
      _ = _ := by field_simp; ring
  · calc
      _ ≤ 5*τ^4/(2*r^3)+r*(15*τ^4/(2*r^4)) := add_le_add hc (mul_le_mul_of_nonneg_left he hr.le)
      _ = 10*(τ^4/r^3) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4r (by norm_num)
  · calc
      _ ≤ 3*τ^5/r^5+r*(15*τ^5/r^6) := add_le_add hd (mul_le_mul_of_nonneg_left hf hr.le)
      _ = 18*(τ^5/r^5) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5r (by norm_num)

/-- The actual unforced complex Hartree residual and its actual radial derivative
on the moving annulus are derived from the fields, the two background equations
and the full potential bounds. These are precisely the pointwise bounds used
by the polar exterior integral estimate, with a common explicit constant. -/
theorem full_matching_shell_residual_bounds (v : ℝ → ℝ → ℂ) (D h K P₀ : ℝ → ℝ)
    {τ r R C : ℝ} (hr : 0 < r) (ht : 0 ≤ τ) (ht1 : τ ≤ 1) (htr : τ ≤ r^2)
    (hrR : r ≤ R) (hC : 2 ≤ C)
    (U : Set ℝ) (hOpen : IsOpen U) (hUr : r ∈ U)
    (hmatch : ∀ᶠ σ in 𝓝 τ, ∀ x ∈ U, v σ x = shellField D h K σ x)
    (hs : ∀ x ∈ U, DifferentiableAt ℝ D x ∧ DifferentiableAt ℝ (deriv D) x ∧
      DifferentiableAt ℝ h x ∧ DifferentiableAt ℝ (deriv h) x ∧
      DifferentiableAt ℝ K x ∧ DifferentiableAt ℝ (deriv K) x)
    (hcancel : ∀ x ∈ U, D x = radialLap h x+P₀ x*(h x)^3 ∧
      2*K x+radialLap D x+P₀ x*D x*(h x)^2=0)
    (hdK : DifferentiableAt ℝ (radialLap K) r)
    (hPot : DifferentiableAt ℝ (truePotential v τ) r) (hBk : DifferentiableAt ℝ P₀ r)
    (hD : firstOrder D r ≤ C/r) (hh : firstOrder h r ≤ C*r) (hK : firstOrder K r ≤ C*r)
    (hLK : firstOrder (radialLap K) r ≤ C/r) (hP : firstOrder P₀ r ≤ C)
    (hJ : firstOrder (truePotential v τ-P₀) r ≤ C*(τ^2*(1+1/r^2))) :
    let M := (2*C)^4*(3+6*R^2+7*R^4)+28+C
    ‖ExteriorWeightedResidual.residual v τ r‖ ≤ M*τ^2/r ∧
      ‖deriv (ExteriorWeightedResidual.residual v τ) r‖ ≤ M*τ^2/r^2 := by
  dsimp only
  have hc0 : 0 ≤ C := by linarith
  have hc2 : C ≤ 2*C := by linarith
  obtain ⟨hdt,_,hht,_,hkt,_⟩ := hs r hUr
  have ha : DifferentiableAt ℝ (shellReal τ D) r := (hdt.const_mul τ).add
    (tail_spatial_derivative (τ:=τ) hr).differentiableAt
  have hb : DifferentiableAt ℝ (shellImag τ h K) r := hht.add (hkt.const_mul _)
  let d := fun x => τ*D x
  have hd : DifferentiableAt ℝ d r := hdt.const_mul _
  have h5 : τ^5/r^3 ≤ τ/r := by
    have h4 : τ^4 ≤ τ := by simpa using (pow_le_pow_of_le_one ht ht1 (by norm_num : 1 ≤ 4))
    rw [div_le_div_iff₀ (pow_pos hr 3) hr]
    nlinarith [mul_nonneg (mul_nonneg ht hr.le) (sub_nonneg.mpr (h4.trans htr))]
  obtain ⟨hT,hTT,hTL⟩ := tail_rows ht ht1 hr htr
  have hRaw := euler_add (f:=d) (g:=tail τ) hd (tail_spatial_derivative (τ:=τ) hr).differentiableAt
  have hDb : firstOrder d r ≤ C*(τ/r) := by
    rw [show firstOrder d r = τ * firstOrder D r from euler_scale D ht r]
    exact (mul_le_mul_of_nonneg_left hD ht).trans_eq (by ring)
  have hA : firstOrder (shellReal τ D) r ≤ (2*C)*(τ/r) :=
    hRaw.trans ((add_le_add hDb (hT.trans (mul_le_mul_of_nonneg_left h5 (by norm_num)))).trans
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (div_nonneg ht hr.le)]))
  have hSq : τ^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 2
  have hEb : firstOrder (fun x => τ^2*K x) r ≤ τ^2*(C*r) := by
    rw [euler_scale K (sq_nonneg _) r]
    exact mul_le_mul_of_nonneg_left hK (sq_nonneg _)
  have hB : firstOrder (shellImag τ h K) r ≤ (2*C)*r := by
    apply (euler_add hht (hkt.const_mul (τ^2))).trans
    exact (add_le_add hh hEb).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hSq) (mul_nonneg hc0 hr.le)])
  have haE : shellReal τ D - d = tail τ := by funext x; simp [shellReal,d]
  have hbE : shellImag τ h K - h = fun x => τ^2*K x := by funext x; simp [shellImag]
  have hF : firstOrder (shellReal τ D-d) r ≤ (2*C)*(τ^5/r^3) := by
    rw [haE]
    exact hT.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hU : firstOrder (shellImag τ h K-h) r ≤ (2*C)*(τ^2*r) := by
    rw [hbE]
    exact hEb.trans (by nlinarith [mul_nonneg (sq_nonneg τ) (mul_nonneg hc0 hr.le)])
  have hCub := shell_cubic_first_order_bound (truePotential v τ) P₀ _ _ d h
    hr ht ht1 htr hrR (by positivity : 0 ≤ 2*C) ha hb hht hd hPot hBk
    hA hB (hh.trans (mul_le_mul_of_nonneg_right hc2 hr.le)) hF hU
    (hJ.trans (mul_le_mul_of_nonneg_right hc2 (by positivity))) (hP.trans hc2)
  let A := cReal (truePotential v τ) P₀ τ D h K
  let B := cImag (truePotential v τ) P₀ τ D h K
  change firstOrder A r + firstOrder B r ≤ _ at hCub
  have hAs : DifferentiableAt ℝ A r := ((hPot.mul ha).mul ((ha.mul ha).add (hb.mul hb))).sub
    ((hBk.mul hd).mul (hht.mul hht))
  have hBs : DifferentiableAt ℝ B r := ((hPot.mul hb).mul ((ha.mul ha).add (hb.mul hb))).sub
    ((hBk.mul hht).mul (hht.mul hht))
  obtain ⟨hTs,hLs⟩ := time_lap_smooth hr τ
  have hS := pair_control hr (residual_germ v D h K P₀ hr U hOpen hUr hmatch hs hcancel)
    (hLs.add hAs) ((hTs.neg.add (hdK.const_mul (τ^2))).add hBs)
  have hRa := euler_add hLs hAs
  have hIa := euler_add (hTs.neg.add (hdK.const_mul (τ^2))) hBs
  have hIb := euler_add hTs.neg (hdK.const_mul (τ^2))
  rw [euler_neg, euler_scale _ (sq_nonneg τ)] at hIb
  have hKL := mul_le_mul_of_nonneg_left hLK (sq_nonneg τ)
  let M := (2*C)^4*(3+6*R^2+7*R^4)+28+C
  have htotal : ‖ExteriorWeightedResidual.residual v τ r‖+r*‖deriv (ExteriorWeightedResidual.residual v τ) r‖ ≤
      M*τ^2/r := by
    calc
      _ ≤ (firstOrder (radialLap (tail τ)) r + firstOrder A r) +
          ((firstOrder (timeTail τ) r+τ^2*firstOrder (radialLap K) r)+firstOrder B r) :=
        hS.trans (add_le_add hRa (hIa.trans (add_le_add hIb le_rfl)))
      _ ≤ (2*C)^4*(3+6*R^2+7*R^4)*(τ^2/r) +18*(τ^2/r)+10*(τ^2/r)+τ^2*(C/r) := by linarith
      _ = _ := by dsimp only [M]; ring
  constructor
  · linarith [mul_nonneg hr.le (norm_nonneg (deriv (ExteriorWeightedResidual.residual v τ) r))]
  · apply (le_div_iff₀ (sq_pos_of_pos hr)).2
    have h := mul_le_mul_of_nonneg_right htotal hr.le
    rw [div_mul_cancel₀ _ hr.ne'] at h
    nlinarith [mul_nonneg hr.le (norm_nonneg (ExteriorWeightedResidual.residual v τ r))]

#print axioms full_matching_shell_residual_bounds
end HBL.TypeIIDynamicSelection.QuadraticMatchedShellResidual
