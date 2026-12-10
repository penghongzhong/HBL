import HBL.V7.Original50Criterion

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace HBL.V7.Item50.Patch
open Item14

def blend (a : ℝ → Item14.X → ℝ) (i o : Item14.Flow) (t : ℝ) (x : Item14.X) : ℂ :=
  i t x + (a t x : ℂ) * (o t x - i t x)

def overlap (a : ℝ) (f g h : Item14.Field) (x : Item14.X) : ℂ :=
  hartree h x - (1-(a:ℂ))*hartree f x - (a:ℂ)*hartree g x

def weight (a : Item14.X → ℝ) : Item14.Field := fun x => (a x : ℂ)

def lapCom (b v : Item14.Field) (x : Item14.X) : ℂ :=
  Laplacian.laplacian (b*v) x - b x * Laplacian.laplacian v x

def commutator (a : ℝ → Item14.X → ℝ) (i o : Item14.Flow) (t : ℝ) (x : Item14.X) : ℂ :=
  Complex.I * (Complex.ofReal (deriv (fun s => a s x) t)) * (o t x - i t x) +
  lapCom (weight (a t)) (o t - i t) x

variable {a : ℝ → Item14.X → ℝ} {i o : Item14.Flow} {t : ℝ}

theorem residual (hi : AdmissibleAt i t) (ho : AdmissibleAt o t)
    (ha : ContDiff ℝ 2 (a t)) (x : Item14.X)
    (ht : DifferentiableAt ℝ (fun s => a s x) t) :
    physicalResidual (blend a i o) t x =
    (1-(a t x:ℂ))*physicalResidual i t x + (a t x:ℂ)*physicalResidual o t x +
    commutator a i o t x + overlap (a t x) (i t) (o t) (blend a i o t) x := by
  have h1 := (time_slice_regular i t x (hi.1 x)).hasDerivAt
  have h2 := (time_slice_regular o t x (ho.1 x)).hasDerivAt
  have hdt : deriv (fun s => blend a i o s x) t =
      deriv (fun s => i s x) t +
      ((Complex.ofReal (deriv (fun s => a s x) t)) * (o t x-i t x) +
       (a t x:ℂ) * (deriv (fun s => o s x) t - deriv (fun s => i s x) t)) :=
    (h1.add (ht.hasDerivAt.ofReal_comp.mul (h2.sub h1))).deriv
  have hb : ContDiff ℝ 2 (weight (a t)) := Complex.ofRealCLM.contDiff.comp ha
  have hv : ContDiff ℝ 2 (o t - i t) := ho.2.1.sub hi.2.1
  have hm : ContDiff ℝ 2 (weight (a t) * (o t - i t)) := hb.mul hv
  have hlap : Laplacian.laplacian (blend a i o t) x = Laplacian.laplacian (i t) x +
      Laplacian.laplacian (weight (a t) * (o t - i t)) x :=
    hi.2.1.contDiffAt.laplacian_add hm.contDiffAt
  unfold physicalResidual commutator overlap lapCom
  rw [hdt, hlap, ho.2.1.contDiffAt.laplacian_sub hi.2.1.contDiffAt]
  simp only [weight]
  ring
#print axioms residual

theorem commutator_zero (hi : AdmissibleAt i t) (ho : AdmissibleAt o t)
    {x : Item14.X} {c : ℝ} (ht : (fun s => a s x) =ᶠ[𝓝 t] fun _ => c)
    (hx : a t =ᶠ[𝓝 x] fun _ => c) :
    commutator a i o t x = 0 := by
  have he : weight (a t) * (o t - i t) =ᶠ[𝓝 x] (c:ℂ) • (o t - i t) := by
    filter_upwards [hx] with y hy
    change (a t y:ℂ) * (o t y - i t y) = (c:ℂ) * (o t y - i t y)
    rw [show a t y = c from hy]
  have hv : ContDiff ℝ 2 (o t - i t) := ho.2.1.sub hi.2.1
  unfold commutator lapCom
  rw [ht.deriv_eq, deriv_const, (laplacian_congr_nhds he).eq_of_nhds,
    laplacian_smul (c:ℂ) hv.contDiffAt, show weight (a t) x = (c:ℂ) from
      congrArg Complex.ofReal hx.eq_of_nhds]
  simp [smul_eq_mul]
#print axioms commutator_zero

theorem residual_inner (hi : AdmissibleAt i t) (ho : AdmissibleAt o t)
    (ha : ContDiff ℝ 2 (a t)) {x : Item14.X}
    (ht : (fun s => a s x) =ᶠ[𝓝 t] fun _ => 0) (hx : a t =ᶠ[𝓝 x] fun _ => 0) :
    physicalResidual (blend a i o) t x =
      physicalResidual i t x + (hartree (blend a i o t) x - hartree (i t) x) := by
  have hd : DifferentiableAt ℝ (fun s => a s x) t :=
    (differentiableAt_const 0).congr_of_eventuallyEq ht
  rw [residual hi ho ha x hd, commutator_zero hi ho ht hx, show a t x = 0 from hx.eq_of_nhds]
  simp [overlap]
#print axioms residual_inner

theorem residual_outer (hi : AdmissibleAt i t) (ho : AdmissibleAt o t)
    (ha : ContDiff ℝ 2 (a t)) {x : Item14.X}
    (ht : (fun s => a s x) =ᶠ[𝓝 t] fun _ => 1) (hx : a t =ᶠ[𝓝 x] fun _ => 1) :
    physicalResidual (blend a i o) t x =
      physicalResidual o t x + (hartree (blend a i o t) x - hartree (o t) x) := by
  have hd : DifferentiableAt ℝ (fun s => a s x) t :=
    (differentiableAt_const 1).congr_of_eventuallyEq ht
  rw [residual hi ho ha x hd, commutator_zero hi ho ht hx, show a t x = 1 from hx.eq_of_nhds]
  simp [overlap]
#print axioms residual_outer

def dir11 (e : Item14.X) (f : Item14.Field) : Item14.Field :=
  fun y => fderiv ℝ f y e

theorem dir11_regular (e : Item14.X) {f : Item14.Field} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (dir11 e f) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact hd.differentiable_one.clm_apply (differentiable_const e)
#print axioms dir11_regular

theorem dir11_diag (e x : Item14.X) {f : Item14.Field} (hf : ContDiff ℝ 2 f) :
    iteratedFDeriv ℝ 2 f x ![e,e] = dir11 e (dir11 e f) x := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  unfold dir11
  rw [iteratedFDeriv_two_apply,
    fderiv_clm_apply (hd.differentiable_one x) (differentiableAt_const e)]
  simp
#print axioms dir11_diag

theorem dir11_mul (e : Item14.X) {f g : Item14.Field}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dir11 e (f*g) = f * dir11 e g + g * dir11 e f := by
  funext x
  unfold dir11
  rw [fderiv_mul (hf x) (hg x)]
  simp [smul_eq_mul]
#print axioms dir11_mul

theorem diag11_mul (e x : Item14.X) {f g : Item14.Field}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    iteratedFDeriv ℝ 2 (f*g) x ![e,e] =
      f x * iteratedFDeriv ℝ 2 g x ![e,e] +
      g x * iteratedFDeriv ℝ 2 f x ![e,e] + 2 * (dir11 e f x * dir11 e g x) := by
  have hf1 := hf.differentiable (by norm_num)
  have hg1 := hg.differentiable (by norm_num)
  have hdf := dir11_regular e hf
  have hdg := dir11_regular e hg
  have hadd (u v : Item14.Field) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
      dir11 e (u+v) x = dir11 e u x + dir11 e v x := by
    unfold dir11
    simp only [fderiv_add (hu x) (hv x), add_apply]
  have hfg : ContDiff ℝ 2 (f*g) := hf.mul hg
  rw [dir11_diag e x hfg, dir11_diag e x hg, dir11_diag e x hf,
    dir11_mul e hf1 hg1, hadd _ _ (hf1.mul hdg) (hg1.mul hdf),
    dir11_mul e hf1 hdg, dir11_mul e hg1 hdf]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring
#print axioms diag11_mul

/-- Cartesian trace of the product rule, keeping the differentiated factor visible. -/
theorem lapCom_explicit {b v : Item14.Field} (hb : ContDiff ℝ 2 b)
    (hv : ContDiff ℝ 2 v) (x : Item14.X) :
    lapCom b v x = v x * Laplacian.laplacian b x +
      2 * ∑ j : Fin 3, dir11 (EuclideanSpace.basisFun (Fin 3) ℝ j) b x *
        dir11 (EuclideanSpace.basisFun (Fin 3) ℝ j) v x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  unfold lapCom
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (b*v) e,
    laplacian_eq_iteratedFDeriv_orthonormalBasis v e,
    laplacian_eq_iteratedFDeriv_orthonormalBasis b e]
  have hdiag (j : Fin 3) := diag11_mul (e j) x hb hv
  simp only [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
#print axioms lapCom_explicit

end HBL.V7.Item50.Patch
end

/-! The integral effects of a varying splice survive away from its
transition region. Only the local cubic defect is quadratic in the
pointwise difference of the two fields. -/
noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate
namespace HBL.V7.Item50.Patch
open Item14 HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def cubPoint11 (z : ℂ) : ℂ := (‖z‖ ^ 2 : ℝ) * z

def potPoint11 (h : Item14.Field) (x : Item14.X) : ℝ :=
  hartreeKappa * ∫ y, densityRow h x y

def localDiff (a : ℝ) (u v w : ℂ) : ℂ :=
  cubPoint11 w - (1-(a:ℂ))*cubPoint11 u - (a:ℂ)*cubPoint11 v

def signedGap (h f : Item14.Field) (x : Item14.X) : ℝ :=
  hartreeKappa * ∫ y, (densityRow h x y - densityRow f x y)

def rowGap (h f : Item14.Field) (x : Item14.X) : ℝ :=
  hartreeKappa * ∫ y, ‖densityRow h x y - densityRow f x y‖

def overlapCost (a : ℝ) (f g h : Item14.Field) (x : Item14.X) : ℝ :=
  |potPoint11 h x| * ((1-a)*a*‖f x-g x‖^2*(‖h x‖ + ‖f x+g x‖)) +
  (1-a) * rowGap h f x * ‖f x‖^3 + a * rowGap h g x * ‖g x‖^3

theorem cubPoint11_norm (z : ℂ) : ‖cubPoint11 z‖ = ‖z‖^3 := by
  rw [cubPoint11,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  ring

theorem localDiff_factor {a : ℝ} {u v w : ℂ}
    (he : w = u + (a:ℂ)*(v-u)) :
    localDiff a u v w =
      -((1-(a:ℂ))*(a:ℂ)) * ((u-v)^2*conj w + (u+v)*(u-v)*conj (u-v)) := by
  have hn (z : ℂ) : (↑(‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    simpa only [Complex.ofReal_pow] using (Complex.mul_conj' z).symm
  unfold localDiff cubPoint11
  rw [hn,hn,hn,he]
  simp only [map_add,map_mul,map_sub,Complex.conj_ofReal]
  ring

theorem real_complement {a : ℝ} (ha : a ≤ 1) :
    ‖1-(a:ℂ)‖ = 1-a := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ha)]

theorem localDiff_le {a : ℝ} {u v w : ℂ} (ha : a ∈ Icc 0 1)
    (he : w = u + (a:ℂ)*(v-u)) :
    ‖localDiff a u v w‖ ≤ (1-a)*a*‖u-v‖^2*(‖w‖ + ‖u+v‖) := by
  rw [localDiff_factor he,norm_mul,norm_neg,norm_mul,real_complement ha.2,
    Complex.norm_real, Real.norm_of_nonneg ha.1]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (mul_nonneg (sub_nonneg.mpr ha.2) ha.1)).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_conj]
  exact le_of_eq (by ring)

theorem signedGap_eq {f h : Item14.Field} {x : Item14.X}
    (hh : Integrable (densityRow h x)) (hf : Integrable (densityRow f x)) :
    signedGap h f x = potPoint11 h x - potPoint11 f x := by
  unfold signedGap potPoint11
  rw [integral_sub hh hf,mul_sub]

theorem signedGap_le (h f : Item14.Field) (x : Item14.X) :
    |signedGap h f x| ≤ rowGap h f x := by
  have hk : 0 ≤ hartreeKappa := by unfold hartreeKappa; positivity
  rw [signedGap,rowGap,abs_mul,abs_of_nonneg hk,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hk

theorem hartree_cub (f : Item14.Field) (x : Item14.X) :
    Item14.hartree f x = (potPoint11 f x : ℂ) * cubPoint11 (f x) := by
  unfold hartree potPoint11 cubPoint11
  rw [mul_assoc]

theorem overlap_split (a : ℝ) {f g h : Item14.Field} {x : Item14.X}
    (hf : Integrable (densityRow f x)) (hg : Integrable (densityRow g x))
    (hh : Integrable (densityRow h x)) :
    overlap a f g h x =
      (potPoint11 h x : ℂ) * localDiff a (f x) (g x) (h x) +
      (1-(a:ℂ)) * (signedGap h f x : ℂ) * cubPoint11 (f x) +
      (a:ℂ) * (signedGap h g x : ℂ) * cubPoint11 (g x) := by
  rw [overlap,hartree_cub,hartree_cub,hartree_cub,localDiff,
    signedGap_eq hh hf,signedGap_eq hh hg,Complex.ofReal_sub,Complex.ofReal_sub]
  ring

theorem overlap_le {a : ℝ} {f g h : Item14.Field} {x : Item14.X}
    (ha : a ∈ Icc 0 1) (he : h x = f x + (a:ℂ)*(g x - f x))
    (hf : Integrable (densityRow f x)) (hg : Integrable (densityRow g x))
    (hh : Integrable (densityRow h x)) :
    ‖overlap a f g h x‖ ≤ overlapCost a f g h x := by
  rw [overlap_split a hf hg hh,overlapCost]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (localDiff_le ha he) (abs_nonneg _)
  · rw [norm_mul,norm_mul,real_complement ha.2,Complex.norm_real,Real.norm_eq_abs,cubPoint11_norm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (signedGap_le h f x) (sub_nonneg.mpr ha.2)) (by positivity)
  · rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.1,
      Complex.norm_real,Real.norm_eq_abs,cubPoint11_norm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (signedGap_le h g x) ha.1) (by positivity)

theorem overlap_zero {f g h : Item14.Field} {x : Item14.X}
    (he : h x = f x) (hf : Integrable (densityRow f x))
    (hh : Integrable (densityRow h x)) :
    overlap 0 f g h x = (signedGap h f x : ℂ) * cubPoint11 (f x) := by
  rw [overlap,hartree_cub,hartree_cub,signedGap_eq hh hf,Complex.ofReal_sub,he]
  simp only [Complex.ofReal_zero]
  ring

theorem overlap_one {f g h : Item14.Field} {x : Item14.X}
    (he : h x = g x) (hg : Integrable (densityRow g x))
    (hh : Integrable (densityRow h x)) :
    overlap 1 f g h x = (signedGap h g x : ℂ) * cubPoint11 (g x) := by
  rw [overlap,hartree_cub,hartree_cub g,signedGap_eq hh hg,Complex.ofReal_sub,he]
  simp only [Complex.ofReal_one]
  ring

#print axioms cubPoint11_norm
#print axioms localDiff_factor
#print axioms real_complement
#print axioms localDiff_le
#print axioms signedGap_eq
#print axioms signedGap_le
#print axioms hartree_cub
#print axioms overlap_split
#print axioms overlap_le
#print axioms overlap_zero
#print axioms overlap_one
end HBL.V7.Item50.Patch
end

/-! Exact convexity defect of the quartic density. The weights here
are evaluated at the source variable of the Hartree integral. -/
noncomputable section
open Set
namespace HBL.V7.Item50.Patch

def densityLoss (a : ℝ) (u v z : ℂ) : ℝ :=
  (1-a)*‖u‖^4 + a*‖v‖^4 - ‖z‖^4

theorem quadraticLoss_eq {a : ℝ} {u v z : ℂ} (he : z = u + (a:ℂ)*(v-u)) :
    ‖z‖^2 = (1-a)*‖u‖^2 + a*‖v‖^2 - a*(1-a)*‖u-v‖^2 := by
  rw [he]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem densityLoss_eq {a : ℝ} {u v z : ℂ} (he : z = u + (a:ℂ)*(v-u)) :
    densityLoss a u v z = a*(1-a)*((‖u‖^2 - ‖v‖^2)^2 +
      ‖u-v‖^2*((1-a)*‖u‖^2 + a*‖v‖^2 + ‖z‖^2)) := by
  have hz : ‖z‖^4 = (‖z‖^2)^2 := by ring
  rw [densityLoss,hz,quadraticLoss_eq he]
  ring

theorem densityLoss_bounds {a : ℝ} {u v z : ℂ} (ha : a ∈ Icc 0 1)
    (he : z = u + (a:ℂ)*(v-u)) :
    0 ≤ densityLoss a u v z ∧
      densityLoss a u v z ≤ 3*a*(1-a)*‖u-v‖^2*(‖u‖+‖v‖)^2 := by
  have ha0 := ha.1
  have hb := sub_nonneg.mpr ha.2
  have hmean : (1-a)*‖u‖^2 + a*‖v‖^2 ≤ (‖u‖+‖v‖)^2 := by
    calc
      _ ≤ 1*‖u‖^2 + 1*‖v‖^2 := add_le_add
        (mul_le_mul_of_nonneg_right (sub_le_self 1 ha0) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right ha.2 (sq_nonneg _))
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  have hz : ‖z‖^2 ≤ (‖u‖+‖v‖)^2 := by
    rw [quadraticLoss_eq he]
    exact (sub_le_self _ (by positivity)).trans hmean
  have hdiff : (‖u‖^2 - ‖v‖^2)^2 ≤ ‖u-v‖^2 * (‖u‖+‖v‖)^2 := by
    rw [sq_sub_sq,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le u v) 2)
      (sq_nonneg _)
  rw [densityLoss_eq he]
  constructor
  · positivity
  calc
    _ ≤ a*(1-a)*(‖u-v‖^2*(‖u‖+‖v‖)^2 +
        ‖u-v‖^2*((‖u‖+‖v‖)^2 + (‖u‖+‖v‖)^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiff
        (mul_le_mul_of_nonneg_left (add_le_add hmean hz) (sq_nonneg _))) (mul_nonneg ha0 hb)
    _ = _ := by ring

#print axioms quadraticLoss_eq
#print axioms densityLoss_eq
#print axioms densityLoss_bounds
end HBL.V7.Item50.Patch
end

/-! One common potential for both input fields. Its exact difference
from the spliced potential is a nonnegative, quadratically small integral. -/
noncomputable section
open Set Filter MeasureTheory
namespace HBL.V7.Item50.Patch
open Item14 HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def mixedRow (a : Item14.X → ℝ) (f g : Item14.Field) (x y : Item14.X) : ℝ :=
  (1-a y)*densityRow f x y + a y*densityRow g x y

def lossRow (a : Item14.X → ℝ) (f g h : Item14.Field) (x y : Item14.X) : ℝ :=
  physicalHartreeKernel (y-x) * densityLoss (a y) (f y) (g y) (h y)

def costRow (a : Item14.X → ℝ) (f g : Item14.Field) (x y : Item14.X) : ℝ :=
  physicalHartreeKernel (y-x) * (3*a y*(1-a y)*‖f y-g y‖^2*(‖f y‖+‖g y‖)^2)

def mixedPot (a : Item14.X → ℝ) (f g : Item14.Field) (x : Item14.X) : ℝ :=
  hartreeKappa * ∫ y, mixedRow a f g x y

def lossPot (a : Item14.X → ℝ) (f g h : Item14.Field) (x : Item14.X) : ℝ :=
  hartreeKappa * ∫ y, lossRow a f g h x y

def costPot (a : Item14.X → ℝ) (f g : Item14.Field) (x : Item14.X) : ℝ :=
  hartreeKappa * ∫ y, costRow a f g x y

theorem cost_cap {b : ℝ} (hb : b ∈ Icc 0 1) (u v : ℂ) :
    3*b*(1-b)*‖u-v‖^2*(‖u‖+‖v‖)^2 ≤ 48*(‖u‖^4+‖v‖^4) := by
  have h0 := hb.1
  have h1 := sub_nonneg.mpr hb.2
  have hA : 3*b*(1-b) ≤ 3 := by
    exact (mul_le_of_le_one_right (by positivity) (sub_le_self 1 h0)).trans
      (mul_le_of_le_one_right (by norm_num) hb.2)
  have hB : (‖u‖+‖v‖)^4 ≤ 16*(‖u‖^4+‖v‖^4) := by
    rcases le_total ‖u‖ ‖v‖ with h | h
    · have h' := pow_le_pow_left₀ (by positivity : 0 ≤ ‖u‖+‖v‖)
        (by linarith : ‖u‖+‖v‖ ≤ 2*‖v‖) 4
      nlinarith [pow_nonneg (norm_nonneg u) 4]
    · have h' := pow_le_pow_left₀ (by positivity : 0 ≤ ‖u‖+‖v‖)
        (by linarith : ‖u‖+‖v‖ ≤ 2*‖u‖) 4
      nlinarith [pow_nonneg (norm_nonneg v) 4]
  calc
    _ ≤ 3*(‖u‖+‖v‖)^2*(‖u‖+‖v‖)^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul hA (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2)
        (sq_nonneg _) (by norm_num)) (sq_nonneg _)
    _ = 3*(‖u‖+‖v‖)^4 := by ring
    _ ≤ _ := by linarith only [hB]

variable {a : Item14.X → ℝ} {f g h : Item14.Field} {x : Item14.X}

theorem lossRow_eq (a : Item14.X → ℝ) (f g h : Item14.Field) (x y : Item14.X) :
    lossRow a f g h x y = mixedRow a f g x y - densityRow h x y := by
  unfold lossRow mixedRow densityLoss densityRow
  ring

theorem mixed_bounds (ha : ∀ y, a y ∈ Icc 0 1)
    (ca : Continuous a) (cf : Continuous f) (cg : Continuous g)
    (he : ∀ y, h y = f y + (a y:ℂ)*(g y - f y))
    (hf : Integrable (densityRow f x)) (hg : Integrable (densityRow g x)) :
    mixedPot a f g x - potPoint11 h x = lossPot a f g h x ∧
    0 ≤ lossPot a f g h x ∧ lossPot a f g h x ≤ costPot a f g x ∧
    Integrable (densityRow h x) ∧ Integrable (mixedRow a f g x) ∧
    Integrable (lossRow a f g h x) ∧ Integrable (costRow a f g x) := by
  have hk (y : Item14.X) : 0 ≤ physicalHartreeKernel (y-x) :=
    inv_nonneg.mpr (sq_nonneg _)
  have hm : Measurable (fun y : Item14.X => physicalHartreeKernel (y-x)) := by
    have hs : Measurable (fun y : Item14.X => y - x) := measurable_id.sub measurable_const
    exact (hs.norm.pow_const 2).inv
  have pos (v : Item14.Field) (y : Item14.X) : 0 ≤ densityRow v x y :=
    mul_nonneg (hk y) (by positivity)
  have hrow (y : Item14.X) : 0 ≤ lossRow a f g h x y ∧
      lossRow a f g h x y ≤ costRow a f g x y := by
    obtain ⟨h0,h1⟩ := densityLoss_bounds (ha y) (he y)
    exact ⟨mul_nonneg (hk y) h0,mul_le_mul_of_nonneg_left h1 (hk y)⟩
  have hh0 (y : Item14.X) : densityRow h x y ≤ mixedRow a f g x y := by
    have h0 := (hrow y).1
    rw [lossRow_eq] at h0
    exact sub_nonneg.mp h0
  have hi : Integrable (mixedRow a f g x) := by
    refine (hf.fun_add hg).mono' (Measurable.aestronglyMeasurable ?_) ?_
    · have hc : Measurable (fun y => 1-a y) := measurable_const.sub ca.measurable
      exact (hc.mul (hm.mul (cf.measurable.norm.pow_const 4))).add
        (ca.measurable.mul (hm.mul (cg.measurable.norm.pow_const 4)))
    filter_upwards with y
    rw [Real.norm_of_nonneg ((pos h y).trans (hh0 y))]
    exact add_le_add
      (mul_le_of_le_one_left (pos f y) (sub_le_self 1 (ha y).1))
      (mul_le_of_le_one_left (pos g y) (ha y).2)
  have hh : Integrable (densityRow h x) := by
    have ch : Continuous h := by
      rw [show h = fun y => f y + (a y:ℂ)*(g y - f y) from funext he]
      exact cf.add ((Complex.continuous_ofReal.comp ca).mul (cg.sub cf))
    refine hi.mono' (hm.mul (ch.norm.pow 4).measurable).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (pos h y)]
    exact hh0 y
  have hc : Integrable (costRow a f g x) := by
    have hb : Continuous (fun y => 3*a y*(1-a y)*‖f y-g y‖^2*(‖f y‖+‖g y‖)^2) := by
      have k : Continuous (fun y => 3*a y*(1-a y)) :=
        (continuous_const.mul ca).mul (continuous_const.sub ca)
      exact (k.mul ((cf.sub cg).norm.pow 2)).mul ((cf.norm.add cg.norm).pow 2)
    refine ((hf.fun_add hg).const_mul 48).mono' (hm.mul hb.measurable).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg ((hrow y).1.trans (hrow y).2)]
    refine (mul_le_mul_of_nonneg_left (cost_cap (ha y) (f y) (g y)) (hk y)).trans_eq ?_
    unfold densityRow
    ring
  have eq : lossRow a f g h x = fun y => mixedRow a f g x y - densityRow h x y :=
    funext (lossRow_eq a f g h x)
  have hl : Integrable (lossRow a f g h x) := by
    rw [eq]
    exact hi.sub hh
  have κ0 : 0 ≤ hartreeKappa := by unfold hartreeKappa; positivity
  refine ⟨?_, mul_nonneg κ0 (integral_nonneg (fun y => (hrow y).1)),
    mul_le_mul_of_nonneg_left (integral_mono hl hc (fun y => (hrow y).2)) κ0,hh,hi,hl,hc⟩
  unfold mixedPot potPoint11 lossPot
  rw [eq,integral_sub hi hh,mul_sub]

#print axioms cost_cap
#print axioms lossRow_eq
#print axioms mixed_bounds
end HBL.V7.Item50.Patch
end

/-! Both regions see the same mixed potential. The nonlinear
adjustment is quadratic in the mismatch, including the density error.
The common potential must still be used in the two local equations. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace HBL.V7.Item50.Patch
open Item14

def inPotential (u : Flow) (t : ℝ) (x : Item14.X) (p : ℝ) : ℂ :=
  Complex.I * deriv (fun s => u s x) t + Laplacian.laplacian (u t) x +
    (p : ℂ) * cubPoint11 (u t x)

def potentialError (a : Item14.X → ℝ) (f g h : Item14.Field) (x : Item14.X) : ℂ :=
  (mixedPot a f g x : ℂ) * localDiff (a x) (f x) (g x) (h x) -
    (lossPot a f g h x : ℂ) * cubPoint11 (h x)

def total (a : ℝ → Item14.X → ℝ) (i o : Flow) (t : ℝ) (x : Item14.X) : ℂ :=
  let p := mixedPot (a t) (i t) (o t) x
  (1-(a t x:ℂ)) * inPotential i t x p + (a t x:ℂ) * inPotential o t x p +
  commutator a i o t x + potentialError (a t) (i t) (o t) (blend a i o t) x

structure SmoothAt (a : ℝ → Item14.X → ℝ) (i o : Flow) (t : ℝ) : Prop where
  inside : AdmissibleAt i t
  outside : AdmissibleAt o t
  cutoff : ContDiff ℝ 2 (a t)
  range : ∀ y, a t y ∈ Icc 0 1
  time : ∀ x, DifferentiableAt ℝ (fun s => a s x) t

variable {a : ℝ → Item14.X → ℝ} {i o : Flow} {t : ℝ}

theorem common_identity (h : SmoothAt a i o t) (x : Item14.X) :
    physicalResidual (blend a i o) t x = total a i o t x := by
  have hc := (mixed_bounds (h := blend a i o t) h.range h.cutoff.continuous
    h.inside.2.1.continuous h.outside.2.1.continuous (fun _ => rfl)
    (h.inside.2.2 x) (h.outside.2.2 x)).1
  rw [Patch.residual h.inside h.outside h.cutoff x (h.time x)]
  unfold total potentialError inPotential overlap physicalResidual localDiff
  simp only [hartree_cub,← hc,Complex.ofReal_sub]
  ring

theorem common_bound (h : SmoothAt a i o t) (x : Item14.X) :
    let f := i t
    let g := o t
    let z := blend a i o t
    ‖potentialError (a t) f g z x‖ ≤
      |mixedPot (a t) f g x| * ((1-a t x)*a t x*‖f x-g x‖^2*(‖z x‖ + ‖f x+g x‖)) +
      costPot (a t) f g x * ‖z x‖^3 := by
  have hc := mixed_bounds (h := blend a i o t) h.range h.cutoff.continuous
    h.inside.2.1.continuous h.outside.2.1.continuous (fun _ => rfl)
    (h.inside.2.2 x) (h.outside.2.2 x)
  dsimp only
  unfold potentialError
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (localDiff_le (h.range x) rfl) (abs_nonneg _)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.2.1,cubPoint11_norm]
    exact mul_le_mul_of_nonneg_right hc.2.2.1 (by positivity)

#print axioms common_identity
#print axioms common_bound
end HBL.V7.Item50.Patch
end

/-! Quadratic gain from agreement on the transition region and inverse
square decay away from it. No smallness is required outside the region. -/
noncomputable section
open Set MeasureTheory
namespace HBL.V7.Item50.Patch
open Item14 HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def transitionWeight (a : Item14.X → ℝ) (f g : Item14.Field) (y : Item14.X) : ℝ :=
  3*a y*(1-a y)*(‖f y‖+‖g y‖)^2

variable {a : Item14.X → ℝ} {f g : Item14.Field} {x : Item14.X} {R r ρ : ℝ}

theorem cutoff_cases {b : ℝ} (hb : b ∈ Icc 0 1) :
    b = 0 ∨ b = 1 ∨ b ∈ Ioo 0 1 := by
  rcases hb.1.eq_or_lt with h | h
  · exact .inl h.symm
  rcases hb.2.eq_or_lt with k | k
  · exact .inr (.inl k)
  exact .inr (.inr ⟨h,k⟩)

theorem transition_integrable (ha : ∀ y, a y ∈ Icc 0 1)
    (ca : Continuous a) (cf : Continuous f) (cg : Continuous g)
    (hR : ∀ y, a y ∈ Ioo 0 1 → ‖y‖ ≤ R) :
    Integrable (transitionWeight a f g) := by
  have h : Continuous (transitionWeight a f g) := by
    have k : Continuous (fun y => 3*a y*(1-a y)) :=
      (continuous_const.mul ca).mul (continuous_const.sub ca)
    exact k.mul ((cf.norm.add cg.norm).pow 2)
  apply h.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Item14.X) R)
  intro y hy
  change transitionWeight a f g y ≠ 0 at hy
  rw [Metric.mem_closedBall,dist_zero_right]
  rcases cutoff_cases (ha y) with h0 | h1 | ht
  · exact (hy (by simp [transitionWeight,h0])).elim
  · exact (hy (by simp [transitionWeight,h1])).elim
  exact hR y ht

theorem costPot_away (ha : ∀ y, a y ∈ Icc 0 1)
    (ca : Continuous a) (cf : Continuous f) (cg : Continuous g)
    (hR : ∀ y, a y ∈ Ioo 0 1 → ‖y‖ ≤ R)
    (hr : 0 < r) (sep : ∀ y, a y ∈ Ioo 0 1 → r ≤ ‖y-x‖)
    (agree : ∀ y, a y ∈ Ioo 0 1 → ‖f y-g y‖ ≤ ρ)
    (hc : Integrable (costRow a f g x)) :
    costPot a f g x ≤
      hartreeKappa * ((r^2)⁻¹ * ρ^2 * ∫ y, transitionWeight a f g y) := by
  have hm := transition_integrable ha ca cf cg hR
  rw [costPot]
  apply mul_le_mul_of_nonneg_left _ (by unfold hartreeKappa; positivity)
  rw [← integral_const_mul]
  apply integral_mono hc (hm.const_mul _)
  intro y
  rcases cutoff_cases (ha y) with h0 | h1 | ht
  · simp [costRow,transitionWeight,h0]
  · simp [costRow,transitionWeight,h1]
  have hw : 0 ≤ transitionWeight a f g y := by
    have h0 := ht.1
    have h1 := sub_pos.mpr ht.2
    unfold transitionWeight
    positivity
  have hk : physicalHartreeKernel (y-x) ≤ (r^2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le (sep y ht) 2)
  calc
    costRow a f g x y = physicalHartreeKernel (y-x) * ‖f y-g y‖^2 *
        transitionWeight a f g y := by unfold costRow transitionWeight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hk
      (pow_le_pow_left₀ (norm_nonneg _) (agree y ht) 2) (sq_nonneg _) (by positivity)) hw

theorem potentialError_away {c : ℝ → Item14.X → ℝ} {i o : Flow} {t : ℝ}
    (h : SmoothAt c i o t) (hR : ∀ y, c t y ∈ Ioo 0 1 → ‖y‖ ≤ R)
    (hr : 0 < r) (sep : ∀ y, c t y ∈ Ioo 0 1 → r ≤ ‖y-x‖)
    (agree : ∀ y, c t y ∈ Ioo 0 1 → ‖i t y-o t y‖ ≤ ρ) :
    ‖potentialError (c t) (i t) (o t) (blend c i o t) x‖ ≤
      hartreeKappa * ((r^2)⁻¹ * ρ^2 * ∫ y, transitionWeight (c t) (i t) (o t) y) *
        ‖blend c i o t x‖^3 := by
  have ca := h.cutoff.continuous
  have cf := h.inside.2.1.continuous
  have cg := h.outside.2.1.continuous
  have hc := mixed_bounds (h := blend c i o t) h.range ca cf cg
    (fun _ => rfl) (h.inside.2.2 x) (h.outside.2.2 x)
  have hb := costPot_away h.range ca cf cg hR hr sep agree hc.2.2.2.2.2.2
  have he : (1-c t x)*c t x = 0 := by
    rcases cutoff_cases (h.range x) with h0 | h1 | ht
    · simp [h0]
    · simp [h1]
    have hle := sep x ht
    rw [sub_self,norm_zero] at hle
    exact (hr.not_ge hle).elim
  have H := common_bound h x
  dsimp only at H
  rw [he,zero_mul,zero_mul,mul_zero,zero_add] at H
  exact H.trans (mul_le_mul_of_nonneg_right hb (by positivity))

theorem annular_separation {L : ℝ}
    (band : ∀ y, a y ∈ Ioo 0 1 → ‖y‖ ∈ Icc L R)
    (hx : ‖x‖ + r ≤ L ∨ R + r ≤ ‖x‖) :
    ∀ y, a y ∈ Ioo 0 1 → r ≤ ‖y-x‖ := by
  intro y hy
  rcases hx with hi | ho
  · linarith only [hi,(band y hy).1,norm_sub_norm_le y x]
  have he := norm_sub_norm_le x y
  rw [norm_sub_rev x y] at he
  linarith only [ho,(band y hy).2,he]

#print axioms cutoff_cases
#print axioms transition_integrable
#print axioms costPot_away
#print axioms potentialError_away
#print axioms annular_separation
end HBL.V7.Item50.Patch
end

/-! A uniform relative mismatch on the transition region gives a
quadratic estimate at every observation point, including the transition. -/
noncomputable section
open Set MeasureTheory
namespace HBL.V7.Item50.Patch
open Item14 HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

variable {a : Item14.X → ℝ} {f g : Item14.Field} {x : Item14.X} {ρ : ℝ}

theorem relative_quartic {b : ℝ} {u v : ℂ} (hb : b ∈ Icc 0 1)
    (agree : b ∈ Ioo 0 1 → ‖u-v‖ ≤ ρ*(‖u‖+‖v‖)) :
    3*b*(1-b)*‖u-v‖^2*(‖u‖+‖v‖)^2 ≤ 6*ρ^2*(‖u‖^4+‖v‖^4) := by
  rcases cutoff_cases hb with h0 | h1 | h
  · simp only [h0,mul_zero,zero_mul]
    positivity
  · simp only [h1,sub_self,mul_zero,zero_mul]
    positivity
  have hw : 3*b*(1-b) ≤ 3/4 := by nlinarith only [sq_nonneg (b-1/2)]
  have h4 : (‖u‖+‖v‖)^4 ≤ 8*(‖u‖^4+‖v‖^4) := by
    simpa only [show (2:ℝ)^(4-1:ℕ) = 8 by norm_num] using
      add_pow_le (norm_nonneg u) (norm_nonneg v) 4
  calc
    _ ≤ (3/4)*(ρ*(‖u‖+‖v‖))^2*(‖u‖+‖v‖)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hw
        (pow_le_pow_left₀ (norm_nonneg _) (agree h) 2) (sq_nonneg _) (by norm_num))
        (sq_nonneg _)
    _ = (3/4)*ρ^2*(‖u‖+‖v‖)^4 := by ring
    _ ≤ (3/4)*ρ^2*(8*(‖u‖^4+‖v‖^4)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

theorem costPot_relative (ha : ∀ y, a y ∈ Icc 0 1)
    (agree : ∀ y, a y ∈ Ioo 0 1 → ‖f y-g y‖ ≤ ρ*(‖f y‖+‖g y‖))
    (hf : Integrable (densityRow f x)) (hg : Integrable (densityRow g x))
    (hc : Integrable (costRow a f g x)) :
    costPot a f g x ≤ 6*ρ^2*(potPoint11 f x + potPoint11 g x) := by
  have hd : (∫ y, costRow a f g x y) ≤
      ∫ y, 6*ρ^2*(densityRow f x y + densityRow g x y) := by
    apply integral_mono hc ((hf.fun_add hg).const_mul _)
    intro y
    have hk : 0 ≤ physicalHartreeKernel (y-x) := inv_nonneg.mpr (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (relative_quartic (ha y) (agree y)) hk).trans_eq ?_
    unfold densityRow
    ring
  rw [integral_const_mul,integral_add hf hg] at hd
  unfold costPot potPoint11
  have hk : 0 ≤ hartreeKappa := by unfold hartreeKappa; positivity
  exact (mul_le_mul_of_nonneg_left hd hk).trans_eq (by ring)

theorem potentialError_relative {c : ℝ → Item14.X → ℝ} {i o : Flow} {t : ℝ}
    (h : SmoothAt c i o t)
    (agree : ∀ y, c t y ∈ Ioo 0 1 → ‖i t y-o t y‖ ≤ ρ*(‖i t y‖+‖o t y‖))
    (x : Item14.X) :
    let f := i t
    let g := o t
    let z := blend c i o t
    ‖potentialError (c t) f g z x‖ ≤ ρ^2 *
      (|mixedPot (c t) f g x| * ((1-c t x)*c t x*(‖f x‖+‖g x‖)^2*(‖z x‖+‖f x+g x‖)) +
        6*(potPoint11 f x + potPoint11 g x)*‖z x‖^3) := by
  have hf := h.inside.2.2 x
  have hg := h.outside.2.2 x
  have hc := mixed_bounds (h := blend c i o t) h.range h.cutoff.continuous
    h.inside.2.1.continuous h.outside.2.1.continuous (fun _ => rfl) hf hg
  have hb := costPot_relative h.range agree hf hg hc.2.2.2.2.2.2
  have hl : (1-c t x)*c t x*‖i t x-o t x‖^2 ≤
      (1-c t x)*c t x*(ρ*(‖i t x‖+‖o t x‖))^2 := by
    rcases cutoff_cases (h.range x) with h0 | h1 | ht
    · simp [h0]
    · simp [h1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (agree x ht) 2)
      (mul_nonneg (sub_nonneg.mpr ht.2.le) ht.1.le)
  dsimp only
  refine (common_bound h x).trans ?_
  calc
    _ ≤ |mixedPot (c t) (i t) (o t) x| *
        ((1-c t x)*c t x*(ρ*(‖i t x‖+‖o t x‖))^2*
          (‖blend c i o t x‖+‖i t x+o t x‖)) +
        6*ρ^2*(potPoint11 (i t) x + potPoint11 (o t) x)*‖blend c i o t x‖^3 :=
      add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (by positivity)) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb (by positivity))
    _ = _ := by ring

#print axioms relative_quartic
#print axioms costPot_relative
#print axioms potentialError_relative
end HBL.V7.Item50.Patch
end

/-! Read the error from the *total* physical splice at a single
endpoint zero. Invert the exact residual scaling, not merely its norm. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.V7.Item50.Patch
open Item14 Item50PDE
variable {a : ℝ → Item14.X → ℝ} {i o : Flow} {ν γ s : ℝ} {v : Flow}

def instant (ν s : ℝ) := -Item36.tau ν s

theorem at_instant (hν : 1 < ν) (hs : 0 < s) :
    instant ν s < 0 ∧ clock 0 ν (instant ν s) = s := by
  have hn : 0 < ν := by linarith
  have h : 0 < 2*ν*s := by positivity
  constructor
  · unfold instant Item36.tau
    exact neg_neg_of_pos (by positivity)
  unfold clock instant Item36.tau
  rw [zero_sub,neg_neg,← Real.rpow_mul h.le,
    show -(1/(2*ν))*(-2*ν) = 1 by field_simp,Real.rpow_one]
  field_simp

theorem invert_clock {T t : ℝ} (hν : 1 < ν) (ht : t < T) :
    instant ν (Item47.clock T ν t) = shift 0 T t := by
  have hn : 0 < 2*ν := by linarith
  unfold instant Item36.tau Item47.clock shift
  rw [mul_div_cancel₀ _ hn.ne',← Real.rpow_mul (sub_pos.mpr ht).le,
    show (-2*ν)* -(1/(2*ν)) = 1 by field_simp,Real.rpow_one,zero_sub]

theorem instant_limit (hν : 1 < ν) :
    Tendsto (instant ν) atTop (𝓝[<] 0) := by
  have hn : 0 < ν := by linarith
  have h : Tendsto (Item36.tau ν) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < 1/(2*ν) by positivity)).comp
      (tendsto_id.atTop_mul_const' (by positivity : 0 < 2*ν) |>.congr fun s => mul_comm s _)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [neg_zero,show instant ν = fun s => -Item36.tau ν s by rfl] using h.neg
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs using (at_instant hν hs).1

def pulled (ν γ : ℝ) (a : ℝ → Item14.X → ℝ) (i o : Flow) (s : ℝ) (y : Item14.X) :=
  let t := instant ν s
  let l := scale 0 ν t
  total a i o t (l⁻¹ • y) /
    (phase (angle 0 γ t) * (Real.sqrt l : ℂ) * (l : ℂ)^2)

def Joins (ν γ : ℝ) (a : ℝ → Item14.X → ℝ) (i o v : Flow) : Prop :=
  ∃ t₀ < (0:ℝ), ∀ t ∈ Ioo t₀ 0,
    SmoothAt a i o t ∧ lift 0 ν γ v t = blend a i o t

theorem Joins.identify (hν : 1 < ν) (j : Joins ν γ a i o v) :
    ∀ᶠ s in atTop, Regular v s →
      ∀ y, pulled ν γ a i o s y = normalizedResidual ν γ v s y := by
  obtain ⟨r,hr,hj⟩ := j
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 0, t ∈ Ioo r 0 := Ioo_mem_nhdsLT hr
  filter_upwards [eventually_gt_atTop (0:ℝ),(instant_limit hν).eventually ht] with s hs hh
  intro hv y
  let t := instant ν s
  have h0 : t ∈ Ioo r 0 := hh
  have hs' : clock 0 ν t = s := (at_instant hν hs).2
  let l := scale 0 ν t
  have hl : 0 < l := (clock_jets 0 ν γ t hν h0.2).1
  let x := l⁻¹ • y
  have he : scale 0 ν t • x = y := smul_inv_smul₀ hl.ne' _
  have hp : Regular v (clock 0 ν t) := hs'.symm ▸ hv
  have heq : (fun t' => lift 0 ν γ v t' x) =ᶠ[𝓝 t] (fun t' => blend a i o t' x) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with u hu using congrFun (hj u hu).2 x
  have hE : physicalResidual (lift 0 ν γ v) t x =
      physicalResidual (blend a i o) t x := by
    unfold physicalResidual
    rw [heq.deriv_eq,(hj t h0).2]
  change total a i o t x /
    (phase (angle 0 γ t) * (Real.sqrt l : ℂ) * (l : ℂ)^2) = _
  rw [← common_identity (hj t h0).1,← hE,
    residual_identity 0 ν γ t v x hν h0.2 (hp.1 _) hp.2,he,hs']
  have nz : phase (angle 0 γ t) * (Real.sqrt l : ℂ) * (l : ℂ)^2 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hl).ne'))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hl.ne'))
  exact mul_div_cancel_left₀ _ nz

theorem Joins.trace (hν : 1 < ν) (j : Joins ν γ a i o v)
    {w : ℝ → ℂ} {F : Item47.Field}
    (h : ∀ᶠ s : ℝ in atTop, ∀ y : Item14.X, y ≠ 0 →
      blend a i o (instant ν s) y = Core 0 ν γ (instant ν s) y + w ‖y‖ + F s ‖y‖) :
    ShapeAt ν γ v w F := by
  obtain ⟨r,hr,hj⟩ := j
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 0, t ∈ Ioo r 0 := Ioo_mem_nhdsLT hr
  filter_upwards [h,(instant_limit hν).eventually ht] with s hs hh
  intro T t hT hclock y hy
  have he : instant ν s = shift 0 T t := hclock ▸ invert_clock hν hT
  have hw := (congrFun (hj (instant ν s) hh).2 y).trans (hs y hy)
  rw [he,shift_core,shift_lift] at hw
  exact hw

#print axioms at_instant
#print axioms invert_clock
#print axioms instant_limit
#print axioms Joins.identify
#print axioms Joins.trace
end HBL.V7.Item50.Patch
end

/-! The nonlinear bound only needs the product of the size of the
weighted forcing and the nonlinear weight to go to zero. -/
noncomputable section
open Filter
open scoped Topology
namespace HBL.V7.Item50.Patch
universe u
open Item49
variable {E D F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Unlike solving separately at each S with an unspecified constant, this
gives a single late-time threshold even when the complete path space varies with S. -/
theorem tail_ball (A : Item41.Factors E D F P)
    {M m μ e C b : ℝ} (hM : 0 ≤ M) (hm : 1 ≤ m)
    {d : ℝ → ℝ} (hd : Tendsto (fun S : ℝ => S^(1-m)*d S) atTop (𝓝 0)) :
    let K := 2*gain m μ C
    ∀ᶠ S : ℝ in atTop, 2*K*d S ≤ S^m ∧ ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (H : Model X E S m μ e C b) (V R : ℝ → E),
      (∀ s ≥ S, ‖V s‖ ≤ M) → 0 ≤ d S → Bound S m R (d S) →
      (∀ x, ‖x‖ ≤ 2*K*d S → H.admissible (source A H.ev R V x)) →
      ∃! x, ‖x‖ ≤ 2*K*d S ∧ H.solve (source A H.ev R V x) = x ∧
        (∀ s ≥ S, R s + H.L x s + A.Q (V s) (H.ev s x) = 0) := by
  intro K
  obtain ⟨L,hL,hq⟩ := A.weighted_remainder M hM
  have hf : Tendsto (fun S : ℝ => S^(1-m)*(2*K*d S)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_left_comm (2*K)] using hd.const_mul (2*K)
  have hf' := hf.add hf
  rw [zero_add] at hf'
  have hg := (hf'.const_mul L).const_mul K
  rw [mul_zero,mul_zero] at hg
  filter_upwards [eventually_ge_atTop (1:ℝ),hf'.eventually (gt_mem_nhds one_pos),
    hg.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with S hs hr hc
  let r := 2*K*d S
  have hS := one_pos.trans_le hs
  have ha' : S^(1-m)*r + S^(1-m)*r < 1 := hr
  have ht : r+r ≤ S^m := by
    have h0 := Real.rpow_pos_of_pos hS (1-m)
    rw [← mul_add] at ha'
    apply le_of_mul_le_mul_left _ h0
    rw [← Real.rpow_add hS,sub_add_cancel,Real.rpow_one]
    exact ha'.le.trans hs
  refine ⟨?_,?_⟩
  · change r ≤ S^m
    linarith [Real.rpow_pos_of_pos hS m]
  intro X _ _ _ H V R hv hb hR ha
  have hK : 0 ≤ K := mul_nonneg (by norm_num) H.gain_nonneg
  have hr0 : 0 ≤ r := by unfold r;positivity
  have hsmall : K*(L*S^(1-m)*(r+r)) ≤ 1/2 := by
    rw [mul_assoc L, mul_add (S^_)]
    exact le_of_lt hc
  let G := H.toGreen
  let T := fun x => H.solve (source A H.ev R V x)
  have hz : ‖T 0‖ ≤ r/2 := by
    have h0 (s : ℝ) : A.Q (V s) 0 = 0 := by rw [A.Q_eq];simp [Item41.remainder]
    refine le_trans (G.estimate _ (ha 0 (by rw [norm_zero]; exact hr0)) _ hb ?_) ?_
    · intro s h
      simpa [source,h0] using hR s h
    change 2*gain m μ C*d S ≤ 2*K*d S/2
    unfold K
    exact le_of_eq (by ring)
  have hl (x y : X) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖T x - T y‖ ≤ 1/2 * ‖x-y‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x-y)))
    rw [mul_assoc K]
    refine G.difference _ _ (ha _ hx) (ha _ hy) _ (by positivity) ?_
    intro s h
    have hxy := H.upper s h (x-y)
    rw [map_sub] at hxy
    have hu := (hq hS h hm ht _ _ _ (hv s h)
      ((H.upper s h x).trans hx) ((H.upper s h y).trans hy) hxy).2
    unfold source
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact hu
  obtain ⟨x,⟨hx,heq⟩,hu⟩ := ball_contraction T hr0 hz hl
  refine ⟨x,⟨hx,heq,?_⟩,fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩
  intro s h
  have he := (H.equation (ha _ hx)).2 s h
  change H.L (T x) s = _ at he
  rw [heq] at he
  rw [he,source,← add_sub_assoc,add_neg_cancel,zero_sub,neg_add_cancel]

#print axioms tail_ball
end HBL.V7.Item50.Patch
end

/-! Use a single weight and an actual total residual. No logarithmic
time derivative of that residual is required for the continuous solver. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50.Patch
open Item46 Item49 Item50PDE
universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m μ e C b L ν γ : ℝ}

theorem power_tail (hm : 1 < m) (D₀ : ℝ) :
    Tendsto (fun S : ℝ => S^(1-m)*D₀) atTop (𝓝 0) := by
  simpa only [neg_sub,zero_mul] using
    (tendsto_rpow_neg_atTop (sub_pos.mpr hm)).mul_const D₀

theorem borderline_tail {d : ℝ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun S : ℝ => S^((1:ℝ)-1)*d S) atTop (𝓝 0) := by
  simpa only [sub_self,Real.rpow_zero,one_mul] using hd

theorem correct_tail (A : Item41.Factors E D P P)
    (B : Item41.Spatial E D P) (hA : B.Realizes A)
    (hν : 1 < ν) (hL : 0 ≤ L) (hm : 1 ≤ m) (hb : 0 ≤ b) (gap : 4*C*b ≤ m-μ)
    {d : ℝ → ℝ} (hd : Tendsto (fun S : ℝ => S^(1-m)*d S) atTop (𝓝 0))
    (U : ℝ → Op E) (V R : ℝ → E) (γ : ℝ) (e : ℝ) :
    ∀ᶠ S : ℝ in atTop, 1 ≤ S ∧
      ∀ F : Split E S m μ e C, FlowCont F →
        ContinuousOn U (Ici S) → (∀ s ≥ S, ∀ y, s*‖U s y‖ ≤ b*‖y‖) →
        (∀ s ≥ S, ‖V s‖ ≤ L) → 0 ≤ d S → Bound S m R (d S) →
        ContinuousOn V (Ici S) → ContinuousOn R (Ici S) →
        Generator ν γ B A F U V → ClassicalData ν γ B V R S →
        ∃ x : Paths E S, ‖x‖ ≤ 2*(2*gain m μ C)*d S ∧
          Fits ν γ (S+1) B A V R (Paths.ev S m) (lin F U) x ∧
          (∀ s ≥ S, Paths.ev S m s x =
            F.D (fun t => source A (Paths.ev S m) R V x t + U t (Paths.ev S m t x)) s) ∧
          ∀ T : ℝ, (∀ t ∈ Ico 0 T, S+1 ≤ Item47.clock T ν t) →
            equation T (physical T ν γ B V (Paths.ev S m) x) := by
  have ht := tail_ball.{v} A (μ := μ) (e := e) (C := C) (b := b) hL hm hd
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with S hS hS1
  refine ⟨hS1,?_⟩
  intro F c hu hp hv hds hR vc rc gen bg
  let T := Paths.concrete F c gen.law hb hp hu
  let Z : Model (Paths E S) E S m μ e C b := {
    toSplit := T.toSplit
    ev := T.ev
    upper := T.upper
    lower := T.lower
    admissible := T.admissible
    finite := T.finite
    meas := T.meas
    L₀ := T.L₀
    realize := T.realize
    P := U
    hb := hb
    coeff := hp
    closed := T.closed
    gap := gap }
  have hct : Ct S m R := ⟨rc,d S,hds,hR⟩
  have had (x : Paths E S) (hx : ‖x‖ ≤ 2*(2*gain m μ C)*d S) :
      Ct S m (source A (Paths.ev S m) R V x) :=
    ct_source A F.hS hm hL hv vc hct (Paths.upper F.hS) x (Paths.cont F.hS x)
      (hx.trans hS.1)
  obtain ⟨x,⟨hx,heq,hq⟩,_⟩ := hS.2 (Paths E S) Z V R hv hds hR had
  have hn := (Z.equation (had x hx)).1
  change Z.Normalized (source A Z.ev R V x) (Z.solve (source A Z.ev R V x)) at hn
  rw [heq] at hn
  have hsum := ct_coupling F.hS hb (Paths.upper F.hS) hp
    (fun y => hu.clm_apply (Paths.cont F.hS y)) (had x hx) x
  have fit := bg.matched c gen x ⟨hsum,hn⟩
  exact ⟨x,hx,fit,hn,fun T ht =>
    to_physical hν ht hA fit (fun s hs => hq s (by linarith))⟩

#print axioms power_tail
#print axioms borderline_tail
#print axioms correct_tail
end HBL.V7.Item50.Patch
end

/-! Intrinsic blow-up rate of a norm of the solution. The leading
constant is a fixed strictly positive L² norm, independent of the splice. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace HBL.V7.Item50
open Item50Terminal
open Item50Energy (H X)
open AtOrigin
variable {T ν γ ε δ : ℝ} {g : H} {h : H2} {w : ℝ → ℂ}

def lapConstant : ℝ := ‖ground_lap_mem.toLp _‖

theorem lapConstant_pos : 0 < lapConstant := by
  apply norm_pos_iff.mpr
  intro h0
  have hw := ground_lap_mem.coeFn_toLp
  rw [h0] at hw
  obtain ⟨x,hx,hz⟩ := ((Lp.coeFn_zero ℂ 2 (volume : Measure X)).and hw).exists
  have he : Laplacian.laplacian Item14.ground x = 0 := hz.symm.trans hx
  have h := Item14.ground_stationary_all x
  rw [he,zero_add,Item14.ground_hartree_all] at h
  have hp : 0 < ‖Item14.ground x‖ := by
    rw [Item14.ground_norm]
    change 0 < (Real.sqrt (1+‖x‖^2))⁻¹
    positivity
  exact (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) (pow_ne_zero 5 (norm_pos_iff.mp hp))) h

theorem core_lap_exact {t : ℝ} (hν : 1 < ν) (ht : t < T)
    {c : H2} (hc : Lap (Core T ν γ t) c) :
    ‖c‖ = freq T ν t * lapConstant := by
  obtain ⟨hp,hk⟩ := scale_formula hν ht
  have hf : 0 < freq T ν t := hk.symm ▸ inv_pos.mpr hp
  obtain ⟨z,hz,he⟩ := wave_lap_norm Item50Bubble.ground Item14.ground_smooth
    (ground_lap_mem.toLp _) ground_lap_mem.coeFn_toLp _ (γ*Real.log (T-t)) hf
  have hcz : c = z := by
    apply Lp.ext
    filter_upwards [hc,hz] with x h1 h2 using h1.trans h2.symm
  rw [hcz]
  exact he

def LapRate (T ν δ : ℝ) (Z : ℝ → H2) : Prop :=
  0 < lapConstant ∧
  (∀ t ∈ Ico 0 T, |‖Z t‖ - freq T ν t * lapConstant| < δ) ∧
  Tendsto (fun t => (T-t)^(1/2+ν)*‖Z t‖) (𝓝[<] T) (𝓝 lapConstant) ∧
  Tendsto (fun t => ‖Z t‖) (𝓝[<] T) atTop

theorem Along.rate {u : Item14.Flow} {U B : ℝ → H} {Z C : ℝ → H2}
    (hT : 0 < T) (hν : 1 < ν) (ha : Along T ν γ u g h U B Z C)
    (hs : ∀ t ∈ Ico 0 T, ‖Z t-C t‖ < δ) : LapRate T ν δ Z := by
  have he (t : ℝ) (ht : t ∈ Ico 0 T) :
      |‖Z t‖ - freq T ν t * lapConstant| < δ := by
    rw [← core_lap_exact hν ht.2 (ha.bubble t ht).snd]
    exact (abs_norm_sub_norm_le _ _).trans_lt (hs t ht)
  have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hi
  have hlen : Tendsto (lengthScale T ν) (𝓝[<] T) (𝓝 0) :=
    hl.rpow_const_nhds_zero (by linarith : 0 < 1/2+ν)
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [self_mem_nhdsWithin,hi.eventually (lt_mem_nhds hT)] with t h1 h2
    exact ⟨le_of_lt h2,h1⟩
  have hp : Tendsto (lengthScale T ν) (𝓝[<] T) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlen,ht.mono fun _ h => (scale_formula hν h.2).1⟩
  refine ⟨lapConstant_pos,he,?_,?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h0 := hlen.mul_const δ
    rw [zero_mul] at h0
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [ht] with t ht'
    obtain ⟨p,hf⟩ := scale_formula hν ht'.2
    change ‖lengthScale T ν t*‖Z t‖-lapConstant‖ ≤ _
    have ha' := mul_le_mul_of_nonneg_left (he t ht').le p.le
    rwa [← abs_of_pos p,← abs_mul,mul_sub,hf,← mul_assoc,mul_inv_cancel₀ p.ne',
      one_mul,abs_of_pos p,← Real.norm_eq_abs] at ha'
  · have hf : Tendsto (freq T ν) (𝓝[<] T) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hp).congr' (ht.mono fun _ h =>
        (scale_formula hν h.2).2.symm)
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [ht,(hf.atTop_mul_const lapConstant_pos).eventually
      (eventually_ge_atTop (b+δ))] with t ht' hlarge
    have hlow := (abs_lt.mp (he t ht')).1
    change b+δ ≤ freq T ν t * lapConstant at hlarge
    linarith

def MeasuredRate (T ν γ ε δ : ℝ) (w : ℝ → ℂ) (g : H) (h : H2) : Prop :=
  TerminalData w g h ∧
  ∃ (u : Item14.Flow) (U B : ℝ → H) (Z C : ℝ → H2) (W : H),
    Gradient Item50Bubble.ground W ∧ W ≠ 0 ∧ equation T u ∧
    Along T ν γ u g h U B Z C ∧
    (∀ t ∈ Ico 0 T, Radial (u t) ∧
      Pair (u t - Core T ν γ t) (U t-B t) (Z t-C t) ∧
      ‖U t - B t‖ + ‖Z t - C t‖ < δ ∧ ‖U t‖ ≤ ‖W‖ + δ ∧
      |Item50Potential.energy (u t) (U t) - Item50Potential.energy Item50Bubble.ground W| < ε) ∧
    LapRate T ν δ Z ∧
    Tendsto (fun t => ‖U t‖^2) (𝓝[<] T) (𝓝 (‖W‖^2 + ‖g‖^2)) ∧
    (∀ v : H, ¬ Tendsto U (𝓝[<] T) (𝓝 v)) ∧
    (∀ L : ℝ, T ≤ L → ContinuousOn U (Ico 0 L) → L = T) ∧
    ∀ φ : X → ℝ, Continuous φ → ∀ K : ℝ, (∀ y, |φ y| ≤ K) →
      Tendsto (fun t => ∫ y, φ y * ‖U t y‖^2) (𝓝[<] T)
        (𝓝 (φ 0 * ‖W‖^2 + ∫ y, φ y * ‖g y‖^2))

theorem TwoNorm.measured (hT : 0 < T) (hν : 1 < ν)
    (z : TwoNorm T ν γ ε δ w g h) : MeasuredRate T ν γ ε δ w g h := by
  obtain ⟨hw,u,U,B,Z,C,W,hg,hn,he,ha,hs,hx,hm,hμ⟩ := z
  refine ⟨hw,u,U,B,Z,C,W,hg,hn,he,ha,hs,ha.rate hT hν ?_,?_,hx,hm,hμ⟩
  · intro t ht
    exact lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) (hs t ht).2.2.1
  · have h1 := hμ (fun _ => 1) continuous_const 1 (fun _ => by norm_num)
    simpa only [one_mul,Item50Mass.square] using h1

#print axioms lapConstant_pos
#print axioms core_lap_exact
#print axioms Along.rate
#print axioms TwoNorm.measured
end HBL.V7.Item50
end

/-! Exact coefficient of the singular L² Laplacian. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace HBL.V7.Item50
open HBL.Modulation.Monopole

def frac11 (k : ℕ) (x : ℝ) : ℝ := x/(1+x^2)^k

def primitive11 (x : ℝ) : ℝ :=
  9 * ((5/128)*Real.arctan x + (5/128)*frac11 1 x + (5/192)*frac11 2 x +
    (1/48)*frac11 3 x - (1/8)*frac11 4 x)

theorem frac11_zero (k : ℕ) (hk : 1 ≤ k) : Tendsto (frac11 k) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero (𝕜 := ℝ))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold frac11
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold frac11
    rw [← one_div, div_le_div_iff₀ (by positivity) hx, one_mul, ← sq]
    have ha : (1:ℝ) ≤ 1+x^2 := le_add_of_nonneg_right (sq_nonneg x)
    have hb := pow_le_pow_right₀ ha hk
    rw [pow_one] at hb
    exact (le_add_of_nonneg_left zero_le_one).trans hb
#print axioms frac11_zero

set_option maxHeartbeats 1200000 in
theorem primitive11_deriv (x : ℝ) :
    HasDerivAt primitive11 (x^2 * (9/(1+x^2)^5)) x := by
  have hp : 1+x^2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun r : ℝ => 1+r^2) (2*x) x := by
    convert ((hasDerivAt_id' x).pow 2).const_add 1 using 1
    norm_num
  have hf (k : ℕ) : HasDerivAt (frac11 k)
      ((1*(1+x^2)^k-x*(k*(1+x^2)^(k-1)*(2*x)))/((1+x^2)^k)^2) x :=
    (hasDerivAt_id' x).div (hd.pow k) (pow_ne_zero k hp)
  have h1 := ((Real.hasDerivAt_arctan x).const_mul (5/128)).add ((hf 1).const_mul (5/128))
  have h2 := (h1.add ((hf 2).const_mul (5/192))).add ((hf 3).const_mul (1/48))
  have h3 := (h2.sub ((hf 4).const_mul (1/8))).const_mul 9
  convert h3 using 1 <;> first | rfl | norm_num
  field_simp
  ring
#print axioms primitive11_deriv

theorem primitive11_top : Tendsto primitive11 atTop (𝓝 (45*Real.pi/256)) := by
  have h := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have h1 := (h.const_mul (5/128)).add ((frac11_zero 1 le_rfl).const_mul (5/128))
  have h2 := (h1.add ((frac11_zero 2 (by decide)).const_mul (5/192))).add
    ((frac11_zero 3 (by decide)).const_mul (1/48))
  have h3 := (h2.sub ((frac11_zero 4 (by decide)).const_mul (1/8))).const_mul 9
  convert h3 using 2 <;> first | rfl | ring
#print axioms primitive11_top

theorem radial_lap_integral :
    (∫ r in Ioi (0:ℝ), r^2 * (9/(1+r^2)^5)) = 45*Real.pi/256 := by
  have hd (r : ℝ) (_ : r ∈ Ici (0:ℝ)) :
      HasDerivAt primitive11 (r^2 * (9/(1+r^2)^5)) r := primitive11_deriv r
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun r _ => by positivity) primitive11_top]
  simp [primitive11,frac11]
#print axioms radial_lap_integral

theorem lapConstant_sq : lapConstant^2 = 45*Real.pi^2/64 := by
  unfold lapConstant
  rw [← lap_square]
  calc
    _ = ∫ x : Item14.X, 9/(1+‖x‖^2)^5 := by
      apply integral_congr_ae
      filter_upwards [ground_lap_mem.coeFn_toLp] with x hx
      change _ = Laplacian.laplacian Item14.ground x at hx
      have h := eq_neg_of_add_eq_zero_left (Item14.ground_stationary_all x)
      rw [Item14.ground_hartree_all] at h
      rw [hx,h,norm_neg,norm_mul,Complex.norm_ofNat,norm_pow,Item14.ground_norm,
        mul_pow,← pow_mul,show (5:ℕ)*2 = 2*5 by decide,pow_mul,bubble_sq,inv_pow]
      ring
    _ = _ := by
      rw [AtOrigin.polar_eq (fun r => 9/(1+r^2)^5),radial_lap_integral]
      unfold AtOrigin.polar
      rw [physicalRadial3_volume_unitBall_real]
      ring
#print axioms lapConstant_sq

theorem lapConstant_exact : lapConstant = 3*Real.sqrt 5*Real.pi/8 := by
  have hh : (3*Real.sqrt 5*Real.pi/8)^2 = 45*Real.pi^2/64 := by
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    ring
  exact (sq_eq_sq₀ lapConstant_pos.le (by positivity)).mp (lapConstant_sq.trans hh.symm)
#print axioms lapConstant_exact
end HBL.V7.Item50
end

/-! A physical splice with estimates on its total residual implies
a solution with a measured blow-up rate. All conditions precede the
unknown correction. The construction of such splices is separate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.V7.Item50.Patch
open Item46 Item49 Item50PDE AtOrigin Item35
open Item50Energy (H)
variable {E D P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ν γ ε δ : ℝ}

structure Data (A : Item41.Factors E D P P) (B : Item41.Spatial E D P) (ν γ δ : ℝ) where
  m : ℝ
  μ : ℝ
  e : ℝ
  C : ℝ
  b : ℝ
  L : ℝ
  d : ℝ → ℝ
  V : ℝ → E
  R : ℝ → E
  U : ℝ → Op E
  a : ℝ → Item14.X → ℝ
  i : Item14.Flow
  o : Item14.Flow
  w : ℝ → ℂ
  g : H
  h : H2
  err : Item47.Field
  join : Joins ν γ a i o (path B V)
  terminal : TerminalData w g h
  size : cost * xNorm w < δ
  decay : Item47.Decays err
  trace : ∀ᶠ s : ℝ in atTop, ∀ y : Item14.X, y ≠ 0 →
    blend a i o (instant ν s) y = Core 0 ν γ (instant ν s) y + w ‖y‖ + err s ‖y‖
  error : ∀ᶠ s in atTop, B.field (R s) = pulled ν γ a i o s
  weight_ge : 1 ≤ m
  hL : 0 ≤ L
  hb : 0 ≤ b
  gap : 4*C*b ≤ m-μ
  tail : Tendsto (fun S : ℝ => S^(1-m)*d S) atTop (𝓝 0)
  bound : ∀ᶠ S in atTop, 0 ≤ d S ∧ Bound S m R (d S)
  sp : ∀ y : E, ContDiff ℝ 2 (B.field y)
  base : ∀ᶠ s in atTop, Regular (path B V) s
  flow : ∀ A₀ : ℝ, ∃ S ≥ A₀, ∃ F : Split E S m μ e C, FlowCont F ∧
      ContinuousOn U (Ici S) ∧ (∀ s ≥ S, ∀ y, s*‖U s y‖ ≤ b*‖y‖) ∧
      (∀ s ≥ S, ‖V s‖ ≤ L) ∧ ContinuousOn V (Ici S) ∧ ContinuousOn R (Ici S) ∧
      Generator ν γ B A F U V

omit [CompleteSpace E] in
theorem Data.classical {A : Item41.Factors E D P P} {B : Item41.Spatial E D P}
    (hν : 1 < ν) (p : Data A B ν γ δ) :
    ∀ᶠ S in atTop, ClassicalData ν γ B p.V p.R S := by
  have h := (p.base.and p.error).and (p.join.identify hν)
  obtain ⟨S,hS⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop S] with r hr
  refine ⟨p.sp,fun s hs => (hS s (by linarith)).1.1,?_⟩
  intro s hs y
  obtain ⟨⟨hx,he⟩,hg⟩ := hS s (by linarith)
  exact (congrFun he y).trans (hg hx y)

theorem from_total (A : Item41.Factors E D P P) (B : Item41.Spatial E D P)
    (hν : 1 < ν) (hA : B.Realizes A)
    (Wg : E →L[ℝ] H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (B.field a) (W₂ a))
    {Q : Item14.Field → H → Prop} (hd : EnergyDomain B Q) (hRad : Radius Q ε δ)
    (p : Data A B ν γ δ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀,
      MeasuredRate T ν γ ε δ p.w p.g p.h := by
  have go := correct_tail A B hA hν p.hL p.weight_ge p.hb p.gap p.tail p.U p.V p.R γ p.e
  obtain ⟨start,hstart⟩ := eventually_atTop.mp ((go.and p.bound).and (p.classical hν))
  obtain ⟨S,hS,F,c,hu,hp,hv,vc,rc,gen⟩ := p.flow start
  obtain ⟨⟨⟨h1,run⟩,hs,hR⟩,bg⟩ := hstart S hS
  obtain ⟨x,_,hf,_,heq⟩ := run F c hu hp hv hs hR vc rc gen bg
  have ht := (radial_pair p.terminal.pair p.terminal.finite (fun _ _ => rfl)).trans_lt p.size
  obtain ⟨b,hb,hclock⟩ := Item47.whole_interval hν (S+1)
  let a := b/2
  have ha : a ∈ Ioo 0 b := ⟨half_pos hb,half_lt_self hb⟩
  obtain ⟨U₀,B₀,Z₀,C₀,hpath⟩ := corrected_limits ha.1 hν p.weight_ge h1
    (hclock a ha) hf (heq a (hclock a ha)) Wg hw W₂ hw₂ p.terminal
    (p.join.trace hν p.trace) p.decay
  obtain ⟨T₀,hT₀,hTa,hgo⟩ := shorten (v := corrected B p.V (Paths.ev S p.m) x) ha.1 hpath ht
  refine ⟨T₀,hT₀,?_⟩
  intro T hT
  have ht' : T ∈ Ioo 0 b := ⟨hT.1,hT.2.trans (hTa.trans_lt ha.2)⟩
  obtain ⟨ha',hs'⟩ := hgo T hT
  exact (close_at_time hT.1 hν p.terminal hd hRad (heq T (hclock T ht')) ha' hs').measured hT.1 hν

theorem splice_criterion
    (A : Item41.Factors E D P P) (B : Item41.Spatial E D P)
    (hν : 1 < ν) (hA : B.Realizes A)
    (Wg : E →L[ℝ] H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (B.field a) (W₂ a))
    {Q : Item14.Field → H → Prop} {K : ℝ}
    (hd : EnergyDomain B Q) (hls : Item50Potential.HLS Q K)
    (family : ∀ᶠ d : ℝ in 𝓝[>] 0, Nonempty (Data A B ν γ d)) :
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ∈ Ioo 0 d₀,
      ∃ (w : ℝ → ℂ) (g : H) (h : H2) (T₀ : ℝ), 0 < T₀ ∧
        ∀ T ∈ Ioo 0 T₀, MeasuredRate T ν γ ε d w g h := by
  intro ε hε
  obtain ⟨δ,hδ,hRad⟩ := radius_exists hls hε
  obtain ⟨a,ha,hfam⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp family
  refine ⟨min a δ,lt_min ha hδ,?_⟩
  intro d hd'
  have hds := hd'.2.trans_le (min_le_right _ _)
  obtain ⟨p⟩ := hfam (show d ∈ Ioo 0 a from ⟨hd'.1,hd'.2.trans_le (min_le_left _ _)⟩)
  have rd : Radius Q ε d := by
    intro z hz k θ hk' u z₁ z₂ h₁ h₂ h₃ h₄ h₅
    exact hRad z hz k θ hk' u z₁ z₂ h₁ h₂ h₃ h₄ (h₅.trans hds.le)
  exact ⟨p.w,p.g,p.h,from_total A B hν hA Wg hw W₂ hw₂ hd rd p⟩

#print axioms Data.classical
#print axioms from_total
#print axioms splice_criterion
end HBL.V7.Item50.Patch
end

/-! Maximality for continuation of the actual path, without IVP uniqueness. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item50Energy (H X)
open Item50Terminal AtOrigin Item35 Item50PDE
variable {ν γ T ε δ : ℝ} {w : ℝ → ℂ} {g : H} {h : H2}

def lapLifetimes (u : Item14.Flow) (T : ℝ) : Set ℝ :=
  {L | 0 < L ∧ ∃ v : Item14.Flow, equation L v ∧ EqOn v u (Ico 0 (min T L)) ∧
    ∀ r ∈ Ico 0 L, ∃ M : ℝ, ∀ t ∈ Icc 0 r, ∃ z : H2, Lap (v t) z ∧ ‖z‖ ≤ M}

theorem LapRate.maximal {u : Item14.Flow} {Z : ℝ → H2} (hT : 0 < T) (hν : 1 < ν)
    (he : equation T u) (hZ : ∀ t ∈ Ico 0 T, Lap (u t) (Z t))
    (hz : LapRate T ν δ Z) : IsGreatest (lapLifetimes u T) T := by
  constructor
  · refine ⟨hT,u,he,fun _ _ => rfl,?_⟩
    intro r hr
    refine ⟨freq T ν r * lapConstant + δ,?_⟩
    intro t ht
    have ht' : t ∈ Ico 0 T := ⟨ht.1,ht.2.trans_lt hr.2⟩
    refine ⟨Z t,hZ t ht',?_⟩
    have hf : freq T ν t ≤ freq T ν r := by
      rw [(scale_formula hν ht'.2).2,(scale_formula hν hr.2).2]
      rw [← one_div,← one_div (lengthScale T ν r)]
      exact one_div_le_one_div_of_le (scale_formula hν hr.2).1
        (Real.rpow_le_rpow (sub_pos.mpr hr.2).le (sub_le_sub_left ht.2 T) (by linarith))
    have hi := (abs_lt.mp (hz.2.1 t ht')).2
    linarith [mul_le_mul_of_nonneg_right hf hz.1.le]
  · rintro L ⟨_,v,_,hv,hb⟩
    by_contra! hL
    obtain ⟨M,hM⟩ := hb T ⟨hT.le,hL⟩
    have ht : ∀ᶠ t : ℝ in 𝓝[<] T, t ∈ Ico 0 T :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hT) (fun _ h0 => ⟨h0.1.le,h0.2⟩)
    obtain ⟨t,ht',htM⟩ := (ht.and (hz.2.2.2.eventually (eventually_gt_atTop M))).exists
    obtain ⟨z,hz',hle⟩ := hM t ⟨ht'.1,ht'.2.le⟩
    rw [hv (show t ∈ Ico 0 (min T L) by rwa [min_eq_left hL.le])] at hz'
    have heq : z = Z t := by
      apply Lp.ext
      filter_upwards [hz',hZ t ht'] with y hy hy' using hy.trans hy'.symm
    rw [heq] at hle
    exact htM.not_ge hle

def SharpPath (T ν γ ε δ : ℝ) (w : ℝ → ℂ) (g : H) (h : H2) : Prop :=
  TerminalData w g h ∧
  ∃ (u : Item14.Flow) (U B : ℝ → H) (Z C : ℝ → H2) (W : H),
    Gradient Item50Bubble.ground W ∧ W ≠ 0 ∧ equation T u ∧
    Along T ν γ u g h U B Z C ∧
    (∀ t ∈ Ico 0 T, Radial (u t) ∧
      Pair (u t - Core T ν γ t) (U t-B t) (Z t-C t) ∧
      ‖U t - B t‖ + ‖Z t - C t‖ < δ ∧ ‖U t‖ ≤ ‖W‖ + δ ∧
      |Item50Potential.energy (u t) (U t) - Item50Potential.energy Item50Bubble.ground W| < ε) ∧
    IsGreatest (lapLifetimes u T) T ∧ LapRate T ν δ Z ∧
    Tendsto (fun t => (T-t)^(1/2+ν)*‖Z t‖) (𝓝[<] T) (𝓝 (3*Real.sqrt 5*Real.pi/8)) ∧
    Tendsto (fun t => ‖U t‖^2) (𝓝[<] T) (𝓝 (‖W‖^2 + ‖g‖^2)) ∧
    (∀ v : H, ¬ Tendsto U (𝓝[<] T) (𝓝 v)) ∧
    (∀ L : ℝ, T ≤ L → ContinuousOn U (Ico 0 L) → L = T) ∧
    ∀ φ : X → ℝ, Continuous φ → ∀ K : ℝ, (∀ y, |φ y| ≤ K) →
      Tendsto (fun t => ∫ y, φ y * ‖U t y‖^2) (𝓝[<] T)
        (𝓝 (φ 0 * ‖W‖^2 + ∫ y, φ y * ‖g y‖^2))


theorem MeasuredRate.sharp (hT : 0 < T) (hν : 1 < ν)
    (z : MeasuredRate T ν γ ε δ w g h) : SharpPath T ν γ ε δ w g h := by
  obtain ⟨hw,u,U,B,Z,C,W,hg,hn,he,ha,hs,hz,hl,hx,hm,hμ⟩ := z
  refine ⟨hw,u,U,B,Z,C,W,hg,hn,he,ha,hs,
    hz.maximal hT hν he (fun t ht => (ha.actual t ht).snd),hz,?_,hl,hx,hm,hμ⟩
  rw [← lapConstant_exact]
  exact hz.2.2.1

variable {E D P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem sufficient_data_main (Ω : Type*) [MeasurableSpace Ω]
    (A : Item41.Factors E D P P) (B : Item41.Spatial E D P)
    (hν : 1 < ν) (hA : B.Realizes A)
    (Wg : E →L[ℝ] H) (hw : ∀ a : E, Gradient (B.field a) (Wg a))
    (W₂ : E →L[ℝ] H2) (hw₂ : ∀ a : E, Lap (B.field a) (W₂ a))
    {Q : Item14.Field → H → Prop} {K : ℝ}
    (hd : EnergyDomain B Q) (hls : Item50Potential.HLS Q K)
    (family : (∀ᶠ d : ℝ in 𝓝[>] 0, Nonempty (ProfileData Ω A B ν γ d)) ∨
      (∀ᶠ d : ℝ in 𝓝[>] 0, Nonempty (Patch.Data A B ν γ d))) :
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ∈ Ioo 0 d₀,
      ∃ (w : ℝ → ℂ) (g : H) (h : H2) (T₀ : ℝ), 0 < T₀ ∧
        ∀ T ∈ Ioo 0 T₀, SharpPath T ν γ ε d w g h := by
  intro ε hε
  rcases family with hp|hp
  · obtain ⟨r,hr,h1⟩ := quantitative_criterion Ω A B hν hA Wg hw W₂ hw₂ hd hls hp ε hε
    refine ⟨r,hr,?_⟩
    intro d hδ
    obtain ⟨w,g,h,t,ht,h2⟩ := h1 d hδ
    exact ⟨w,g,h,t,ht,fun T hT => ((h2 T hT).measured hT.1 hν).sharp hT.1 hν⟩
  obtain ⟨r,hr,h1⟩ := Patch.splice_criterion A B hν hA Wg hw W₂ hw₂ hd hls hp ε hε
  refine ⟨r,hr,?_⟩
  intro d hδ
  obtain ⟨w,g,h,t,ht,h2⟩ := h1 d hδ
  exact ⟨w,g,h,t,ht,fun T hT => (h2 T hT).sharp hT.1 hν⟩

#print axioms LapRate.maximal
#print axioms MeasuredRate.sharp
#print axioms sufficient_data_main
end HBL.V7.Item50
end
