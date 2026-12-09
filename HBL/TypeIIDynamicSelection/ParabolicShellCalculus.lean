import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace HBL.TypeIIDynamicSelection.ParabolicShellCalculus
abbrev Box := ℝ × ℝ × ℝ

def a (s : ℝ) := (Real.sqrt s)⁻¹
def m (s : ℝ) := Real.log s/s
def coords (s r : ℝ) : Box := (a s,m s,a s*r)
def ex : Box := (0,0,1)
def drift (p : Box) : Box := (-p.1/2,p.1^2-p.2.1,-p.2.2/2)
def dx (V : Box → ℂ) (p : Box) := fderiv ℝ V p ex
def lift (V : Box → ℂ) (s r : ℝ) : ℂ := a s*V (coords s r)

/-- A globally positive smooth radial coordinate equal to x on the shell. -/
def X (x : ℝ) := 1+(x-1)*Real.smoothTransition (2*x)

theorem X_pos (x : ℝ) : 0<X x := by
  by_cases hx : x≤0
  · rw [X,Real.smoothTransition.zero_of_nonpos (by linarith : 2*x≤0)]
    norm_num
  by_cases hx1 : 1≤x
  · unfold X
    have h := mul_nonneg (sub_nonneg.mpr hx1) (Real.smoothTransition.nonneg (2*x))
    linarith
  · have h := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (2*x))
        (show 0≤1-x by linarith)
    unfold X
    linarith

theorem X_shell {x : ℝ} (hx : 1/2≤x) : X x=x := by
  rw [X,Real.smoothTransition.one_of_one_le (by linarith : 1≤2*x)]
  ring

theorem smooth_X : ContDiff ℝ ∞ X := by
  have h := Real.smoothTransition.contDiff (n:=(⊤:ℕ∞))
  unfold X
  fun_prop

theorem a_sq {s : ℝ} (hs : 0<s) : a s^2=1/s := by
  rw [a,inv_pow,Real.sq_sqrt hs.le,one_div]

private theorem a_jet {s : ℝ} (hs : 0<s) : HasDerivAt a (-(a s)^3/2) s := by
  have h := ((hasDerivAt_id' s).sqrt hs.ne').inv (Real.sqrt_pos.mpr hs).ne'
  apply h.congr_deriv
  dsimp [a]
  ring

private theorem m_jet {s : ℝ} (hs : 0<s) :
    HasDerivAt m ((a s)^2*((a s)^2-m s)) s := by
  apply ((Real.hasDerivAt_log hs.ne').div (hasDerivAt_id' s) hs.ne').congr_deriv
  rw [a_sq hs]
  dsimp [m]
  field_simp

private theorem coords_time {s : ℝ} (hs : 0<s) (r : ℝ) :
    HasDerivAt (fun t => coords t r) ((a s)^2 • drift (coords s r)) s := by
  apply ((a_jet hs).prodMk ((m_jet hs).prodMk ((a_jet hs).mul_const r))).congr_deriv
  ext <;> dsimp [drift,coords] <;> ring

private theorem coords_space (s r : ℝ) :
    HasDerivAt (coords s) (a s • ex) r := by
  apply ((hasDerivAt_const r (a s)).prodMk
    ((hasDerivAt_const r (m s)).prodMk ((hasDerivAt_id' r).const_mul (a s)))).congr_deriv
  ext <;> simp [ex]

theorem smooth_dx {V : Box → ℂ} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (dx V) := by
  exact (hV.fderiv_right (m:=(⊤:ℕ∞)) (by simp)).clm_apply contDiff_const

private theorem scal_space (V : Box → ℂ) (hv : ContDiff ℝ ∞ V) (s r : ℝ) :
    HasDerivAt (fun y => V (coords s y)) (a s * dx V (coords s r)) r := by
  apply ((hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    (coords_space s r)).congr_deriv
  rw [map_smul]
  rfl

theorem model_space (V : Box → ℂ) (hv : ContDiff ℝ ∞ V) (s r : ℝ) :
    HasDerivAt (lift V s) ((a s:ℂ)^2 * dx V (coords s r)) r := by
  apply ((scal_space V hv s r).const_mul (a s:ℂ)).congr_deriv
  ring

theorem model_space_two (V : Box → ℂ) (hv : ContDiff ℝ ∞ V) (s r : ℝ) :
    deriv (deriv (lift V s)) r=(a s:ℂ)^3*dx (dx V) (coords s r) := by
  have he : deriv (lift V s) = fun y => (a s:ℂ)^2 * dx V (coords s y) :=
    funext fun y => (model_space V hv s y).deriv
  rw [he,((scal_space (dx V) (smooth_dx hv) s r).const_mul ((a s:ℂ)^2)).deriv]
  ring

theorem model_time (V : Box → ℂ) (hv : ContDiff ℝ ∞ V) {s : ℝ} (hs : 0<s) (r : ℝ) :
    deriv (fun t => lift V t r) s =
      (a s:ℂ)^3*(-V (coords s r)/2 + fderiv ℝ V (coords s r) (drift (coords s r))) := by
  have ht := (hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (coords_time hs r)
  have hf := (a_jet hs).ofReal_comp.mul ht
  rw [show deriv (fun t => lift V t r) s = _ from hf.deriv,map_smul]
  simp only [Complex.real_smul,Function.comp_apply]
  push_cast
  ring

/-- Local radial operator of a phase times W. Its potential is the true
ground-state Hartree potential times the squared ground-state amplitude. -/
def op (v : ℝ → ℝ → ℂ) (s r : ℝ) : ℂ :=
  Complex.I*deriv (fun t => v t r) s+deriv (deriv (v s)) r+
    (2/(r:ℂ))*deriv (v s) r+(3/(1+(r:ℂ)^2)^2)*v s r+
    Complex.I*((2/3)/(s:ℂ))*(v s r/2+(r:ℂ)*deriv (v s) r)

def model (V : Box → ℂ) (p : Box) : ℂ :=
  Complex.I*(-V p/2+fderiv ℝ V p (drift p))+dx (dx V) p+
    ((2/X p.2.2:ℝ):ℂ)*dx V p+
    ((3*p.1^2/(p.1^2+(X p.2.2)^2)^2:ℝ):ℂ)*V p+
    Complex.I*(2/3)*(V p/2+(p.2.2:ℂ)*dx V p)

private theorem smooth_model {V : Box → ℂ} (hv : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (model V) := by
  have h1 := smooth_dx hv
  have h2 := smooth_dx h1
  have hf := hv.fderiv_right (m:=(⊤:ℕ∞)) (by simp)
  have hd : ContDiff ℝ ∞ drift := by unfold drift; fun_prop
  have hj : ContDiff ℝ ∞ (fun p => fderiv ℝ V p (drift p)) := hf.clm_apply hd
  have hx := smooth_X
  have hrad : ContDiff ℝ ∞ (fun p : Box => X p.2.2) := hx.comp (contDiff_snd.comp contDiff_snd)
  have hr : ContDiff ℝ ∞ (fun p : Box => 2/X p.2.2) :=
    contDiff_const.div hrad (fun p => (X_pos _).ne')
  have hc : ContDiff ℝ ∞ (fun p : Box => 3*p.1^2/(p.1^2+(X p.2.2)^2)^2) :=
    (contDiff_const.mul (contDiff_fst.pow 2)).div (((contDiff_fst.pow 2).add (hrad.pow 2)).pow 2)
      (fun p => pow_ne_zero 2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (X_pos _))).ne')
  have cx : ContDiff ℝ ∞ (fun p : Box => (p.2.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact (((((hv.neg.div_const 2).add hj).const_mul Complex.I).add h2).add
    ((Complex.ofRealCLM.contDiff.comp hr).mul h1)).add
      ((Complex.ofRealCLM.contDiff.comp hc).mul hv) |>.add
        (((hv.div_const 2).add (cx.mul h1)).const_mul (Complex.I*(2/3)))

theorem op_equality (V : Box → ℂ) (hv : ContDiff ℝ ∞ V) {s r : ℝ} (hs : 0<s)
    (hx : 1/2≤a s*r) :
    op (lift V) s r=(a s:ℂ)^3*model V (coords s r) := by
  rw [op,model_time V hv hs,model_space_two V hv,(model_space V hv s r).deriv]
  simp only [model,lift,coords,X_shell hx,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  have ap : 0<a s := by dsimp [a]; positivity
  have rp : 0<r := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos ap.le h]
  have hz : ((a s:ℂ)^2)*s=1 := by
    exact_mod_cast (show a s^2*s=1 by rw [a_sq hs]; field_simp)
  have an : (a s:ℂ)≠0 := by exact_mod_cast ap.ne'
  have rn : (r:ℂ)≠0 := by exact_mod_cast rp.ne'
  have sn : (s:ℂ)≠0 := by exact_mod_cast hs.ne'
  have dn : 1+(r:ℂ)^2≠0 := by exact_mod_cast (show 1+r^2≠0 by positivity)
  have hden : (a s:ℂ)^2+((a s:ℂ)*r)^2=(a s:ℂ)^2*(1+(r:ℂ)^2) := by ring
  rw [hden]
  have invs : (s:ℂ)⁻¹=(a s:ℂ)^2 := by calc
    _ = (s:ℂ)⁻¹*((a s:ℂ)^2*s) := by rw [hz,mul_one]
    _ = _ := by field_simp
  simp only [div_eq_mul_inv,invs,mul_inv_rev]
  field_simp

theorem uniform_gradient (V : Box → ℂ) (hv : ContDiff ℝ ∞ V) :
    ∃ C : ℝ, 0≤C ∧ ∀ {s r : ℝ}, 1≤s → 1≤a s*r → a s*r≤2 →
      ‖deriv (op (lift V) s) r‖≤C*(a s)^4 := by
  let S := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (1:ℝ) 2)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hg := smooth_model hv
  obtain ⟨C,bd⟩ := hS.exists_bound_of_continuousOn (smooth_dx hg).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _,?_⟩
  intro s r hs hlo hhi
  have sp := zero_lt_one.trans_le hs
  have ap : 0<a s := by dsimp [a]; positivity
  have asmall : a s≤1 := by
    change (Real.sqrt s)⁻¹≤1
    exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hs)
  have hm : m s∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Real.log_nonneg hs) sp.le,(div_le_one sp).2 (by linarith [Real.log_le_sub_one_of_pos sp])⟩
  have mem : coords s r∈S := ⟨⟨ap.le,asmall⟩,hm,⟨hlo,hhi⟩⟩
  have n : ∀ᶠ y in 𝓝 r, 1/2<a s*y :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds (by linarith : (1/2:ℝ)<a s*r))
  have eq : op (lift V) s =ᶠ[𝓝 r] fun y => (a s:ℂ)^3*model V (coords s y) := by
    filter_upwards [n] with y hy using op_equality V hv sp hy.le
  rw [eq.deriv_eq,((scal_space (model V) hg s r).const_mul ((a s:ℂ)^3)).deriv]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap]
  have hb := (bd (coords s r) mem).trans (le_max_left C 0)
  calc _ = (a s)^4*‖dx (model V) (coords s r)‖ := by ring
       _ ≤ _ := by rw [mul_comm (max C 0)]; gcongr

#print axioms op_equality
#print axioms uniform_gradient
end HBL.TypeIIDynamicSelection.ParabolicShellCalculus
