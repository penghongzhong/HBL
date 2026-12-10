module
public import HBL.V7.Original41ClosedGraph
public import HBL.V7.Original41Weight
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
The data below assert only membership for pointwise operations and the
actual inverse-square integral. They do not supply their operator norms,
their linearity or any differentiability hypothesis. For the application,
the three spaces are the field space, the real square-density space and
the real potential space, respectively. Instantiating the qualitative
closure assumptions in these concrete homogeneous spaces remains separate.
-/
@[expose] public section
noncomputable section
open MeasureTheory
namespace HBL.V7.Item41
abbrev X := EuclideanSpace ℝ (Fin 3)
def hartreeKappa : ℝ := 3 / Real.pi ^ 2
def physicalHartreeKernel (x : X) : ℝ := (‖x‖ ^ 2)⁻¹
abbrev Field := X → ℂ
def densityRow (v : Field) (x y : X) : ℝ :=
  physicalHartreeKernel (y-x) * ‖v y‖ ^ 4
def hartree (v : Field) (x : X) : ℂ :=
  ((hartreeKappa * ∫ y : X, densityRow v x y : ℝ) : ℂ) *
    (‖v x‖ ^ 2 : ℝ) * v x

def dotR (z w : ℂ) := z.re*w.re+z.im*w.im

def dotCLM (z : ℂ) : ℂ →L[ℝ] ℝ :=
  z.re • Complex.reCLM + z.im • Complex.imCLM

def integralRow (d : X → ℝ) (e : X → ℝ) (x y : X) :=
  physicalHartreeKernel (y-x)*d y*e y

structure Spatial (E D P : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  e : X → E →L[ℝ] ℂ
  d : X → D →L[ℝ] ℝ
  p : X → P →L[ℝ] ℝ
  sepE : ∀ a b, (∀ x, e x a = e x b) → a = b
  sepD : ∀ a b, (∀ x, d x a = d x b) → a = b
  sepP : ∀ a b, (∀ x, p x a = p x b) → a = b
  pair : ∀ u v, ∃ f, ∀ x, d x f = dotR (e x u) (e x v)
  cube : ∀ f v, ∃ w, ∀ x, e x w = d x f • e x v
  act : ∀ a v, ∃ w, ∀ x, e x w = p x a • e x v
  rows : ∀ f g x, Integrable (integralRow (fun y => d y f) (fun y => d y g) x)
  pot : ∀ f g, ∃ a, ∀ x, p x a =
    hartreeKappa * ∫ y, integralRow (fun z => d z f) (fun z => d z g) x y

namespace Spatial
variable {E D P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] (S : Spatial E D P)

def field (v : E) : Field := fun y => S.e y v
def row (f g : D) (x : X) := integralRow (fun y => S.d y f) (fun y => S.d y g) x

structure Realizes (A : Factors E D P P) : Prop where
  pair : ∀ v w x, S.d x (A.pair v w) = dotR (S.e x v) (S.e x w)
  cube : ∀ f v x, S.e x (A.cube f v) = S.d x f • S.e x v
  act : ∀ a v x, S.e x (A.act a v) = S.p x a • S.e x v
  pot : ∀ f g x, S.p x (A.riesz (A.dens f g)) = hartreeKappa * ∫ y, S.row f g x y

variable [CompleteSpace E] [CompleteSpace D] [CompleteSpace P]

omit [CompleteSpace E] [CompleteSpace P] in
theorem row_linear (f : D) (x : X) :
    ∃ L : D →L[ℝ] ℝ, ∀ g, hartreeKappa * (∫ y, S.row f g x y) = L g := by
  let R := fun y => (physicalHartreeKernel (y-x)*S.d y f) • S.d y
  obtain ⟨l,hl⟩ := lift_integral volume R (S.rows f · x)
  exact ⟨hartreeKappa • l, fun g => congrArg (hartreeKappa * ·) (hl g)⟩

omit [CompleteSpace D] [CompleteSpace E] [CompleteSpace P] in
theorem row_symm (f g : D) (x : X) : S.row f g x = S.row g f x := by
  funext y
  exact mul_right_comm _ _ _

theorem build : ∃ A : Factors E D P P, S.Realizes A := by
  choose B hB using S.pair
  choose U hU using S.cube
  choose W hW using S.act
  choose H hH using S.pot
  obtain ⟨b,hb⟩ := lift_bilinear S.d S.sepD B
    (fun v x => ⟨(dotCLM (S.e x v)).comp (S.e x),fun w => hB v w x⟩)
    (fun w x => ⟨(dotCLM (S.e x w)).comp (S.e x),fun v => by
      rw [hB]
      change dotR (S.e x v) (S.e x w) = dotR (S.e x w) (S.e x v)
      unfold dotR
      ring⟩)
  obtain ⟨u,hu⟩ := lift_bilinear S.e S.sepE U
    (fun f x => ⟨S.d x f • S.e x,fun v => hU f v x⟩)
    (fun v x => ⟨(S.d x).smulRight (S.e x v),fun f => hU f v x⟩)
  obtain ⟨w,hw⟩ := lift_bilinear S.e S.sepE W
    (fun a x => ⟨S.p x a • S.e x,fun v => hW a v x⟩)
    (fun v x => ⟨(S.p x).smulRight (S.e x v),fun a => hW a v x⟩)
  have hr (f : D) (x : X) : ∃ L : D →L[ℝ] ℝ, ∀ g, S.p x (H f g) = L g := by
    obtain ⟨L,hL⟩ := S.row_linear f x
    exact ⟨L,fun g => (hH f g x).trans (hL g)⟩
  have hl (g : D) (x : X) : ∃ L : D →L[ℝ] ℝ, ∀ f, S.p x (H f g) = L f := by
    obtain ⟨L,hL⟩ := S.row_linear g x
    refine ⟨L,fun f => (hH f g x).trans ?_⟩
    rw [← hL,S.row_symm]
    rfl
  obtain ⟨i,hi⟩ := lift_bilinear S.p S.sepP H hr hl
  refine ⟨⟨b,i,u,ContinuousLinearMap.id ℝ P,w⟩,?_,?_,?_,?_⟩
  · exact fun v z x => by change S.d x (b v z) = _; rw [hb,hB]
  · exact fun f v x => by change S.e x (u f v) = _; rw [hu,hU]
  · exact fun a v x => by change S.e x (w a v) = _; rw [hw,hW]
  · exact fun f g x => by change S.p x (i f g) = _; rw [hi]; exact hH f g x

#print axioms row_linear
#print axioms build

section Physical
variable {E D P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Spatial E D P} {A : Factors E D P P}

theorem physical_nonlinearity (h : S.Realizes A) (v : E) :
    S.field (A.N v) = hartree (S.field v) := by
  have hs (x : X) : S.d x (A.square v) = ‖S.e x v‖ ^ 2 := by
    rw [Factors.square,h.pair,Complex.sq_norm,Complex.normSq_apply]
    rfl
  have hh (x : X) : S.row (A.square v) (A.square v) x = densityRow (S.field v) x := by
    funext y
    unfold row integralRow densityRow field
    simp only [hs]
    ring
  funext x
  change S.e x (A.N v) = _
  unfold Factors.N
  rw [h.act, Factors.quartic, h.pot, hh, Factors.cubic, h.cube, hs]
  simp only [Complex.real_smul,hartree,field,mul_assoc]

theorem derivative_agrees (h : S.Realizes A) (v q : E) (x : X) :
    HasDerivAt (fun t : ℝ => hartree (S.field (v+t • q)) x)
      (S.e x (A.linearPart v q)) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => v + t • q) q 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add v
  have ht := (S.e x).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((A.polynomial_control.diff _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath)
  simp only [zero_smul,add_zero,Factors.real_deriv] at ht
  simp_rw [← physical_nonlinearity h]
  exact ht

end Physical

theorem original41_corrected (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : Factors E D P P, S.Realizes A ∧
    (∀ v, S.field (A.N v) = hartree (S.field v)) ∧
    (∀ v, HasFDerivAt A.N (fderiv ℝ A.N v) v) ∧
    (∀ v h, fderiv ℝ A.N v h = A.linearPart v h) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ v q p : E, ‖v‖ ≤ M → ‖q‖ + ‖p‖ ≤ 1 →
      ‖A.Q v q‖ ≤ C*‖q‖^2 ∧
      ‖A.Q v q - A.Q v p‖ ≤ C*(‖q‖+‖p‖)*‖q-p‖ := by
  obtain ⟨A,h⟩ := S.build
  exact ⟨A,h,physical_nonlinearity h,A.polynomial_remainder M hM⟩

#print axioms physical_nonlinearity
#print axioms derivative_agrees
#print axioms original41_corrected

end Spatial
end HBL.V7.Item41
