module
public import HBL.V7.Original44Recursion
public import HBL.V7.Original41Spatial
public import HBL.V7.Original47Clock
import all HBL.V7.Original35Corrected

/-! Connection of the grouped residual to the same physical Hartree
nonlinearity and the pulled radial estimates. No estimates are assumed
on the full residual after its coefficients are solved. -/
@[expose] public section
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology ComplexConjugate
namespace HBL.V7.Item44

def liftRow (g : Row) (x : Item41.X) := g ‖x‖

def Riesz (e : Item41.X) (f : Row) (r : ℝ) : ℂ :=
  (Item41.hartreeKappa *
    ∫ y : Item41.X, Item41.physicalHartreeKernel (y - r • e) * (f ‖y‖).re : ℝ)

theorem seven_physical (g : Row) {e : Item41.X} (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    seven (Riesz e) (fun _ => g) r = Item41.hartree (liftRow g) (r • e) := by
  have h (z : ℂ) : z * conj z = (‖z‖^2:ℝ) := by
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' z
  have h4 (z : ℂ) : (z * conj z * z * conj z).re = ‖z‖^4 := by
    rw [mul_assoc (z*conj z),h,← Complex.ofReal_mul,Complex.ofReal_re]
    ring
  have hn : ‖r • e‖ = r := by
    rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  simp only [seven,Riesz,Item41.hartree,Item41.densityRow,liftRow,h4,hn]
  rw [h,mul_assoc]

open Item45 Original38 Item40

def time (ν T s : ℝ) := T - (2*ν*s)^(-(1:ℝ)/(2*ν))

theorem time_clock {ν s : ℝ} (hν : 1 < ν) (hs : 0 < s) (T : ℝ) :
    time ν T s < T ∧ Item47.clock T ν (time ν T s) = s := by
  have hv : 0 < 2*ν := by linarith
  have hp : 0 < 2*ν*s := mul_pos hv hs
  refine ⟨sub_lt_self _ (Real.rpow_pos_of_pos hp _),?_⟩
  rw [Item47.clock,time,sub_sub_cancel,← Real.rpow_mul hp.le,
    show -(1:ℝ)/(2*ν)*(-2*ν) = 1 by field_simp, Real.rpow_one,
    mul_div_cancel_left₀ _ hv.ne']

def physicalOp (e : Item41.X) (z : Field) (t r : ℝ) : ℂ :=
  I * deriv (fun v => z v r) t + deriv (deriv (z t)) r + 2/(r:ℂ)*deriv (z t) r +
    Item41.hartree (liftRow (z t)) (r • e)

def pull (ν T : ℝ) (f : Field) (s R : ℝ) :=
  ((lengthScale ν s ^ ((5:ℝ)/2) : ℝ) : ℂ) * f (time ν T s) (lengthScale ν s * R)

namespace System
variable {S : Finset Slot} (P : System S)

def profile (f : Field) (u : Table) (T t r : ℝ) :=
  f t r + ∑ x ∈ S, x.wave (u x) P.γ T t r

/-- Any local family of admissible symbol classes can be propagated
one solved row at a time. -/
theorem propagate {u : Table} (hu : P.Complete u)
    (G : Slot → Row → Prop)
    (step : ∀ x ∈ S, ∀ v : Table, (∀ y ∈ S, y.rank < x.rank → G y (v y)) →
      P.solved v x → G x (v x)) :
    ∀ x ∈ S, G x (u x) := by
  classical
  intro x hx
  by_contra hbad
  let t := S.filter fun y => ¬ G y (u y)
  have ht : t.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,hbad⟩⟩
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image t Slot.rank ht
  obtain ⟨hy',hn⟩ := Finset.mem_filter.mp hy
  apply hn
  refine step y hy' u ?_ (hu.2 y hy')
  intro z hz hlt
  by_contra he
  exact hlt.not_ge (hmin z (Finset.mem_filter.mpr ⟨hz,he⟩))

/-- Low coefficients are present before elimination. A realization of
the expansion and estimates on the unassembled tail are still required. -/
theorem transfer (h : P.valid) {ν A B : ℝ} (hν : 1 < ν) (hA : 0 ≤ A)
    (ht : A ≤ B+2*exponent ν) (T : ℝ) (e : Item41.X) (f : Field)
    (G : Slot → Row → Prop)
    (step : ∀ x ∈ S, ∀ v : Table, (∀ y ∈ S, y.rank < x.rank → G y (v y)) →
      P.solved v x → G x (v x))
    (expansion : ∀ u : Table, (∀ x ∉ S, u x = 0) → (∀ x ∈ S, G x (u x)) →
      ∃ E : Shape, Rows (B+5/2*exponent ν) (exponent ν) E ∧
      ∀ s r : ℝ, 0 < s → 0 < r →
        physicalOp e (P.profile f u T) (time ν T s) r =
        P.lowPart u T (time ν T s) r + Item46.physical ν B E s r) :
    ∃ u, P.Complete u ∧ errorBound (pull ν T (physicalOp e (P.profile f u T))) A := by
  obtain ⟨_,u,hu,_,hc⟩ := P.original44_corrected h
  obtain ⟨E,hE,he⟩ := expansion u hu.1 (P.propagate hu G step)
  refine ⟨u,hu,both ?_⟩
  apply Item33.controlled_transfer (Item46.residual hν hA ht hE).1
  intro s hs r hr
  filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with t ht'
  have hp : 0 < lengthScale ν t * r :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos (by linarith : 0 < 2*ν) ht') _) hr
  rw [pull,he t _ ht' hp,hc _ _ _ hp,zero_add,Item46.pulled]

#print axioms HBL.V7.Item44.seven_physical
#print axioms HBL.V7.Item44.time_clock
#print axioms propagate
#print axioms transfer

end System
end HBL.V7.Item44
