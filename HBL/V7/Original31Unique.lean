module
public import HBL.V7.Original31Frame

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item31.Frame
variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ} {g z w : ℝ → D} {t : ℝ}
  (H : Frame D E T)

def IsSolution (g z : ℝ → D) : Prop :=
  z 0 = 0 ∧ ContinuousOn z (Icc 0 T) ∧
    ∀ s ∈ Ioo 0 T, HasDerivAt (fun r => H.j (z r)) (H.A s (z s) + H.j (g s)) s

structure Extension where
  W : ℝ → E →L[ℝ] E
  cont : Continuous (fun p : ℝ × E => W p.1 p.2)
  extend : ∀ s ∈ Icc 0 T, ∀ x, W s (H.j x) = H.j (H.V s x)

/-- The pullback of the difference of strong solutions has zero derivative.
The derivative of the extended inverse itself is never required. -/
theorem undo (L : Extension H) (ht : t ∈ Ioo 0 T)
    (he : HasDerivAt (fun r => H.j (z r)) (H.A t (z t)) t) :
    HasDerivAt (fun s => H.j (H.V s (z s))) 0 t := by
  let y := H.V t (z t)
  have huv : H.U t y = z t := H.uv t (Ioo_subset_Icc_self ht) _
  let v := fun s => H.j (z s) - H.j (H.U s y)
  have hv : HasDerivAt v 0 t := by
    have u := he.sub (H.evol t ht y)
    rw [huv, sub_self] at u
    exact u
  have hzero : v t = 0 := by simp [v, huv]
  have hv' : HasDerivAt (fun s => L.W s (v s)) 0 t := by
    have hz : HasDerivAt (fun s => L.W s (v t)) 0 t := by
      simp only [hzero,map_zero]
      exact hasDerivAt_const _ _
    have h := moving_apply L.cont hv hz
    rwa [map_zero,add_zero] at h
  apply (hv'.add_const (H.j y)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hs' := Ioo_subset_Icc_self hs
  simp only [v,map_sub,L.extend s hs',H.vu s hs',sub_add_cancel]

variable [CompleteSpace E]

theorem unique (L : Extension H) (hz : H.IsSolution g z) (hw : H.IsSolution g w) :
    EqOn z w (Icc 0 T) := by
  let v := fun r => z r - w r
  let u := fun r => H.j (H.V r (v r))
  have hc : ContinuousOn u (Icc 0 T) :=
    H.j.continuous.comp_continuousOn
      (H.cV.comp_continuousOn (continuousOn_id.prodMk (hz.2.1.sub hw.2.1)))
  have hd (r : ℝ) (hr : r ∈ Ioo 0 T) : HasDerivAt u 0 r := by
    apply H.undo L hr (z := v)
    have h := (hz.2.2 r hr).sub (hw.2.2 r hr)
    rw [add_sub_add_right_eq_sub] at h
    simp only [v,map_sub]
    exact h
  have hu : u 0 = 0 := by simp [u,v,hz.1,hw.1]
  intro t ht
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hderiv (r : ℝ) (hr : r ∈ Ioo 0 t) := hd r ⟨hr.1,hr.2.trans_le ht.2⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0:E)) ht.1 (hc.mono sub) hderiv intervalIntegrable_const
  have h0 : u t = 0 := by simpa [hu] using h.symm
  have h1 : H.V t (v t) = 0 := H.inj (h0.trans (map_zero H.j).symm)
  have h2 : v t = 0 := by
    have hs := H.uv t ht (v t)
    rwa [h1,map_zero,eq_comm] at hs
  exact sub_eq_zero.mp h2

#print axioms undo
#print axioms unique
end HBL.V7.Item31.Frame

