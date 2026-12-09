import HBL.TypeIIDynamicSelection.FirstMassRadius
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A transverse mass crossing persists backwards on an actual nonempty time
interval, together with any open conditions verified at the crossing. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.LocalFirstMassCrossing
open FirstMassRadius

theorem persistent_first_crossing {H : ℝ → ℝ → ℝ} {P : ℝ → ℝ → Prop} {τ l : ℝ}
    (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2)) (hl : 0<l) (zero : H τ l=0)
    (near : ∀ᶠ p : ℝ × ℝ in 𝓝 (τ,l), 0<deriv (H p.1) p.2 ∧ P p.1 p.2) :
    ∃ a d B : ℝ, a<τ ∧ 0<d ∧ d<l ∧ l<B ∧
      let ρ := firstRoot H d B
      ρ τ=l ∧ ContinuousOn ρ (Icc a τ) ∧
      ∀ t∈Icc a τ, H t d<0 ∧ 0<H t B ∧ ρ t∈Ioc d B ∧ H t (ρ t)=0 ∧ P t (ρ t) := by
  obtain ⟨U,hU,V,hV,rect⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨v,w,hlw,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨d,hd,hdl⟩ := exists_between (max_lt hlw.1 hl)
  obtain ⟨B,hlB,hB⟩ := exists_between hlw.2
  have fixed {t r : ℝ} (ht : t∈U) (hr : r∈Icc d B) :
      0<deriv (H t) r ∧ P t r :=
    rect (show (t,r) ∈ U ×ˢ V from ⟨ht,sub ⟨(lt_of_le_of_lt (le_max_left _ _) hd).trans_le hr.1,hr.2.trans_lt hB⟩⟩)
  have slice (t : ℝ) : Continuous (H t) := hH.comp (continuous_const.prodMk continuous_id)
  have mono {t : ℝ} (ht : t∈U) : StrictMonoOn (H t) (Icc d B) :=
    strictMonoOn_of_deriv_pos (convex_Icc d B) (slice t).continuousOn
      (fun _ hr => (fixed ht (interior_subset hr)).1)
  have htU : τ∈U := mem_of_mem_nhds hU
  have hlcc : l∈Icc d B := ⟨hdl.le,hlB.le⟩
  have hdB := hdl.trans hlB
  have neg : H τ d<0 := (mono htU (left_mem_Icc.mpr hdB.le) hlcc hdl).trans_eq zero
  have pos : 0<H τ B := zero ▸ mono htU hlcc (right_mem_Icc.mpr hdB.le) hlB
  have time (r : ℝ) : Continuous (fun t => H t r) := hH.comp (continuous_id.prodMk continuous_const)
  have both : ∀ᶠ t in 𝓝 τ, t∈U ∧ H t d<0 ∧ 0<H t B :=
    (show ∀ᶠ t in 𝓝 τ, t∈U from hU).and (((time d).tendsto τ |>.eventually (Iio_mem_nhds neg)).and
      ((time B).tendsto τ |>.eventually (Ioi_mem_nhds pos)))
  obtain ⟨x,y,hτ,inside⟩ := both.exists_Ioo_subset
  obtain ⟨a,hxa,ha⟩ := exists_between hτ.1
  have box {t : ℝ} (ht : t∈Icc a τ) : t∈U ∧ H t d<0 ∧ 0<H t B :=
    inside ⟨hxa.trans_le ht.1,ht.2.trans_lt hτ.2⟩
  let ρ := firstRoot H d B
  have spos (t : ℝ) (ht : t∈Icc a τ) : ∃ r∈Icc d B, 0<H t r :=
    ⟨B,right_mem_Icc.mpr hdB.le,(box ht).2.2⟩
  have spec (t : ℝ) (ht : t∈Icc a τ) :=
    firstRoot_spec (slice t) (box ht).2.1 (spos t ht)
  have cc : ContinuousOn ρ (Icc a τ) := continuousOn_firstRoot hH (fun _ ht => (box ht).2.1) spos
    (fun t ht => (fixed (box ht).1 ⟨(spec t ht).1.1.le,(spec t ht).1.2⟩).1)
  have st := spec τ (right_mem_Icc.mpr ha.le)
  have endpt : ρ τ=l := (mono htU).injOn ⟨st.1.1.le,st.1.2⟩ hlcc (st.2.1.trans zero.symm)
  refine ⟨a,d,B,ha,(lt_of_le_of_lt (le_max_right _ _) hd),hdl,hlB,endpt,cc,?_⟩
  intro t ht
  have s := spec t ht
  exact ⟨(box ht).2.1,(box ht).2.2,s.1,s.2.1,(fixed (box ht).1 ⟨s.1.1.le,s.1.2⟩).2⟩

#print axioms persistent_first_crossing
end HBL.TypeIIDynamicSelection.LocalFirstMassCrossing
