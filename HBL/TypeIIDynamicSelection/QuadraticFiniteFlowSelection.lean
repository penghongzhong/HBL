import HBL.TypeIIDynamicSelection.FiniteTerminalShooting

/-! Backward selection on a varying lifespan. The criterion is local at
the first possible contact and does not assume the existence of a trapped
trajectory or classify all unsuccessful parameters in advance. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticFiniteFlowSelection
open HBL.TypeIIDynamicSelection.FiniteTerminalShooting

/-- The selected solution remains on its domain throughout the entire
closed interval. A contact at the final time is allowed. -/
def trapped (D : Set (ℝ × ℝ)) (a : ℝ × ℝ → ℝ) (L q : ℝ) :=
  ∀ s ∈ Icc 0 L, (q,s) ∈ D ∧ |a (q,s)| ≤ 1

theorem exists_trapped_finite_flow {D : Set (ℝ × ℝ)} {a : ℝ × ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hD : IsOpen D) (ha : ContinuousOn a D)
    (hinit : ∀ q ∈ Icc (-1:ℝ) 1, (q,0) ∈ D ∧ a (q,0) = q)
    (hcont : ∀ q ∈ Icc (-1:ℝ) 1, ∀ u ∈ Icc 0 L,
      (∀ s ∈ Ico 0 u, (q,s) ∈ D ∧ |a (q,s)| < 1) → (q,u) ∈ D)
    (hwall : ∀ q ∈ Icc (-1:ℝ) 1, ∀ u ∈ Ico 0 L, (q,u) ∈ D →
      (∀ s ∈ Ico 0 u, (q,s) ∈ D ∧ |a (q,s)| < 1) →
      (a (q,u) = 1 → ∃ v > 0, HasDerivAt (fun s => a (q,s)) v u) ∧
      (a (q,u) = -1 → ∃ v > 0, HasDerivAt (fun s => -a (q,s)) v u)) :
    ∃ q ∈ Icc (-1:ℝ) 1, trapped D a L q := by
  let I := Icc (-1:ℝ) 1
  have hl : (-1:ℝ) ∈ I := ⟨le_rfl,by norm_num⟩
  have hr : (1:ℝ) ∈ I := ⟨by norm_num,le_rfl⟩
  have empty (q : ℝ) : ∀ s ∈ Ico (0:ℝ) 0, (q,s) ∈ D ∧ |a (q,s)| < 1 := by simp
  have hlc : firstContact D (-a) L (-1) := by
    obtain ⟨hm,he⟩ := hinit _ hl
    refine ⟨0,⟨le_rfl,hL⟩,hm,?_,by simp,(hwall _ hl 0 ⟨le_rfl,hL⟩ hm (empty _)).2 he⟩
    simp only [Pi.neg_apply,he,neg_neg]
  have hrc : firstContact D a L 1 := by
    obtain ⟨hm,he⟩ := hinit _ hr
    exact ⟨0,⟨le_rfl,hL⟩,hm,he,by simp,(hwall _ hr 0 ⟨le_rfl,hL⟩ hm (empty _)).1 he⟩
  apply exists_parameter_of_transverse_contacts hD ha (by norm_num) hlc hrc
  intro q hq hfail
  by_cases hleft : q = -1
  · exact Or.inl (hleft ▸ hlc)
  by_cases hright : q = 1
  · exact Or.inr (hright ▸ hrc)
  obtain ⟨hstart,hvalue⟩ := hinit q hq
  let G := (fun s : ℝ => (q,s)) ⁻¹' (D ∩ a ⁻¹' Ioo (-1:ℝ) 1)
  have hopen : IsOpen G := (ha.isOpen_inter_preimage hD isOpen_Ioo).preimage (continuous_const.prodMk continuous_id)
  have h0 : 0 ∈ G := by
    refine ⟨hstart,?_⟩
    change a (q,0) ∈ Ioo (-1:ℝ) 1
    rw [hvalue]
    exact ⟨lt_of_le_of_ne hq.1 (Ne.symm hleft),lt_of_le_of_ne hq.2 hright⟩
  have htest (x : ℝ) (hx : x ∈ G) : (q,x) ∈ D ∧ |a (q,x)| < 1 := ⟨hx.1,abs_lt.mpr hx.2⟩
  let E := Icc 0 L ∩ Gᶜ
  have hne : E.Nonempty := by
    by_contra! hempty
    apply hfail
    intro x hx
    have hG : x ∈ G := by
      by_contra hn
      exact (eq_empty_iff_forall_notMem.mp hempty x) ⟨hx,hn⟩
    exact ⟨(htest x hG).1,(htest x hG).2.le⟩
  obtain ⟨u,hum,hmin⟩ := (isCompact_Icc.inter_right hopen.isClosed_compl).exists_isLeast hne
  have hu : u ∈ Icc 0 L := hum.1
  have hnu : u ∉ G := hum.2
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by intro h; exact hnu (h ▸ h0))
  have before (x : ℝ) (hx : x ∈ Ico 0 u) : (q,x) ∈ D ∧ |a (q,x)| < 1 := by
    apply htest
    by_contra hn
    exact hx.2.not_ge (hmin (show x ∈ E from ⟨⟨hx.1,hx.2.le.trans hu.2⟩,hn⟩))
  have hud := hcont q hq u hu before
  have hcu : ContinuousAt (fun x : ℝ => a (q,x)) u :=
    (ha.continuousAt (hD.mem_nhds hud)).comp (continuous_const.prodMk continuous_id).continuousAt
  have hclosed : |a (q,u)| ≤ 1 := by
    apply le_of_tendsto_of_tendsto (hcu.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u))).abs tendsto_const_nhds
    filter_upwards [(mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu0) : Ioi (0:ℝ) ∈ 𝓝[<] u),
      (self_mem_nhdsWithin : Iio u ∈ 𝓝[<] u)] with x hx hx'
    exact (before x ⟨le_of_lt hx,hx'⟩).2.le
  have huL : u < L := by
    apply lt_of_le_of_ne hu.2
    rintro rfl
    apply hfail
    intro x hx
    rcases lt_or_eq_of_le hx.2 with he|rfl
    · exact ⟨(before x ⟨hx.1,he⟩).1,(before x ⟨hx.1,he⟩).2.le⟩
    · exact ⟨hud,hclosed⟩
  have hex : a (q,u) = -1 ∨ a (q,u) = 1 := by
    have hno : ¬(-1 < a (q,u) ∧ a (q,u) < 1) := fun h => hnu ⟨hud,h⟩
    obtain ⟨hlow,hhigh⟩ := abs_le.mp hclosed
    by_cases he : a (q,u) = -1
    · exact Or.inl he
    · exact Or.inr (by
        by_contra hne
        exact hno ⟨lt_of_le_of_ne hlow (Ne.symm he),lt_of_le_of_ne hhigh hne⟩)
  have hwu := hwall q hq u ⟨hu.1,huL⟩ hud before
  rcases hex with hm|hp
  · left
    refine ⟨u,⟨hu.1,huL⟩,hud,by simp [hm],?_,hwu.2 hm⟩
    intro x hx
    obtain ⟨hm',hh⟩ := before x hx
    exact ⟨hm',by simpa using neg_lt_neg (abs_lt.mp hh).2⟩
  · right
    refine ⟨u,⟨hu.1,huL⟩,hud,hp,?_,hwu.1 hp⟩
    intro x hx
    exact ⟨(before x hx).1,(abs_lt.mp (before x hx).2).1⟩

#print axioms exists_trapped_finite_flow
end HBL.TypeIIDynamicSelection.QuadraticFiniteFlowSelection
