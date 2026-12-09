import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Tactic

/-! Select the first nonnegative mass defect between two walls. The lower
wall and an interior positive value supply the zero. A positive radial
derivative at the selected zero makes the selected radius continuous in time. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.FirstMassRadius

def firstRoot (H : ℝ → ℝ → ℝ) (d B t : ℝ) : ℝ :=
  sInf {r | r ∈ Icc d B ∧ 0 ≤ H t r}

theorem firstRoot_spec {H : ℝ → ℝ → ℝ} {d B t : ℝ} (hH : Continuous (H t))
    (hleft : H t d < 0) (hpos : ∃ r ∈ Icc d B, 0 < H t r) :
    firstRoot H d B t ∈ Ioc d B ∧ H t (firstRoot H d B t) = 0 ∧
    ∀ r ∈ Icc d B, 0 ≤ H t r → firstRoot H d B t ≤ r := by
  let Z := {r | r ∈ Icc d B ∧ 0 ≤ H t r}
  have closed : IsClosed Z := isClosed_Icc.inter (isClosed_le continuous_const hH)
  obtain ⟨y,hy,hy'⟩ := hpos
  have zmin := closed.isLeast_csInf (show Z.Nonempty from ⟨y,hy,hy'.le⟩)
    (show BddBelow Z from ⟨d,fun _ hx => hx.1.1⟩)
  let R := firstRoot H d B t
  have hr : R ∈ Icc d B ∧ 0 ≤ H t R := zmin.1
  have less : d < R := lt_of_le_of_ne hr.1.1 (fun e => (not_le_of_gt hleft) (e ▸ hr.2))
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hr.1.1 hH.continuousOn
    (show (0 : ℝ) ∈ Icc (H t d) (H t R) from ⟨hleft.le,hr.2⟩)
  have eqx : x = R := le_antisymm hx.2 (zmin.2 ⟨⟨hx.1,hx.2.trans hr.1.2⟩,he.ge⟩)
  have rootzero : H t R = 0 := (congrArg (H t) eqx.symm).trans he
  exact ⟨⟨less,hr.1.2⟩,rootzero,fun r hR hn => zmin.2 ⟨hR,hn⟩⟩

private theorem positive_before {f : ℝ → ℝ} {r a : ℝ} (hz : f r = 0)
    (hd : 0 < deriv f r) (ha : r < a) : ∃ x ∈ Ioo r a, 0 < f x := by
  have dd := (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt
  have sp := (hasDerivAt_iff_tendsto_slope_left_right.mp dd).2
  have hsl : ∀ᶠ x in 𝓝[>] r, 0 < slope f r x := sp.eventually (Ioi_mem_nhds hd)
  have good := hsl.and (Ioo_mem_nhdsGT ha)
  obtain ⟨x,hx,hxa⟩ := good.exists
  exact ⟨x,hxa,pos_of_slope_pos hxa.1 hx hz⟩

/-- The first crossing is continuous on the time set whenever the selected
crossing is transverse. Later roots can appear or disappear. -/
theorem continuousOn_firstRoot {H : ℝ → ℝ → ℝ} {d B : ℝ} {S : Set ℝ}
    (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2))
    (hleft : ∀ t ∈ S, H t d < 0)
    (hpos : ∀ t ∈ S, ∃ r ∈ Icc d B, 0 < H t r)
    (hslope : ∀ t ∈ S, 0 < deriv (H t) (firstRoot H d B t)) :
    ContinuousOn (firstRoot H d B) S := by
  have slice (s : ℝ) : Continuous (H s) := hH.comp (continuous_const.prodMk continuous_id)
  have spec (s : ℝ) (hs : s ∈ S) := firstRoot_spec (slice s) (hleft s hs) (hpos s hs)
  intro t ht
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have stop : ({t} : Set ℝ) ×ˢ Icc d x ⊆
        (fun p : ℝ × ℝ => H p.1 p.2) ⁻¹' Iio 0 := by
      rintro ⟨s,r⟩ ⟨hs,hr⟩
      have eqst : s = t := hs
      subst s
      change H t r < 0
      by_contra! hn
      have he := (spec t ht).2.2 r ⟨hr.1,hr.2.trans (hx.le.trans (spec t ht).1.2)⟩ hn
      exact (not_le_of_gt hx) (he.trans hr.2)
    obtain ⟨U,V,hU,_,htU,hXV,hUV⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_Icc (isOpen_Iio.preimage hH) stop
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (singleton_subset_iff.mp htU)),
      self_mem_nhdsWithin] with s hs hsS
    by_contra! hbad
    have hneg := hUV (show (s, firstRoot H d B s) ∈ U ×ˢ V from
      ⟨hs,hXV ⟨(spec s hsS).1.1.le,hbad⟩⟩)
    exact (not_lt_of_ge (spec s hsS).2.1.ge) hneg
  · intro x hx
    by_cases hb : B ≤ firstRoot H d B t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ((spec s hs).1.2.trans hb).trans_lt hx
    have ha := lt_min (lt_of_not_ge hb) hx
    obtain ⟨y,hy,hy'⟩ := positive_before (spec t ht).2.1 (hslope t ht) ha
    have cy : Continuous (fun s => H s y) := hH.comp (continuous_id.prodMk continuous_const)
    have hpy : ∀ᶠ s in 𝓝 t, 0 < H s y := (cy.tendsto t).eventually (Ioi_mem_nhds hy')
    filter_upwards [mem_nhdsWithin_of_mem_nhds hpy,
      self_mem_nhdsWithin] with s hs hsS
    have hsy : 0 < H s y := hs
    have wall := (spec s hsS).2.2 y
      ⟨((spec t ht).1.1.trans hy.1).le,(hy.2.trans_le (min_le_left _ _)).le⟩ hsy.le
    exact wall.trans_lt (hy.2.trans_le (min_le_right _ _))

/-- At the first root, a nonzero radial derivative necessarily points from
negative values inside the lower wall to positive values to the right. -/
theorem deriv_pos_at_firstRoot {H : ℝ → ℝ → ℝ} {d B t : ℝ}
    (hH : Continuous (H t)) (hleft : H t d < 0) (hpos : ∃ r ∈ Icc d B, 0 < H t r)
    (hne : deriv (H t) (firstRoot H d B t) ≠ 0) :
    0 < deriv (H t) (firstRoot H d B t) := by
  let R := firstRoot H d B t
  have spec := firstRoot_spec hH hleft hpos
  have dd := (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
  have dl := (hasDerivAt_iff_tendsto_slope_left_right.mp dd).1
  have sp : ∀ᶠ y in 𝓝[<] R, 0 ≤ slope (H t) R y := by
    filter_upwards [Ioo_mem_nhdsLT spec.1.1] with y hy
    have neg : H t y < 0 := by
      by_contra! hn
      exact (not_le_of_gt hy.2) (spec.2.2 y ⟨hy.1.le,hy.2.le.trans spec.1.2⟩ hn)
    have he : H t y < H t R := neg.trans_eq spec.2.1.symm
    exact ((slope_pos_iff_gt hy.2).2 he).le
  exact lt_of_le_of_ne (le_of_tendsto_of_tendsto tendsto_const_nhds dl sp) hne.symm

#print axioms firstRoot_spec
#print axioms continuousOn_firstRoot
#print axioms deriv_pos_at_firstRoot
end HBL.TypeIIDynamicSelection.FirstMassRadius
