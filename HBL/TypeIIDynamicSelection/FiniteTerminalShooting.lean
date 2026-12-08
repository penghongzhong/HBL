import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! One real shooting parameter for a finite, partially defined family.
Time is measured backwards from the terminal data.  The domain D is open;
no trajectory is required to exist beyond its first strict exit. -/
namespace HBL.TypeIIDynamicSelection.FiniteTerminalShooting
open Set Filter
open scoped Topology

variable {P : Type*} [TopologicalSpace P]

/-- At a wall, a decaying forward hyperbolic coordinate has a strictly outward
backward derivative after division by the amplitude bound A s^(-p).
Take p=5/8; the scalar row h may already include either choice of sign. -/
theorem weighted_wall_transversality {S r p A e f : ℝ} {h : ℝ → ℝ}
    (hs : 0 < S-r) (hA : 0 < A) (he : 0 < e)
    (hode : HasDerivAt h (-e * h (S-r) + f) (S-r))
    (hwall : (S-r)^p * h (S-r) / A = 1)
    (hweight : p / (S-r) ≤ e / 4)
    (hforcing : (S-r)^p * |f| / A ≤ e / 4) :
    ∃ v : ℝ, e/2 ≤ v ∧ 0 < v ∧
      HasDerivAt (fun u : ℝ => (S-u)^p * h (S-u) / A) v r := by
  let v := e - p/(S-r) - (S-r)^p * f/A
  have hpow := Real.rpow_pos_of_pos hs p
  have herr : (S-r)^p * f / A ≤ e/4 :=
    le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) hpow.le) hA.le) hforcing
  have hv : e/2 ≤ v := by dsimp [v]; linarith
  refine ⟨v, hv, (half_pos he).trans_le hv, ?_⟩
  have hrev : HasDerivAt (fun u : ℝ => S-u) (-1) r := (hasDerivAt_id r).const_sub S
  have hd := (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).mul hode).div_const A).comp r hrev
  change HasDerivAt (fun u : ℝ => (S-u)^p * h (S-u) / A) _ r at hd
  convert hd using 1
  rw [Real.rpow_sub_one hs.ne']
  have hw : (S-r)^p * h (S-r) = A := (div_eq_one_iff_eq hA.ne').mp hwall
  dsimp [v]
  field_simp [hs.ne', hA.ne']
  linear_combination (p - e * (S-r)) * hw

/-- The decay margin 3/4 - 5/8 supplies both smallness conditions on a
single tail, independently of the terminal time and the choice of sign. -/
theorem eventually_quadratic_wall_conditions {A e : ℝ} (hA : 0 < A) (he : 0 < e)
    (C : ℝ) : ∀ᶠ s : ℝ in atTop, 0 < s ∧ (5/8 : ℝ)/s ≤ e/4 ∧
      ∀ f : ℝ, |f| ≤ C * s^(-(3/4 : ℝ)) → s^(5/8 : ℝ) * |f| / A ≤ e/4 := by
  have hsmall : Tendsto (fun s : ℝ => (C/A) * s^(-(1/8 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/8 by norm_num)).const_mul (C/A)
  have hweight : Tendsto (fun s : ℝ => (5/8 : ℝ)/s) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0)).const_mul (5/8 : ℝ)
  have hquarter : 0 < e/4 := by linarith
  filter_upwards [eventually_gt_atTop (0:ℝ), hweight.eventually (gt_mem_nhds hquarter),
    hsmall.eventually (gt_mem_nhds hquarter)] with s hs hw hsm
  refine ⟨hs, le_of_lt hw, ?_⟩
  intro f hf
  calc
    s^(5/8 : ℝ) * |f| / A ≤ s^(5/8 : ℝ) * (C * s^(-(3/4 : ℝ))) / A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hs.le _)) hA.le
    _ = C/A * (s^(5/8 : ℝ) * s^(-(3/4 : ℝ))) := by ring
    _ = C/A * s^(-(1/8 : ℝ)) := by rw [← Real.rpow_add hs]; norm_num
    _ ≤ e/4 := le_of_lt hsm

/-- A strict upper crossing, reached without visiting the lower wall. -/
def signedExit (D : Set (P × ℝ)) (a : P × ℝ → ℝ) (L : ℝ) : Set P :=
  {q | ∃ t ∈ Icc (0 : ℝ) L, 1 < a (q,t) ∧
        ∀ s ∈ Icc (0 : ℝ) t, (q,s) ∈ D ∧ -1 < a (q,s)}

/-- After reversing the sign of the amplitude this also describes a lower contact. -/
def firstContact (D : Set (P × ℝ)) (a : P × ℝ → ℝ) (L : ℝ) (q : P) : Prop :=
  ∃ t ∈ Ico (0 : ℝ) L, (q,t) ∈ D ∧ a (q,t) = 1 ∧
    (∀ s ∈ Ico (0 : ℝ) t, (q,s) ∈ D ∧ -1 < a (q,s)) ∧
    ∃ v > 0, HasDerivAt (fun s => a (q,s)) v t

/-- An outward derivative at the wall supplies a strict witness before the time limit. -/
theorem strict_exit_of_first_contact {D : Set (P × ℝ)} (hD : IsOpen D)
    {a : P × ℝ → ℝ} {L : ℝ} {q : P} (hc : firstContact D a L q) :
    q ∈ signedExit D a L := by
  obtain ⟨t, ⟨ht0, htL⟩, htD, ht, hbefore, v, hv, hd⟩ := hc
  have inD : ∀ᶠ s in 𝓝[>] t, (q,s) ∈ D :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (hD.mem_nhds htD)
  have hslope := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsGT_le_nhdsNE t)).eventually (lt_mem_nhds hv)
  have hcross : ∀ᶠ s in 𝓝[>] t, (q,s) ∈ D ∧ 1 < a (q,s) := by
    filter_upwards [inD, hslope, self_mem_nhdsWithin] with s hsD hsl hs
    have hst : t < s := hs
    have hratio : 0 < (a (q,s) - a (q,t)) / (s-t) := by
      simpa only [Set.mem_Ioi, slope_def_field] using hsl
    have hdiff : 0 < a (q,s) - a (q,t) := by
      simpa only [zero_mul] using (lt_div_iff₀ (sub_pos.mpr hst)).mp hratio
    exact ⟨hsD, by simpa only [ht] using sub_pos.mp hdiff⟩
  obtain ⟨u, hu, hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hcross
  obtain ⟨w, htw, hwu⟩ := exists_between (lt_min (show t < u from hu) htL)
  have wmem : w ∈ Ioo t u := ⟨htw, hwu.trans_le (min_le_left _ _)⟩
  refine ⟨w, ⟨ht0.trans htw.le, (hwu.trans_le (min_le_right _ _)).le⟩, (hU wmem).2, ?_⟩
  intro s hs
  rcases lt_trichotomy s t with h | h | h
  · exact hbefore s ⟨hs.1, h⟩
  · subst s
    exact ⟨htD, by linarith⟩
  · obtain ⟨hsD, hsa⟩ := hU (show s ∈ Ioo t u from ⟨h, hs.2.trans_lt wmem.2⟩)
    exact ⟨hsD, by linarith⟩

/-- For a jointly continuous partial flow, the strict exit labels are open.
Compactness is used only on the time segment up to a single witness. -/
theorem isOpen_signedExit {D : Set (P × ℝ)} (hD : IsOpen D)
    {a : P × ℝ → ℝ} (ha : ContinuousOn a D) (L : ℝ) :
    IsOpen (signedExit D a L) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨t, ht, hcross, hpath⟩ := hq
  let G := D ∩ a ⁻¹' Ioi (-1 : ℝ)
  have hG : IsOpen G := ha.isOpen_inter_preimage hD isOpen_Ioi
  have htube : ({q} : Set P) ×ˢ Icc (0 : ℝ) t ⊆ G := by
    rintro ⟨p,s⟩ ⟨hp,hs⟩
    obtain rfl : p = q := hp
    exact hpath s hs
  obtain ⟨U,V,hU,_,hqU,hIV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hG htube
  have htip : IsOpen ((fun p : P => (p,t)) ⁻¹' (D ∩ a ⁻¹' Ioi (1 : ℝ))) :=
    (ha.isOpen_inter_preimage hD isOpen_Ioi).preimage (continuous_id.prodMk continuous_const)
  have tipmem : q ∈ (fun p : P => (p,t)) ⁻¹' (D ∩ a ⁻¹' Ioi (1 : ℝ)) :=
    ⟨(hpath t ⟨ht.1,le_rfl⟩).1, hcross⟩
  filter_upwards [hU.mem_nhds (hqU (mem_singleton q)), htip.mem_nhds tipmem] with p hp hp'
  exact ⟨t,ht,hp'.2, fun s hs => hUV (Set.mk_mem_prod hp (hIV hs))⟩

omit [TopologicalSpace P] in
/-- The two labels are incompatible, even if the flow later recrosses a wall. -/
theorem incompatible_signedExits (D : Set (P × ℝ)) (a : P × ℝ → ℝ) (L : ℝ) (q : P)
    (hp : q ∈ signedExit D a L) (hm : q ∈ signedExit D (-a) L) : False := by
  obtain ⟨s, hs, hcrossS, hpathS⟩ := hp
  obtain ⟨t, ht, hcrossT, hpathT⟩ := hm
  change 1 < -a (q,t) at hcrossT
  rcases le_total s t with h | h
  · have hcontra := (hpathT s ⟨hs.1,h⟩).2
    change -1 < -a (q,s) at hcontra
    linarith
  · have hcontra := (hpathS t ⟨ht.1,h⟩).2
    linarith

/-- Finite-terminal shooting on a real parameter interval.  The application
supplies a first-contact alternative for every unsuccessful parameter; this
follows from continuation and strict improvement of the other bootstrap bounds.
It does not assume openness of any exit label or continuity of an exit time. -/
theorem exists_parameter_of_transverse_contacts {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {a : ℝ × ℝ → ℝ} (ha : ContinuousOn a D) {L left right : ℝ} (hI : left ≤ right)
    {success : ℝ → Prop}
    (hleft : firstContact D (-a) L left)
    (hright : firstContact D a L right)
    (hfail : ∀ q ∈ Icc left right, ¬success q →
      firstContact D (-a) L q ∨ firstContact D a L q) :
    ∃ q ∈ Icc left right, success q := by
  classical
  by_contra! hn
  have hcover : Icc left right ⊆ signedExit D (-a) L ∪ signedExit D a L := by
    intro q hq
    exact (hfail q hq (hn q hq)).imp (strict_exit_of_first_contact hD)
      (strict_exit_of_first_contact hD)
  obtain ⟨q, _, hm, hp⟩ := isPreconnected_Icc _ _ (isOpen_signedExit hD ha.neg L)
    (isOpen_signedExit hD ha L) hcover
    ⟨left, left_mem_Icc.mpr hI, strict_exit_of_first_contact hD hleft⟩
    ⟨right, right_mem_Icc.mpr hI, strict_exit_of_first_contact hD hright⟩
  exact incompatible_signedExits D a L q hp hm

#print axioms weighted_wall_transversality
#print axioms eventually_quadratic_wall_conditions
#print axioms strict_exit_of_first_contact
#print axioms isOpen_signedExit
#print axioms incompatible_signedExits
#print axioms exists_parameter_of_transverse_contacts
end HBL.TypeIIDynamicSelection.FiniteTerminalShooting
