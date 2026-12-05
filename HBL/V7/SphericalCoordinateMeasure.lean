import HBL.V7.SphericalCapMeasure
import HBL.V7.AngularCoordinateIntegral
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-!
The full first-coordinate marginal of the actual Haar sphere measure.
Positive cap volumes, reflection, and measure continuity determine the
marginal uniquely, including the endpoints and the equator.
-/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Pointwise
namespace HBL.V7.Spherical

def coordMeasure : Measure ℝ := surface.map coord

def flatMeasure : Measure ℝ :=
  ENNReal.ofReal (2*Real.pi) •
    (volume : Measure ℝ).restrict (Icc (-1) 1)

instance : IsFiniteMeasure coordMeasure := by
  unfold coordMeasure
  infer_instance

instance : IsFiniteMeasure flatMeasure := by
  constructor
  rw [flatMeasure,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem coord_abs_le_one (ω : S2) : |coord ω| ≤ 1 := by
  have h := split3_norm_sq (ω : E3)
  rw [norm_sphere_point,split3_fst] at h
  unfold coord
  have hs : ((ω : E3) 0)^2 ≤ 1 := by
    nlinarith [sq_nonneg ‖(split3 (ω : E3)).2‖]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ((ω : E3) 0+1)],
    by nlinarith [sq_nonneg ((ω : E3) 0-1)]⟩

theorem coordMeasure_univ : coordMeasure univ = ENNReal.ofReal (4*Real.pi) := by
  unfold coordMeasure
  rw [Measure.map_apply coord_measurable MeasurableSet.univ,preimage_univ]
  rw [← surface_mass,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem flatMeasure_univ : flatMeasure univ = ENNReal.ofReal (4*Real.pi) := by
  rw [flatMeasure,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Icc,smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.pi)]
  congr 1
  ring

theorem positive_tails_agree (s : ℝ) (hs : 0 < s) :
    coordMeasure (Ioi s) = flatMeasure (Ioi s) := by
  have hset : Ioi s ∩ Icc (-1:ℝ) 1 = Ioc s 1 := by
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · intro h
      exact ⟨h.1,by linarith [h.1],h.2⟩
  rw [flatMeasure,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioi,
    hset,Real.volume_Ioc,smul_eq_mul,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.pi)]
  rw [coordMeasure,Measure.map_apply coord_measurable measurableSet_Ioi]
  change surface (cap s) = _
  by_cases hs1 : s < 1
  · exact positive_cap_measure s hs hs1
  · have he : cap s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have h := (abs_le.mp (coord_abs_le_one ω)).2
      change s < coord ω at hω
      linarith
    rw [he,measure_empty,ENNReal.ofReal_eq_zero.mpr (by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))]

def coneOf (A : Set ℝ) : Set E3 :=
  (Ioo (0:ℝ) 1) • ((↑) '' (coord ⁻¹' A))

theorem reflected_cone (A : Set ℝ) :
    coneOf ((fun y : ℝ => -y) ⁻¹' A) =
      (fun x : E3 => -x) ⁻¹' coneOf A := by
  ext x
  constructor
  · rintro ⟨t,ht,y,⟨ω,hω,rfl⟩,rfl⟩
    let ω' : S2 := ⟨-(ω : E3),by
      rw [mem_sphere,dist_zero_right,norm_neg,norm_sphere_point]⟩
    have hω' : coord ω' ∈ A := by
      change (-(ω : E3)) 0 ∈ A
      rw [PiLp.neg_apply]
      exact hω
    refine ⟨t,ht,(ω' : E3),⟨ω',hω',rfl⟩,?_⟩
    change t • (-(ω : E3)) = -(t • (ω : E3))
    rw [smul_neg]
  · intro hx
    change -x ∈ coneOf A at hx
    obtain ⟨t,ht,y,⟨ω,hω,rfl⟩,he⟩ := hx
    let ω' : S2 := ⟨-(ω : E3),by
      rw [mem_sphere,dist_zero_right,norm_neg,norm_sphere_point]⟩
    have hω' : coord ω' ∈ (fun y : ℝ => -y) ⁻¹' A := by
      change -((-(ω : E3)) 0) ∈ A
      rw [PiLp.neg_apply,neg_neg]
      exact hω
    refine ⟨t,ht,(ω' : E3),⟨ω',hω',rfl⟩,?_⟩
    change t • (ω : E3) = -x at he
    change t • (-(ω : E3)) = x
    rw [smul_neg,he,neg_neg]

theorem coneOf_measurable (A : Set ℝ) (hA : MeasurableSet A) :
    MeasurableSet (coneOf A) := by
  -- The cone is the intersection of the punctured unit ball and the
  -- preimage under the normalized first-coordinate function.
  have he : coneOf A = {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ (x 0 / ‖x‖) ∈ A} := by
    ext x
    constructor
    · rintro ⟨t,ht,y,⟨ω,hω,rfl⟩,rfl⟩
      have hn : ‖t • (ω : E3)‖ = t := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,norm_sphere_point,mul_one]
      change 0 < ‖t • (ω : E3)‖ ∧ ‖t • (ω : E3)‖ < 1 ∧
        ((t • (ω : E3)) 0 / ‖t • (ω : E3)‖) ∈ A
      rw [hn,PiLp.smul_apply,smul_eq_mul]
      have hq : t*(ω : E3) 0/t = (ω : E3) 0 := by field_simp [ht.1.ne']
      rw [hq]
      exact ⟨ht.1,ht.2,hω⟩
    · rintro ⟨hn0,hn1,hx⟩
      let y : E3 := (‖x‖)⁻¹ • x
      have hy : ‖y‖ = 1 := by
        unfold y
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn0),
          inv_mul_cancel₀ hn0.ne']
      let ω : S2 := ⟨y,by simpa only [mem_sphere,dist_zero_right] using hy⟩
      have hω : coord ω ∈ A := by
        change ((‖x‖)⁻¹ • x) 0 ∈ A
        rw [PiLp.smul_apply,smul_eq_mul,inv_mul_eq_div]
        exact hx
      refine ⟨‖x‖,⟨hn0,hn1⟩,y,⟨ω,hω,rfl⟩,?_⟩
      change ‖x‖ • ((‖x‖)⁻¹ • x) = x
      rw [smul_smul,mul_inv_cancel₀ hn0.ne',one_smul]
  rw [he]
  measurability

theorem coordMeasure_reflection (A : Set ℝ) (hA : MeasurableSet A) :
    coordMeasure ((fun y : ℝ => -y) ⁻¹' A) = coordMeasure A := by
  have hm : Measurable (fun y : ℝ => -y) := measurable_id.neg
  unfold coordMeasure
  rw [Measure.map_apply coord_measurable (hm hA),
    Measure.map_apply coord_measurable hA]
  unfold surface
  rw [Measure.toSphere_apply' _ (coord_measurable (hm hA)),
    Measure.toSphere_apply' _ (coord_measurable hA)]
  change _ * (volume : Measure E3) (coneOf ((fun y : ℝ => -y) ⁻¹' A)) =
    _ * (volume : Measure E3) (coneOf A)
  rw [reflected_cone,
    (Measure.measurePreserving_neg (volume : Measure E3)).measure_preimage
      (coneOf_measurable A hA).nullMeasurableSet]

theorem flatMeasure_reflection (A : Set ℝ) (hA : MeasurableSet A) :
    flatMeasure ((fun y : ℝ => -y) ⁻¹' A) = flatMeasure A := by
  have hm : Measurable (fun y : ℝ => -y) := measurable_id.neg
  have he : ((fun y : ℝ => -y) ⁻¹' A) ∩ Icc (-1:ℝ) 1 =
      (fun y : ℝ => -y) ⁻¹' (A ∩ Icc (-1:ℝ) 1) := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_Icc]
    constructor
    · rintro ⟨h,h1,h2⟩
      exact ⟨h,by linarith,by linarith⟩
    · rintro ⟨h,h1,h2⟩
      exact ⟨h,by linarith,by linarith⟩
  rw [flatMeasure,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply (hm hA),Measure.restrict_apply hA,he,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      (hA.inter measurableSet_Icc).nullMeasurableSet]

def cut (n : ℕ) : ℝ := ((n:ℝ)+2)⁻¹

theorem cut_pos (n : ℕ) : 0 < cut n := by unfold cut; positivity

theorem cut_lt_one (n : ℕ) : cut n < 1 := by
  unfold cut
  rw [inv_eq_one_div,div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem cut_antitone : Antitone cut := by
  intro n m h
  unfold cut
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  have hc : (n : ℝ) ≤ m := Nat.cast_le.mpr h
  linarith

theorem cut_below (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, cut n < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ε⁻¹
  refine ⟨n,?_⟩
  unfold cut
  have hp : 0 < (n:ℝ)+2 := by positivity
  rw [← inv_inv ε]
  apply (inv_lt_inv₀ hp (inv_pos.mpr hε)).2
  linarith

theorem zero_tail_union : Ioi (0:ℝ) = ⋃ n : ℕ, Ioi (cut n) := by
  ext x
  simp only [mem_Ioi,mem_iUnion]
  constructor
  · exact fun hx => cut_below x hx
  · rintro ⟨n,hn⟩
    exact (cut_pos n).trans hn

theorem zero_tail_agrees :
    coordMeasure (Ioi 0) = flatMeasure (Ioi 0) := by
  have hm : Monotone (fun n : ℕ => Ioi (cut n)) := by
    intro a b hab
    intro x hx
    exact lt_of_le_of_lt (cut_antitone hab) hx
  rw [zero_tail_union,hm.measure_iUnion,hm.measure_iUnion]
  exact iSup_congr fun n => positive_tails_agree (cut n) (cut_pos n)

def lowerCut (s : ℝ) (n : ℕ) : ℝ := s-s*cut n

theorem lowerCut_pos (s : ℝ) (hs : 0 < s) (n : ℕ) :
    0 < lowerCut s n := by
  unfold lowerCut
  nlinarith [mul_lt_mul_of_pos_left (cut_lt_one n) hs]

theorem lowerCut_monotone (s : ℝ) (hs : 0 < s) :
    Monotone (lowerCut s) := by
  intro n m h
  unfold lowerCut
  linarith [mul_le_mul_of_nonneg_left (cut_antitone h) hs.le]

theorem positive_closed_tail_inter (s : ℝ) (hs : 0 < s) :
    Ici s = ⋂ n : ℕ, Ioi (lowerCut s n) := by
  ext x
  simp only [mem_Ici,mem_iInter,mem_Ioi]
  constructor
  · intro hx n
    unfold lowerCut
    have hp := mul_pos hs (cut_pos n)
    linarith
  · intro hx
    by_contra! hn
    obtain ⟨n,hn'⟩ := cut_below ((s-x)/s) (div_pos (sub_pos.mpr hn) hs)
    have h := (lt_div_iff₀ hs).1 hn'
    have h2 := hx n
    unfold lowerCut at h2
    nlinarith

theorem positive_closed_tails_agree (s : ℝ) (hs : 0 < s) :
    coordMeasure (Ici s) = flatMeasure (Ici s) := by
  have hm : Antitone (fun n : ℕ => Ioi (lowerCut s n)) := by
    intro a b hab
    intro x hx
    exact lt_of_le_of_lt (lowerCut_monotone s hs hab) hx
  rw [positive_closed_tail_inter s hs,
    hm.measure_iInter (fun _ => measurableSet_Ioi.nullMeasurableSet)
      ⟨0,measure_ne_top _ _⟩,
    hm.measure_iInter (fun _ => measurableSet_Ioi.nullMeasurableSet)
      ⟨0,measure_ne_top _ _⟩]
  exact iInf_congr fun n => positive_tails_agree (lowerCut s n) (lowerCut_pos s hs n)

theorem coordMeasure_eq_flatMeasure : coordMeasure = flatMeasure := by
  apply Measure.ext_of_Iic
  intro s
  by_cases hs : 0 ≤ s
  · have he : (Ioi s)ᶜ = Iic s := compl_Ioi
    rw [← he,measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),
      coordMeasure_univ,flatMeasure_univ]
    rcases hs.eq_or_lt with hz | hp
    · subst s
      rw [zero_tail_agrees]
    · rw [positive_tails_agree s hp]
  · have hp : 0 < -s := neg_pos.mpr (lt_of_not_ge hs)
    have he : Iic s = (fun y : ℝ => -y) ⁻¹' Ici (-s) := by
      ext x
      simp only [mem_Iic,mem_preimage,mem_Ici]
      constructor <;> intro h <;> linarith
    rw [he,coordMeasure_reflection _ measurableSet_Ici,
      flatMeasure_reflection _ measurableSet_Ici,
      positive_closed_tails_agree (-s) hp]

theorem angular_coordinate_pushforward (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ ω : S2, F (coord ω) ∂surface) =
      (2*Real.pi)*(∫ u in Icc (-1:ℝ) 1,F u) := by
  have h := integral_map_of_stronglyMeasurable (μ := surface)
    coord_measurable hF.stronglyMeasurable
  change (∫ u, F u ∂coordMeasure) = _ at h
  rw [coordMeasure_eq_flatMeasure,flatMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Real.pi),smul_eq_mul] at h
  exact h.symm

#print axioms coordMeasure_reflection
#print axioms positive_closed_tails_agree
#print axioms coordMeasure_eq_flatMeasure
#print axioms angular_coordinate_pushforward
end HBL.V7.Spherical
