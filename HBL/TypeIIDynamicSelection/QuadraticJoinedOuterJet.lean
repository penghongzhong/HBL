import HBL.TypeIIDynamicSelection.QuadraticRadiationHigherJets
import HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
import HBL.TypeIIDynamicSelection.QuadraticJoinedField

/-! The physical K used in the actual joined field vanishes linearly
at the axis and has bounded first derivative. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticJoinedOuterJet
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation (radiation cutoff)
open HBL.TypeIIDynamicSelection.QuadraticRadiationHigherJets
open HBL.TypeIIDynamicSelection.QuadraticJoinedField
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity (firstOrder)
open HBL.TypeIIDynamicSelection.QuadraticCoreTaylor

private abbrev x : ℝ → ℝ := id
private def a (d : ℝ) := k (1/2)+k d*x
private def b (d : ℝ) := k (1/2)+k (2*d)*x
private def coef (p : ℝ → ℝ) (d : ℝ) :=
  k (-(1/2))*(p*(k 6*a d*(b d)^2+k (12*d)*x*(a d)^2+k 6*(a d)^2*b d+(a d)^2)+
    (x*deriv p)*(k 6*(a d)^2*b d+k 2*(a d)^3)+(x^2*deriv (deriv p))*(a d)^3+
    p^2*x^4*(a d)^5)

private theorem local_formula {δ d y : ℝ} (hδ : 0<δ) (hy : 0<y) (hs : y<δ)
    (dp : ∀ z, 0<z → DifferentiableAt ℝ (P₀ δ d) z ∧ DifferentiableAt ℝ (deriv (P₀ δ d)) z) :
    K δ d y=y*coef (P₀ δ d) d y := by
  let p := P₀ δ d
  let h := fun z : ℝ => z/2+d*z^2
  have rad (z : ℝ) (hz : 0<z) (hu : z<δ) : radiation δ d z=h z := by
    simp [radiation,QuadraticTerminalRadiation.cutoff,h,abs_of_pos hz,Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_one hδ).mpr hu.le))]
  have hh (z : ℝ) : HasDerivAt h (b d z) z := by
    apply (((hasDerivAt_id z).div_const 2).add (((hasDerivAt_id z).pow 2).const_mul d)).congr_deriv
    dsimp [h,b,k,x]; ring
  have bh (z : ℝ) : HasDerivAt (b d) (2*d) z := by
    exact (((hasDerivAt_id z).const_mul (2*d)).const_add (1/2)).congr_deriv (by ring)
  let D₁ := fun z : ℝ => -(1/z)^2+deriv p z*h z^3+p z*(3*h z^2*b d z)
  have d₁ (z : ℝ) (hz : 0<z) (hu : z<δ) : HasDerivAt (D δ d) (D₁ z) z := by
    have eq : D δ d =ᶠ[𝓝 z] fun t => 1/t+6*d+p t*h t^3 := by
      filter_upwards [Ioo_mem_nhds hz hu] with t ht
      simp only [D,radiation_lap hδ ht.1 ht.2,rad t ht.1 ht.2,p]
    have i := (hasDerivAt_const z (1:ℝ)).div (hasDerivAt_id z) hz.ne'
    have j := (i.add_const (6*d)).add ((dp z hz).1.hasDerivAt.mul ((hh z).pow 3))
    apply (j.congr_of_eventuallyEq eq).congr_deriv
    dsimp [D₁,id,p]; field_simp; ring
  have d₂ : HasDerivAt D₁ (2/y^3+deriv (deriv p) y*h y^3+
        2*deriv p y*(3*h y^2*b d y)+p y*(6*h y*(b d y)^2+6*d*(h y)^2)) y := by
    have i := (((hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id y) hy.ne').pow 2).neg
    have j := ((dp y hy).2.hasDerivAt.mul ((hh y).pow 3))
    have z := (dp y hy).1.hasDerivAt.mul ((((hh y).pow 2).const_mul 3).mul (bh y))
    apply ((i.add j).add z).congr_deriv
    dsimp [id,p]; field_simp; ring
  have on : deriv (D δ d)=ᶠ[𝓝 y] D₁ := by
    filter_upwards [Ioo_mem_nhds hy hs] with z hz using (d₁ z hz.1 hz.2).deriv
  have eqD : D δ d y=1/y+6*d+p y*h y^3 := by
    simp only [D,radiation_lap hδ hy hs,rad y hy hs,p]
  unfold K lap
  rw [on.deriv_eq,d₂.deriv,(d₁ y hy hs).deriv,eqD,rad y hy hs]
  dsimp [D₁,h,coef,a,b,k,x,id,p]
  field_simp; ring

private def U (f : ℝ → ℝ) := ∃ M : ℝ, ∀ y, 0<y → y≤1 → Bound y f M
private theorem uc (s : ℝ) : U (k s) := ⟨_,fun y _ _ => Bconst y s⟩
private theorem ux : U x := by
  refine ⟨2,fun y hy h1 => ⟨differentiableAt_id,?_⟩⟩
  simp [firstOrder,x,abs_of_pos hy]; linarith
private theorem ua {f g : ℝ → ℝ} (hu : U f) (hv : U g) : U (f+g) := by
  obtain ⟨M,hM⟩ := hu; obtain ⟨N,hN⟩ := hv
  exact ⟨_,fun y hy h1 => (hM y hy h1).add (hN y hy h1)⟩
private theorem um {f g : ℝ → ℝ} (hu : U f) (hv : U g) : U (f*g) := by
  obtain ⟨M,hM⟩ := hu; obtain ⟨N,hN⟩ := hv
  exact ⟨_,fun y hy h1 => (hM y hy h1).mul (hN y hy h1)⟩
private theorem up {f : ℝ → ℝ} (hu : U f) (n : ℕ) : U (f^n) := by
  obtain ⟨M,hM⟩ := hu
  exact ⟨_,fun y hy h1 => (hM y hy h1).pow n⟩
private theorem jet_coef {p : ℝ → ℝ} (d : ℝ) (p0 : U p) (p1 : U (x*deriv p))
    (p2 : U (x^2*deriv (deriv p))) : U (coef p d) := by
  unfold coef a b
  repeat first | exact p0 | exact p1 | exact p2 | exact ux | apply uc | apply ua | apply um | apply up

/-- The true K from the joined field satisfies K=O(r) and K'=O(1)
on its full physical inner interval. -/
theorem true_outer_K_at_axis {δ : ℝ} (hδ : 0<δ) (d : ℝ) :
    ∃ M : ℝ, ∀ y, 0<y → y<min δ 1 → DifferentiableAt ℝ (K δ d) y ∧
      |K δ d y| ≤ M*y ∧ |deriv (K δ d) y| ≤ M := by
  let p := P₀ δ d
  obtain ⟨C,j⟩ := terminal_potential_three_jets hδ d
  change ∀ r, 0<r → DifferentiableAt ℝ p r ∧ DifferentiableAt ℝ (deriv p) r ∧
    DifferentiableAt ℝ (deriv (deriv p)) r ∧ |deriv p r| ≤ C*r ∧
    |deriv (deriv p) r| ≤ C ∧ |r*deriv (deriv (deriv p)) r| ≤ C at j
  have c0 : 0≤C := (abs_nonneg _).trans (j 1 zero_lt_one).2.2.2.2.1
  have clip {y t : ℝ} (hy : 0<y) (h1 : y≤1) (it : |t|≤C) : |y*t|≤C := by
    rw [abs_mul,abs_of_pos hy]
    exact (mul_le_mul_of_nonneg_left it hy.le).trans ((mul_le_mul_of_nonneg_right h1 c0).trans_eq (one_mul _))
  have slope (y : ℝ) (hy : 0<y) (h1 : y≤1) : |deriv p y|≤C :=
    (j y hy).2.2.2.1.trans ((mul_le_mul_of_nonneg_left h1 c0).trans_eq (mul_one _))
  have value (y : ℝ) (hy : 0<y) (h1 : y≤1) : |p y|≤|p 1|+C := by
    rcases eq_or_lt_of_le h1 with eq|lt
    · rw [eq]; linarith
    obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope p (deriv p) lt
      (fun z hz => (j z (hy.trans_le hz.1)).1.continuousAt.continuousWithinAt)
      (fun z hz => (j z (hy.trans hz.1)).1.hasDerivAt)
    have hh := slope v (hy.trans hv.1) hv.2.le
    rw [eq,abs_div,abs_of_pos (sub_pos.mpr lt)] at hh
    have m := (div_le_iff₀ (sub_pos.mpr lt)).1 hh
    have t := abs_sub (p 1) (p 1-p y)
    rw [sub_sub_cancel] at t
    nlinarith only [t,m,mul_nonneg c0 hy.le]
  have p0 : U p := ⟨|p 1|+2*C,fun y hy h1 => ⟨(j y hy).1,by
    have a := clip hy h1 (slope y hy h1)
    unfold firstOrder; linarith only [value y hy h1,a]⟩⟩
  have p1 : U (x*deriv p) := by
    refine ⟨3*C,fun y hy h1 => ?_⟩
    obtain ⟨_,d1,_,_,b2,_⟩ := j y hy
    have D := (hasDerivAt_id y).mul d1.hasDerivAt
    refine ⟨D.differentiableAt,?_⟩
    unfold firstOrder; rw [D.deriv]
    change |y*deriv p y|+|y*(1*deriv p y+y*deriv (deriv p) y)|≤_
    rw [one_mul,mul_add]
    have t1 := clip hy h1 (slope y hy h1)
    have t2 := clip hy h1 (clip hy h1 b2)
    linarith only [t1,t2,abs_add_le (y*deriv p y) (y*(y*deriv (deriv p) y))]
  have p2 : U (x^2*deriv (deriv p)) := by
    refine ⟨4*C,fun y hy h1 => ?_⟩
    obtain ⟨_,_,d2,_,b2,b3⟩ := j y hy
    have D := ((hasDerivAt_id y).pow 2).mul d2.hasDerivAt
    refine ⟨D.differentiableAt,?_⟩
    unfold firstOrder; rw [D.deriv]
    change |y^2*deriv (deriv p) y|+|y*((2:ℕ)*y^1*1*deriv (deriv p) y+y^2*deriv (deriv (deriv p)) y)|≤_
    let v := y*(y*deriv (deriv p) y)
    let t := y*(y*(y*deriv (deriv (deriv p)) y))
    have e : y*((2:ℕ)*y^1*1*deriv (deriv p) y+y^2*deriv (deriv (deriv p)) y)=v+v+t := by dsimp [v,t]; ring
    rw [e,show y^2*deriv (deriv p) y=v by dsimp [v]; ring]
    have i : |v|≤C := clip hy h1 (clip hy h1 b2)
    have ii : |t|≤C := clip hy h1 (clip hy h1 b3)
    linarith only [abs_add_le v v,abs_add_le (v+v) t,i,ii]
  obtain ⟨M,m⟩ := jet_coef d p0 p1 p2
  refine ⟨M,fun y hy hs => ?_⟩
  have hlt := lt_min_iff.mp hs
  have eq : K δ d =ᶠ[𝓝 y] (fun z => z*coef p d z) := by
    filter_upwards [Ioo_mem_nhds hy hlt.1] with z hz using local_formula hδ hz.1 hz.2
      (fun v hv => ⟨(j v hv).1,(j v hv).2.1⟩)
  have hj := m y hy hlt.2.le
  have dd := ((hasDerivAt_id y).mul hj.smooth.hasDerivAt).congr_of_eventuallyEq eq
  refine ⟨dd.differentiableAt,?_,?_⟩
  · rw [eq.eq_of_nhds,abs_mul,abs_of_pos hy,mul_comm M]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg _)).trans hj.bound) hy.le
  · rw [dd.deriv]
    simpa only [id_eq,one_mul] using (abs_add_le (coef p d y) (y*deriv (coef p d) y)).trans hj.bound

#print axioms true_outer_K_at_axis
end HBL.TypeIIDynamicSelection.QuadraticJoinedOuterJet
