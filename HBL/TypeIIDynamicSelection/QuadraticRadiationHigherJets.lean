import HBL.TypeIIDynamicSelection.QuadraticRadiationGradient

/-! Iterating the actual scaling identity controls the derivatives that
enter the fixed physical profiles D, H and K. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticRadiationHigherJets
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticCentralPotential (centralMoment)
open HBL.TypeIIDynamicSelection.QuadraticCenteredGradient (eulerDensity)
open HBL.TypeIIDynamicSelection.QuadraticRadiationGradient
open HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation (radiation)

private def F (p : ℝ → ℝ) (y : ℝ) := y^4*p y
private def step (p : ℝ → ℝ) (y : ℝ) := 5*p y+y*deriv p y
private def V (p : ℝ → ℝ) := radialHartreePotential (F p)

private theorem step_data {p : ℝ → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) p) (s : HasCompactSupport p) :
    ContDiff ℝ (⊤ : ℕ∞) (step p) ∧ HasCompactSupport (step p) ∧ eulerDensity (F p)=F (step p) := by
  refine ⟨(contDiff_const.mul h).add (contDiff_id.mul (contDiff_infty_iff_deriv.mp h).2),
    (s.mul_left (f:=fun _ => 5)).add (s.deriv.mul_left (f:=id)),?_⟩
  funext y
  have d := (((hasDerivAt_id y).pow 4).mul ((h.differentiable (by simp) y).hasDerivAt)).deriv
  change y^4*p y+y*deriv (fun x : ℝ => x^4*p x) y=_
  rw [show deriv (fun x : ℝ => x^4*p x) y=4*y^3*1*p y+y^4*deriv p y from d]
  dsimp [F,step]; ring

private theorem recover_div {v a : ℝ → ℝ} {r : ℝ} (hr : 0<r) (da : DifferentiableAt ℝ a r)
    (h : ∀ x, 0<x → x*v x=a x) :
    DifferentiableAt ℝ v r ∧ r*deriv v r=deriv a r-v r := by
  have e : v =ᶠ[𝓝 r] fun x => a x/x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [← h x hx,mul_div_cancel_left₀ _ (ne_of_gt hx)]
  have d := (da.hasDerivAt.div (hasDerivAt_id r) hr.ne').congr_of_eventuallyEq e
  refine ⟨d.differentiableAt,?_⟩
  rw [d.deriv,← h r hr]; simp only [id_eq,mul_one]; field_simp

private theorem second {p q : ℝ → ℝ} {M : ℝ} (q1 : ∀ x, 0<x → DifferentiableAt ℝ q x)
    (h : ∀ x, 0<x → x*deriv p x=q x-M) (r : ℝ) (hr : 0<r) :
    DifferentiableAt ℝ (deriv p) r ∧ r*deriv (deriv p) r=deriv q r-deriv p r := by
  have d := ((q1 r hr).hasDerivAt.sub_const M)
  obtain ⟨v,e⟩ := recover_div (v:=deriv p) (a:=fun x => q x-M) hr d.differentiableAt h
  exact ⟨v,by simpa only [d.deriv] using e⟩

/-- For the explicit matched radiation the two derivatives needed beyond
the leading radial gradient stay bounded with the prescribed powers at zero.
All three orders refer to one fixed physical Hartree potential. -/
theorem terminal_potential_three_jets {δ : ℝ} (hδ : 0<δ) (d : ℝ) :
    let P := radialHartreePotential (fun y => radiation δ d y^4)
    ∃ C : ℝ, ∀ r, 0<r → DifferentiableAt ℝ P r ∧ DifferentiableAt ℝ (deriv P) r ∧
      DifferentiableAt ℝ (deriv (deriv P)) r ∧ |deriv P r| ≤ C*r ∧
      |deriv (deriv P) r| ≤ C ∧ |r*deriv (deriv (deriv P)) r| ≤ C := by
  obtain ⟨p,hp,sp,ep⟩ := radiation_quartic_factor hδ d
  obtain ⟨h1,s1,e1⟩ := step_data hp sp
  obtain ⟨h2,s2,e2⟩ := step_data h1 s1
  obtain ⟨A,a⟩ := quartic_density_gradient (hp.of_le (by simp)) sp
  obtain ⟨B,b⟩ := quartic_density_gradient (h1.of_le (by simp)) s1
  obtain ⟨C,c⟩ := quartic_density_gradient (h2.of_le (by simp)) s2
  have v0 (r : ℝ) (hr : 0<r) := (a r hr).1
  have v1 (r : ℝ) (hr : 0<r) := (b r hr).1
  have v2 (r : ℝ) (hr : 0<r) := (c r hr).1
  have eq0 (r : ℝ) (hr : 0<r) : r*deriv (V p) r=V (step p) r-centralMoment (F (step p)) := by
    change r*deriv (V p) r=radialHartreePotential (F (step p)) r-centralMoment (F (step p))
    rw [← e1]; exact (a r hr).2.2
  have eq1 (r : ℝ) (hr : 0<r) : r*deriv (V (step p)) r=V (step (step p)) r-centralMoment (F (step (step p))) := by
    change r*deriv (V (step p)) r=radialHartreePotential (F (step (step p))) r-centralMoment (F (step (step p)))
    rw [← e2]; exact (b r hr).2.2
  have d0 := second v1 eq0
  have d1 := second v2 eq1
  have est {x r D : ℝ} (hr : 0<r) (hx : |r*x| ≤ D*r) : |x| ≤ D := by
    rw [abs_mul,abs_of_pos hr] at hx
    by_contra! no
    linarith [mul_lt_mul_of_pos_left no hr]
  have s0 (r : ℝ) (hr : 0<r) : |deriv (deriv (V p)) r| ≤ B+A := by
    apply est hr
    rw [(d0 r hr).2]
    exact (abs_sub _ _).trans ((add_le_add (b r hr).2.1 (a r hr).2.1).trans_eq (by ring))
  have s1' (r : ℝ) (hr : 0<r) : |deriv (deriv (V (step p))) r| ≤ C+B := by
    apply est hr
    rw [(d1 r hr).2]
    exact (abs_sub _ _).trans ((add_le_add (c r hr).2.1 (b r hr).2.1).trans_eq (by ring))
  have pos {K : ℝ} {t : ℝ} (ht : |t| ≤ K*1) : 0≤K := by linarith [abs_nonneg t]
  have az := pos (a 1 zero_lt_one).2.1
  have bz := pos (b 1 zero_lt_one).2.1
  have cz := pos (c 1 zero_lt_one).2.1
  dsimp only
  rw [ep]
  refine ⟨3*A+3*B+C,fun r hr => ?_⟩
  have dd := ((d1 r hr).1.hasDerivAt.sub (d0 r hr).1.hasDerivAt)
  obtain ⟨tt,ee⟩ := recover_div (v:=deriv (deriv (V p))) (a:=fun x => deriv (V (step p)) x-deriv (V p) x) hr
    dd.differentiableAt (fun x hx => (d0 x hx).2)
  change r*deriv (deriv (deriv (V p))) r=deriv (deriv (V (step p))-deriv (V p)) r-deriv (deriv (V p)) r at ee
  rw [dd.deriv] at ee
  refine ⟨v0 r hr,(d0 r hr).1,tt,?_,?_,?_⟩
  · exact (a r hr).2.1.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  · exact (s0 r hr).trans (by linarith)
  · change |r*deriv (deriv (deriv (V p))) r| ≤ _
    rw [ee]
    exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (s1' r hr) (s0 r hr))) (s0 r hr)).trans (by linarith))

private theorem smooth_ray (n : ℕ) (p : ℝ → ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) p) (sp : HasCompactSupport p) :
    ContDiffOn ℝ n (V p) (Ioi 0) := by
  induction n generalizing p with
  | zero =>
    obtain ⟨_,j⟩ := quartic_density_gradient (hp.of_le (by simp)) sp
    exact contDiffOn_zero.mpr (fun r hr => (j r hr).1.continuousAt.continuousWithinAt)
  | succ n ih =>
    obtain ⟨_,j⟩ := quartic_density_gradient (hp.of_le (by simp)) sp
    obtain ⟨h,s,eq⟩ := step_data hp sp
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun r hr => (j r hr).1.differentiableWithinAt,by simp,?_⟩
    have D := ((ih (step p) h s).sub (contDiffOn_const (c:=centralMoment (F (step p))))).div contDiffOn_id
      (fun r hr => ne_of_gt (show 0<r from hr))
    apply (show ContDiffOn ℝ n (fun r => (V (step p) r-centralMoment (F (step p)))/r) (Ioi 0) from D).congr
    intro r hr
    have E := (j r hr).2.2
    change r*deriv (V p) r=radialHartreePotential (eulerDensity (F p)) r-centralMoment (eulerDensity (F p)) at E
    rw [eq] at E
    exact (eq_div_iff (ne_of_gt hr)).2 ((mul_comm _ _).trans E)

theorem terminal_potential_smooth_on_ray {δ : ℝ} (hδ : 0<δ) (d : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialHartreePotential (fun y => radiation δ d y^4)) (Ioi 0) := by
  obtain ⟨p,h,s,e⟩ := radiation_quartic_factor hδ d
  rw [e,contDiffOn_infty]
  exact fun n => smooth_ray n p h s

#print axioms terminal_potential_smooth_on_ray
#print axioms terminal_potential_three_jets
end HBL.TypeIIDynamicSelection.QuadraticRadiationHigherJets
