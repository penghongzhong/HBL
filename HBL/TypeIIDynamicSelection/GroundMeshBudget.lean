import HBL.TypeIIDynamicSelection.GalerkinSingleMesh
import HBL.TypeIIDynamicSelection.StationaryCheckpointBand
import HBL.TypeIIDynamicSelection.QuadraticPhysicalPotential

/-! An energy neighborhood at each fixed resolution transfers a common
all-resolution sixth-moment budget from the stationary bubble. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace HBL.TypeIIDynamicSelection.GroundMeshBudget
open HBL.Modulation TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit
open QuadraticBubbleCoordinate QuadraticCriticalDilation QuadraticPhysicalPotential
open GalerkinRadialDifferences SecantCoarsening GalerkinSingleMesh

private theorem secant_bubble {l r h : ℝ} (hl : 0<l) (hr : 0<r) (hh : 0<h) :
    ‖secant (rayField (ground hl)) h r‖ ≤ (l*Real.sqrt l)/(1+(l*r)^2) := by
  let A := Real.sqrt (1+(l*r)^2)
  let B := Real.sqrt (1+(l*(r+h))^2)
  have ha : 0<A := by dsimp [A]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have aa : A^2=1+(l*r)^2 := Real.sq_sqrt (by positivity)
  have bb : B^2=1+(l*(r+h))^2 := Real.sq_sqrt (by positivity)
  have ab : A≤B := Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ (mul_nonneg hl.le hr.le)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh.le) hl.le) 2) 1)
  have la : l*r≤A := by apply (sq_le_sq₀ (by positivity) ha.le).mp; rw [aa]; linarith
  have lb : l*(r+h)≤B := by apply (sq_le_sq₀ (by positivity) hb.le).mp; rw [bb]; linarith
  have uf {x : ℝ} (hx : 0<x) : rayField (ground hl) x=(Real.sqrt l*bubble (l*x):ℝ) := by
    rw [rayField,ground_primitive hl hx]
    unfold bubbleMassField
    push_cast
    field_simp [show (x:ℂ)≠0 by exact_mod_cast hx.ne']
  have eq : secant (rayField (ground hl)) h r=
      ((Real.sqrt l*(B⁻¹-A⁻¹)/h:ℝ):ℂ) := by
    rw [secant,uf (add_pos hr hh),uf hr]
    dsimp [A,B,bubble]
    push_cast
    ring
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hh,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ ha ab)),neg_sub,←aa]
  have diff : (A⁻¹-B⁻¹)*(A*B*(A+B))=l^2*h*(2*r+h) := by
    have clean : (A⁻¹-B⁻¹)*(A*B)=B-A := by field_simp
    calc
      _ = ((A⁻¹-B⁻¹)*(A*B))*(A+B) := by ring
      _ = B^2-A^2 := by rw [clean]; ring
      _ = _ := by rw [bb,aa]; ring
  have hdiff : (A⁻¹-B⁻¹)/h≤l/(A*B) := by
    apply (div_le_div_iff₀ hh (mul_pos ha hb)).2
    apply (mul_le_mul_iff_of_pos_right (add_pos ha hb)).mp
    calc
      _ = (A⁻¹-B⁻¹)*(A*B*(A+B)) := by ring
      _ = l^2*h*(2*r+h) := diff
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add la lb) (mul_nonneg hl.le hh.le)]
  calc
    _ = Real.sqrt l*((A⁻¹-B⁻¹)/h) := by ring
    _ ≤ Real.sqrt l*(l/(A*B)) := mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt l*(l/A^2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hl.le (sq_pos_of_pos ha) (by simpa only [pow_two] using mul_le_mul_of_nonneg_left ab ha.le))
      (Real.sqrt_nonneg _)
    _ = _ := by ring

private theorem slope_bound (q : RayL2) (j : ℕ) {r : ℝ} (hr : r∈annulus j) :
    ‖slopeSample q j r‖ ≤ 2*‖secant (rayField q) (mesh j) r‖ := by
  have hh : 0<mesh j := by unfold mesh; positivity
  have rp := hh.trans_le hr.1
  rw [slope_secant _ _ rp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ rp).2 (by linarith [hr.1])) (norm_nonneg _)

private theorem perturb_bound (q : RayL2) (j : ℕ) {r : ℝ} (hr : r∈annulus j) :
    ‖slopeSample q j r‖ ≤ 4*‖q‖/(mesh j*Real.sqrt (mesh j)) := by
  let h := mesh j
  have hp : 0<h := by unfold h mesh; positivity
  have f (x : ℝ) (hx : h≤x) : ‖rayField q x‖ ≤ ‖q‖/Real.sqrt h := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).2
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hp.le]
    nlinarith only [field_sq_bound (le_refl ‖q‖) (hp.trans_le hx),
      mul_le_mul_of_nonneg_right hx (sq_nonneg ‖rayField q x‖)]
  have sub := (norm_sub_le (rayField q (r+h)) (rayField q r)).trans
    (add_le_add (f (r+h) (hr.1.trans (le_add_of_nonneg_right hp.le))) (f r hr.1))
  apply (slope_bound q j hr).trans
  unfold secant
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
  calc
    _ ≤ 2*((‖q‖/Real.sqrt h+‖q‖/Real.sqrt h)/h) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sub hp.le) (by norm_num)
    _ = _ := by dsimp [h]; ring

private theorem slope_sub (q a : RayL2) (j : ℕ) (r : ℝ) :
    slopeSample (q-a) j r=slopeSample q j r-slopeSample a j r := by
  unfold slopeSample rayField
  simp only [primitive_sub,sub_div,smul_sub]
  abel

/-- The precision may depend on the chosen mesh. The resulting cost is the
same for all meshes, with the critical dilation exponent six. -/
theorem neighborhood {l : ℝ} (hl : 0<l) (j : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ q : RayL2, ‖q-ground hl‖<δ →
      sampledSixth q j≤ENNReal.ofReal (4096*Real.pi*l^6) := by
  let h := mesh j
  let R : ℝ := j+1
  let D := 1+(l*R)^2
  let U := l*Real.sqrt l
  have hh : 0<h := by unfold h mesh; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hU : 0<U := mul_pos hl (Real.sqrt_pos.mpr hl)
  let δ := (U/D)*(h*Real.sqrt h)/4
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro q hq
  let F := fun r : ℝ => (4096*l^7)*(1+(l*r)^2)⁻¹
  have intF : Integrable F volume := (integrable_inv_one_add_sq.comp_mul_left' hl.ne').const_mul _
  have F0 (r : ℝ) : 0≤F r := by dsimp [F]; positivity
  have I : (∫r, F r) = 4096*Real.pi*l^6 := by
    change (∫r, (4096*l^7)*(fun x : ℝ => (1+x^2)⁻¹) (l*r))=_
    rw [integral_const_mul,Measure.integral_comp_mul_left,integral_univ_inv_one_add_sq,
      abs_of_pos (inv_pos.mpr hl),smul_eq_mul]
    field_simp
    ring
  have row (r : ℝ) (hr : r∈annulus j) : r^2*‖slopeSample q j r‖^6≤F r := by
    have rp := hh.trans_le hr.1
    let B := 1+(l*r)^2
    have bp : 0<B := by dsimp [B]; positivity
    have bd : B≤D := add_le_add_left (pow_le_pow_left₀ (mul_nonneg hl.le rp.le)
      (mul_le_mul_of_nonneg_left hr.2 hl.le) 2) 1
    have small := perturb_bound (q-ground hl) j hr
    rw [slope_sub] at small
    have se : ‖slopeSample q j r-slopeSample (ground hl) j r‖≤U/B := by
      apply small.trans
      calc
        _ ≤ 4*δ/(h*Real.sqrt h) := div_le_div_of_nonneg_right (by linarith only [hq.le]) (by positivity)
        _ = U/D := by dsimp [δ]; field_simp
        _ ≤ U/B := div_le_div_of_nonneg_left hU.le bp bd
    have a := (slope_bound (ground hl) j hr).trans
      (mul_le_mul_of_nonneg_left (secant_bubble hl rp hh) (by norm_num))
    have nb : ‖slopeSample q j r‖≤4*U/B := by
      have tri := norm_add_le (slopeSample q j r-slopeSample (ground hl) j r) (slopeSample (ground hl) j r)
      rw [sub_add_cancel] at tri
      change ‖slopeSample (ground hl) j r‖≤2*(U/B) at a
      rw [mul_div_assoc]
      linarith [div_nonneg hU.le bp.le]
    have big : (l*r)^2≤B^5 := by
      have b1 : 1≤B := by dsimp [B]; linarith [sq_nonneg (l*r)]
      exact (show (l*r)^2≤B by dsimp [B]; linarith).trans (by simpa using pow_le_pow_right₀ b1 (by decide : 1≤5))
    have UU : U^6=l^9 := by
      dsimp [U]
      rw [mul_pow,show (Real.sqrt l)^6=((Real.sqrt l)^2)^3 by ring,Real.sq_sqrt hl.le]
      ring
    calc
      _ ≤ r^2*(4*U/B)^6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nb 6) (sq_nonneg _)
      _ = 4096*l^7*((l*r)^2/B^6) := by rw [div_pow,mul_pow,UU]; ring
      _ ≤ 4096*l^7*(B^5/B^6) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right big (by positivity)) (by positivity)
      _ = F r := by change _=4096*l^7*B⁻¹; field_simp
  change (∫⁻ r in Ioi (0:ℝ), (annulus j).indicator (fun x => ENNReal.ofReal (x^2*‖slopeSample q j x‖^6)) r)≤_
  calc
    _ ≤ ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (F r) := by
      apply lintegral_mono
      intro r
      by_cases hr : r∈annulus j
      · rw [indicator_of_mem hr]
        exact ENNReal.ofReal_le_ofReal (row r hr)
      · simp [indicator_of_notMem hr]
    _ ≤ ∫⁻ r, ENNReal.ofReal (F r) := setLIntegral_le_lintegral _ _
    _ = _ := by rw [←ofReal_integral_eq_lintegral_ofReal intF (Eventually.of_forall F0),I]

theorem all_mesh_ground_bound {l : ℝ} (hl : 0<l) (j : ℕ) :
    sampledSixth (ground hl) j≤ENNReal.ofReal (4096*Real.pi*l^6) := by
  obtain ⟨δ,hδ,near⟩ := neighborhood hl j
  exact near _ (by simpa using hδ)

#print axioms neighborhood
#print axioms all_mesh_ground_bound
end HBL.TypeIIDynamicSelection.GroundMeshBudget
