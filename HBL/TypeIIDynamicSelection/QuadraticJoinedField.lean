import HBL.TypeIIDynamicSelection.QuadraticPhaseProfile
import HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation

/-! A single real and imaginary matched field, including the outer time
correction and the central moment of its own reference density. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticJoinedField
open HBL.Modulation.Monopole
open QuadraticTerminalRadiation QuadraticCentralPotential QuadraticPhaseProfile
open ConformalRadialPairing (W)

def lap (f : ℝ → ℝ) (r : ℝ) := deriv (deriv f) r+(2/r)*deriv f r
def P₀ (δ d : ℝ) := radialHartreePotential (fun r => radiation δ d r^4)
def D (δ d r : ℝ) := lap (radiation δ d) r+P₀ δ d r*radiation δ d r^3
def H (δ d r : ℝ) := D δ d r-1/r
def K (δ d r : ℝ) := -(lap (D δ d) r+P₀ δ d r*radiation δ d r^2*D δ d r)/2
def radius (τ : ℝ) := Real.sqrt ((3*τ^3)⁻¹)
def outer (τ r : ℝ) := 1-cutoff (4*radius τ) r
def q (τ δ d r : ℝ) := τ^2*outer τ r*H δ d (τ^2*r)
def w (τ d r : ℝ) := τ^2*(6*d)*(1-cutoff (radius τ) r-outer τ r)
def G (τ δ d r : ℝ) := W r+q τ δ d r
def Y (τ δ d r : ℝ) := τ*radiation δ d (τ^2*r) + 2*τ^3*cutoff (radius τ) r*J r
  +τ^3*outer τ r*K δ d (τ^2*r)
def mass (τ δ d : ℝ) := centralMoment (fun r =>
  ‖((G τ δ d r : ℂ) + Complex.I*(Y τ δ d r : ℂ))‖^4-W r^4)
def realPart (X T : ℝ → ℝ) (τ δ d r : ℝ) := G τ δ d r+
  mass τ δ d*cutoff (radius τ) r*X r+(mass τ δ d)^2*cutoff (radius τ) r*T r+w τ d r
def U (X T : ℝ → ℝ) (τ δ d r : ℝ) : ℂ := (realPart X T τ δ d r : ℂ)+Complex.I*(Y τ δ d r : ℂ)

private theorem inner_cut {R r : ℝ} (hR : 0<R) (hr : 0≤r) (hs : r≤R) : cutoff R r=1 := by
  simp [cutoff,abs_of_nonneg hr,Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one hR).mpr hs))]
private theorem outer_cut {R r : ℝ} (hR : 0<R) (hs : 2*R≤r) : cutoff R r=0 := by
  have h : 1≤r/R-1 := by linarith [(le_div_iff₀ hR).mpr hs]
  simp [cutoff,abs_of_pos (show 0<r by linarith),Real.smoothTransition.one_of_one_le h]
private theorem rpos {τ : ℝ} (ht : 0<τ) : 0<radius τ := by unfold radius; positivity

/-- Both components of the same approximate field agree identically with the
uncut core up to the quadratic physical radiation term. -/
theorem inner_identity (X T : ℝ → ℝ) {τ δ d r : ℝ} (ht : 0<τ) (hδ : 0<δ)
    (hr : 0≤r) (hR : r≤radius τ) (hin : τ^2*r≤δ) :
    U X T τ δ d r = ((W r+mass τ δ d*X r+(mass τ δ d)^2*T r : ℝ):ℂ)+
      Complex.I*((2*τ^3*B r+d*τ^5*r^2 : ℝ):ℂ) := by
  have h4 := inner_cut (show 0<4*radius τ by linarith [rpos ht]) hr (show r≤4*radius τ by linarith [rpos ht])
  have h := inner_cut (rpos ht) hr hR
  have hrad := inner_cut hδ (mul_nonneg (sq_nonneg _) hr) hin
  simp only [U,realPart,G,q,w,Y,outer,h,h4,radiation,hrad,J]
  push_cast
  ring

private theorem exterior_D {δ d x : ℝ} (hδ : 0<δ) (hx : 2*δ<x) : D δ d x=0 := by
  have h0 : EqOn (radiation δ d) 0 (Ioi (2*δ)) := fun r hr => by
    simp [radiation,outer_cut hδ (show 2*δ<r from hr).le]
  have h1 := h0.deriv isOpen_Ioi
  have h2 := h1.deriv isOpen_Ioi
  have hi : x∈Ioi (2*δ) := hx
  simp [D,lap,h0 hi,h1 hi,h2 hi]
private theorem exterior_K {δ d x : ℝ} (hδ : 0<δ) (hx : 2*δ<x) : K δ d x=0 := by
  have h0 : EqOn (D δ d) 0 (Ioi (2*δ)) := fun _ hr => exterior_D hδ hr
  have h1 := h0.deriv isOpen_Ioi
  have h2 := h1.deriv isOpen_Ioi
  have hi : x∈Ioi (2*δ) := hx
  simp [K,lap,h0 hi,h1 hi,h2 hi]

/-- On the exterior region the true time-corrected radiation vanishes and
the outer real correction cancels the full Coulomb tail of the bubble. -/
theorem exterior_identity (X T : ℝ → ℝ) {τ δ d r : ℝ} (ht : 0<τ) (hδ : 0<δ)
    (hR : 8*radius τ≤r) (hout : 2*δ<τ^2*r) :
    U X T τ δ d r = ((W r-1/r:ℝ):ℂ) := by
  have h4 := outer_cut (show 0<4*radius τ by linarith [rpos ht]) (show 2*(4*radius τ)≤r by linarith)
  have h := outer_cut (rpos ht) (show 2*radius τ≤r by linarith [rpos ht])
  have hr : 0<r := by linarith [rpos ht]
  simp only [U,realPart,G,q,w,Y,outer,h,h4,radiation,outer_cut hδ hout.le,
    exterior_K hδ hout,H,exterior_D hδ hout]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne',Complex.ofReal_ne_zero.mpr hr.ne']
  ring

theorem radiation_lap {δ d x : ℝ} (hδ : 0<δ) (hx : 0<x) (hin : x<δ) :
    lap (radiation δ d) x=1/x+6*d := by
  let p := fun r : ℝ => r/2+d*r^2
  have h : EqOn (radiation δ d) p (Ioo 0 δ) := fun r hr => by
    simp [radiation,inner_cut hδ hr.1.le hr.2.le,p]
  have first (r : ℝ) : HasDerivAt p (1/2+2*d*r) r := by
    apply (((hasDerivAt_id r).div_const 2).add (((hasDerivAt_id r).pow 2).const_mul d)).congr_deriv
    dsimp; ring
  have hder : deriv p = fun r => 1/2+2*d*r := funext (fun r => (first r).deriv)
  have dd := ((hasDerivAt_id x).const_mul (2*d)).const_add (1/2)
  change HasDerivAt (fun r:ℝ => 1/2+2*d*r) (2*d*1) x at dd
  unfold lap
  rw [((h.deriv isOpen_Ioo).deriv isOpen_Ioo) ⟨hx,hin⟩,(h.deriv isOpen_Ioo) ⟨hx,hin⟩,hder,dd.deriv]
  dsimp; field_simp; ring

/-- The central constant in the real joining term agrees with the ordinary
radial Laplacian of the selected physical radiation. -/
theorem central_H {δ d x : ℝ} (hδ : 0<δ) (hx : 0<x) (hin : x<δ) :
    H δ d x=6*d+P₀ δ d x*radiation δ d x^3 := by
  rw [H,D,radiation_lap hδ hx hin]; ring

def physicalError (X T : ℝ → ℝ) (τ δ d ρ : ℝ) : ℂ :=
  (τ⁻¹ : ℝ) * U X T τ δ d (ρ/τ^2) - ((τ⁻¹*W (ρ/τ^2):ℝ):ℂ)
    - Complex.I*(radiation δ d ρ:ℂ)

/-- The matched field has the physical energy-error boundary condition at
infinity required for integration by parts in radial energy coordinates. -/
theorem physical_boundary (X T : ℝ → ℝ) {τ δ : ℝ} (ht : 0<τ) (hδ : 0<δ) (d : ℝ) :
    Tendsto (fun ρ => ρ*‖physicalError X T τ δ d ρ‖^2) atTop (𝓝 0) := by
  have tau2 : 0<τ^2 := sq_pos_of_pos ht
  have e : (fun ρ => ρ*‖physicalError X T τ δ d ρ‖^2) =ᶠ[atTop] fun ρ => τ^2*ρ⁻¹ := by
    filter_upwards [eventually_gt_atTop (max (8*radius τ*τ^2) (2*δ))] with ρ hρ
    have hR := (le_max_left _ _).trans_lt hρ
    have hout := (le_max_right _ _).trans_lt hρ
    have pos : 0<ρ := by linarith
    have hr := (le_div_iff₀ tau2).mpr hR.le
    have ee : τ^2*(ρ/τ^2)=ρ := by field_simp
    have ex := exterior_identity X T (d:=d) ht hδ hr (ee.symm ▸ hout)
    have eq : physicalError X T τ δ d ρ = ((-(τ/ρ):ℝ):ℂ) := by
      rw [physicalError,ex,radiation,outer_cut hδ hout.le]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ht.ne',Complex.ofReal_ne_zero.mpr pos.ne']
      ring
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg ht.le pos.le)]
    field_simp
  have lim : Tendsto (fun ρ : ℝ => τ^2*ρ⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=τ^2)).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  exact lim.congr' e.symm

/-- Continuous stationary profiles at the origin give the other physical
energy-error boundary condition for this specific joined field. -/
theorem physical_origin (X T : ℝ → ℝ) {τ δ d : ℝ} (ht : 0<τ) (hδ : 0<δ)
    (hX : ContinuousWithinAt X (Ici 0) 0) (hT : ContinuousWithinAt T (Ici 0) 0) :
    ContinuousWithinAt (fun ρ => ρ*‖physicalError X T τ δ d ρ‖^2) (Ici 0) 0 := by
  let f := fun ρ : ℝ => (τ⁻¹:ℝ) *
    (((W (ρ/τ^2)+mass τ δ d*X (ρ/τ^2)+(mass τ δ d)^2*T (ρ/τ^2):ℝ):ℂ)+
      Complex.I*((2*τ^3*B (ρ/τ^2)+d*τ^5*(ρ/τ^2)^2:ℝ):ℂ)) -
    ((τ⁻¹*W (ρ/τ^2):ℝ):ℂ)-Complex.I*((ρ/2+d*ρ^2:ℝ):ℂ)
  have ht2 : 0<τ^2 := sq_pos_of_pos ht
  have cmp : ContinuousAt (fun ρ : ℝ => ρ/τ^2) 0 := by fun_prop
  have hmap : MapsTo (fun ρ : ℝ => ρ/τ^2) (Ici 0) (Ici 0) := fun _ h => div_nonneg h ht2.le
  have xcont : ContinuousWithinAt (fun ρ : ℝ => X (ρ/τ^2)) (Ici 0) 0 := by
    have h : ContinuousWithinAt X (Ici 0) ((0:ℝ)/τ^2) := by simpa using hX
    exact ContinuousWithinAt.comp (f:=fun ρ : ℝ => ρ/τ^2) (x:=0) h cmp.continuousWithinAt hmap
  have tcont : ContinuousWithinAt (fun ρ : ℝ => T (ρ/τ^2)) (Ici 0) 0 := by
    have h : ContinuousWithinAt T (Ici 0) ((0:ℝ)/τ^2) := by simpa using hT
    exact ContinuousWithinAt.comp (f:=fun ρ : ℝ => ρ/τ^2) (x:=0) h cmp.continuousWithinAt hmap
  have wcont : Continuous W := by unfold W; fun_prop (disch := intro x; positivity)
  have cw : ContinuousWithinAt (fun ρ : ℝ => W (ρ/τ^2)) (Ici 0) 0 :=
    (wcont.continuousAt.comp cmp).continuousWithinAt
  have cb : ContinuousWithinAt (fun ρ : ℝ => B (ρ/τ^2)) (Ici 0) 0 :=
    (profile_origin.2.continuousAt.comp cmp).continuousWithinAt
  have cast (g : ℝ → ℝ) (h : ContinuousWithinAt g (Ici 0) 0) :
      ContinuousWithinAt (fun x => (g x:ℂ)) (Ici 0) 0 :=
    Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h
  have fc : ContinuousWithinAt f (Ici 0) 0 := by
    unfold f
    apply ContinuousWithinAt.sub
    · apply ContinuousWithinAt.sub
      · apply continuousWithinAt_const.mul
        apply ContinuousWithinAt.add
        · apply cast; exact (cw.add (continuousWithinAt_const.mul xcont)).add (continuousWithinAt_const.mul tcont)
        · apply continuousWithinAt_const.mul
          apply cast; exact (continuousWithinAt_const.mul cb).add (continuousWithinAt_const.mul (cmp.continuousWithinAt.pow 2))
      · apply cast; exact continuousWithinAt_const.mul cw
    · apply continuousWithinAt_const.mul
      apply cast; fun_prop
  have e : physicalError X T τ δ d =ᶠ[𝓝[Ici 0] 0] f := by
    have hV : 0 < radius τ*τ^2 := mul_pos (rpos ht) ht2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hV),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ρ hp hR hI
    have hρ : 0≤ρ := hp
    have eq : τ^2*(ρ/τ^2)=ρ := by field_simp
    have inner := inner_identity X T (d:=d) ht hδ (div_nonneg hρ ht2.le)
      ((div_le_iff₀ ht2).2 (show ρ<radius τ*τ^2 from hR).le) (eq.symm ▸ (show ρ<δ from hI).le)
    simp only [physicalError,inner,f,radiation,inner_cut hδ hρ (show ρ<δ from hI).le,one_mul]
  have cont : ContinuousWithinAt (physicalError X T τ δ d) (Ici 0) 0 :=
    fc.congr_of_eventuallyEq e (e.eq_of_nhdsWithin (by simp))
  exact continuousWithinAt_id.mul (cont.norm.pow 2)

#print axioms physical_origin
#print axioms physical_boundary
#print axioms central_H
#print axioms inner_identity
#print axioms exterior_identity
end HBL.TypeIIDynamicSelection.QuadraticJoinedField
