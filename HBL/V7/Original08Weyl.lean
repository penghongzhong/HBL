import HBL.V7.Original18Corrected
import HBL.WeightedVolterraOperator
import HBL.V7.KernelAudit
import HBL.V7.Original19PhysicalFamily

/-! Weyl sequences for the two actual half-line perturbations.
The multiplier is compact on energy bounded sets by a Volterra factorization. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item08
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Original18Corrected

abbrev X := RealL2 halfLineMeasure

def W : X →L[ℝ] X := weightChangeOperator 0 (by norm_num)

theorem W_apply (x : X) : (W x : ℝ → ℝ) =ᵐ[halfLineMeasure]
    fun r => (1+r^2)⁻¹ * x r := by
  simpa [weightChange, affineJapaneseWeight, W] using
    weightChangeOperator_ae 0 (by norm_num) x

def V : X →L[ℝ] X := (3:ℝ) • (W.comp W)

theorem V_apply (x : X) : (V x : ℝ → ℝ) =ᵐ[halfLineMeasure]
    fun r => potential r * x r := by
  filter_upwards [Lp.coeFn_smul (3:ℝ) (W (W x)),W_apply (W x),W_apply x] with r hs h k
  change ((3:ℝ) • W (W x) : X) r = _
  rw [hs,Pi.smul_apply,smul_eq_mul,h,k]
  unfold potential
  rw [div_eq_mul_inv,← inv_pow]
  ring

structure Dirichlet where
  dom : Set X
  A : X → X
  D : X → X
  primitive : ∀ x ∈ dom, (x : ℝ → ℝ) =ᵐ[halfLineMeasure]
    fun r => ∫ s in Ioo (0:ℝ) r, (D x) s
  energy : ∀ x ∈ dom, ‖D x‖ ^ 2 = ⟪x,A x⟫

def weyl (d : Dirichlet) (B : X →L[ℝ] X) : Set ℝ :=
  {t | ∃ x : ℕ → X, (∀ n, x n ∈ d.dom) ∧ (∀ n, ‖x n‖ = 1) ∧
    (∀ y : X, Tendsto (fun n => ⟪y,x n⟫) atTop (𝓝 0)) ∧
    Tendsto (fun n => d.A (x n) - B (x n) - t • x n) atTop (𝓝 0)}

theorem volterra (d : Dirichlet) {x : X} (hx : x ∈ d.dom) :
    W x = weightedVolterraOperator (d.D x) := by
  apply Lp.ext
  filter_upwards [d.primitive x hx, W_apply x,
    weightedVolterraOperator_ae_pointwise (d.D x)] with r h a b
  rw [a,b,h]

theorem images (d : Dirichlet) (a b : ℝ) (K : ℝ) :
    ∃ S : Set X, IsCompact S ∧ ∀ x ∈ d.dom, ‖x‖ = 1 → ‖d.D x‖ ≤ K →
      (a • V + b • hartreeKernelOperator : X →L[ℝ] X) x ∈ S := by
  obtain ⟨P,hP,p⟩ := weightedVolterraOperator_compact.image_closedBall_subset_compact K
  obtain ⟨Q,hQ,q⟩ := hartreeKernelOperator_compact.image_closedBall_subset_compact 1
  let F := fun z : X × X => a • ((3:ℝ) • W z.1) + b • z.2
  refine ⟨F '' (P ×ˢ Q), (hP.prod hQ).image (by unfold F; fun_prop), ?_⟩
  intro x hx hn hk
  refine ⟨(W x,hartreeKernelOperator x), ⟨?_,?_⟩, rfl⟩
  · exact p ⟨d.D x,by simpa using hk,(volterra d hx).symm⟩
  · exact q ⟨x,by simp [hn],rfl⟩

lemma boundedD (d : Dirichlet) (B : X →L[ℝ] X) {t : ℝ} {x : ℕ → X}
    (hx : ∀ n, x n ∈ d.dom) (hn : ∀ n, ‖x n‖ = 1)
    (he : Tendsto (fun n => d.A (x n) - B (x n) - t • x n) atTop (𝓝 0)) :
    ∃ K : ℝ, ∀ n, ‖d.D (x n)‖ ≤ K := by
  obtain ⟨C,hC⟩ := he.norm.bddAbove_range
  refine ⟨C + |t| + ‖B‖ + 1, fun n => ?_⟩
  have hb : ‖B (x n)‖ ≤ ‖B‖ := by simpa [hn n] using B.le_opNorm (x n)
  have ht : ‖t • x n‖ = |t| := by rw [norm_smul,hn,Real.norm_eq_abs,mul_one]
  have h0 : ‖d.A (x n) - B (x n) - t • x n‖ ≤ C := hC ⟨n,rfl⟩
  have ha : ‖d.A (x n)‖ ≤ C + |t| + ‖B‖ := by
    have h := norm_add_le (d.A (x n) - B (x n) - t • x n) (t • x n)
    rw [sub_add_cancel,ht] at h
    have h' := norm_add_le (d.A (x n) - B (x n)) (B (x n))
    rw [sub_add_cancel] at h'
    linarith
  have h2 : ‖d.D (x n)‖^2 ≤ ‖d.A (x n)‖ := by
    rw [d.energy _ (hx n)]
    simpa [hn n] using real_inner_le_norm (x n) (d.A (x n))
  nlinarith [sq_nonneg (‖d.D (x n)‖ - 1)]

lemma zero_subseq {x : ℕ → X} (hw : ∀ y : X, Tendsto (fun n => ⟪y,x n⟫) atTop (𝓝 0))
    (Q : X →L[ℝ] X) {S : Set X} (hc : IsCompact S) (hs : ∀ n, Q (x n) ∈ S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => Q (x (φ n))) atTop (𝓝 0) := by
  obtain ⟨y,_,φ,hm,hy⟩ := hc.tendsto_subseq hs
  have h : Tendsto (fun n => ⟪y, Q (x (φ n))⟫) atTop (𝓝 ⟪y,y⟫) :=
    tendsto_const_nhds.inner hy
  simp_rw [← ContinuousLinearMap.adjoint_inner_left] at h
  have hz := tendsto_nhds_unique h ((hw _).comp hm.tendsto_atTop)
  have ey : y = 0 := inner_self_eq_zero.mp hz
  exact ⟨φ,hm,ey ▸ hy⟩

theorem perturb (d : Dirichlet) (a b : ℝ) :
    weyl d (a • V + b • hartreeKernelOperator) = weyl d 0 := by
  let Q := a • V + b • hartreeKernelOperator
  have transfer (B C : X →L[ℝ] X) (σ : ℝ) (hσ : B-C = σ • Q) :
      weyl d B ⊆ weyl d C := by
    rintro t ⟨x,hx,hn,hw,he⟩
    obtain ⟨K,hK⟩ := boundedD d B hx hn he
    obtain ⟨S,hS,hf⟩ := images d a b K
    obtain ⟨φ,hm,hφ⟩ := zero_subseq hw Q hS (fun n => hf _ (hx n) (hn n) (hK n))
    refine ⟨x ∘ φ,fun n => hx _,fun n => hn _,fun y => (hw y).comp hm.tendsto_atTop,?_⟩
    have h := (he.comp hm.tendsto_atTop).add (hφ.const_smul σ)
    rw [smul_zero,add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [← smul_apply,← hσ,sub_apply]
    abel
  exact Set.Subset.antisymm (transfer Q 0 1 (by simp)) (transfer 0 Q (-1) (by
    ext1 y
    change (0:X) - Q y = (-1:ℝ) • Q y
    rw [zero_sub, neg_smul, one_smul]))

#print axioms W_apply
#print axioms V_apply
#print axioms volterra
#print axioms images
#print axioms boundedD
#print axioms zero_subseq
#print axioms perturb
end HBL.V7.Item08

/-! The only spectral datum used is the free transform on bounded frequency
intervals. Construct singular sequences in disjoint windows, including zero. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace
namespace HBL.V7.Item08
open HBL.Modulation.AffineTail

def Window (a b : ℝ) (f : X) : Prop := ∀ᵐ r ∂halfLineMeasure, r ∉ Ioc a b → f r = 0

def Diagonalizes (d : Dirichlet) (F : X ≃ₗᵢ[ℝ] X) : Prop :=
  ∀ (a b : ℝ), 0 < a → a < b → ∀ f : X, Window a b f →
    F.symm f ∈ d.dom ∧
      ∀ᵐ r ∂halfLineMeasure, (F (d.A (F.symm f))) r = r^2 * f r

theorem window_unit {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ f : X, ‖f‖ = 1 ∧ Window a b f := by
  have hm : halfLineMeasure (Ioc a b) = ENNReal.ofReal (b-a) := by
    rw [halfLineMeasure,Measure.restrict_apply measurableSet_Ioc,
      show Ioc a b ∩ Ioi (0:ℝ) = Ioc a b from inter_eq_left.mpr (fun _ h => ha.trans h.1),Real.volume_Ioc]
  have hfin : halfLineMeasure (Ioc a b) ≠ ∞ := by rw [hm]; exact ENNReal.ofReal_ne_top
  let g : X := indicatorConstLp 2 measurableSet_Ioc hfin (1:ℝ)
  have hpos : 0 < ‖g‖ := by
    unfold g
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),measureReal_def,hm,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),norm_one,one_mul]
    exact Real.rpow_pos_of_pos (sub_pos.mpr hab) _
  refine ⟨‖g‖⁻¹ • g,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hpos.ne']
  · have hh : Window a b g := indicatorConstLp_coeFn_notMem
    unfold Window at *
    filter_upwards [hh,Lp.coeFn_smul ‖g‖⁻¹ g] with r h hs hr
    rw [hs,Pi.smul_apply,h hr,smul_zero]

lemma window_orth {a b c e : ℝ} {f g : X} (hf : Window a b f)
    (hg : Window c e g) (h : e ≤ a) : ⟪f,g⟫ = 0 := by
  rw [L2.inner_def]
  have hz : (fun r => ⟪f r,g r⟫) =ᵐ[halfLineMeasure] fun _ => (0:ℝ) := by
    filter_upwards [hf,hg] with r h1 h2
    by_cases hr : r ∈ Ioc a b
    · have hn : r ∉ Ioc c e := fun hh => (not_lt_of_ge (hh.2.trans h)) hr.1
      rw [h2 hn,inner_zero_right]
    · rw [h1 hr,inner_zero_left]
  rw [integral_congr_ae hz,integral_zero]

theorem packet_bound {d : Dirichlet} {F : X ≃ₗᵢ[ℝ] X} (hF : Diagonalizes d F)
    {r a b : ℝ} (hr : 0 ≤ r) (ha : r < a) (hab : a < b)
    {f : X} (hn : ‖f‖ = 1) (hf : Window a b f) :
    F.symm f ∈ d.dom ∧ ‖d.A (F.symm f) - r^2 • F.symm f‖ ≤ b^2-r^2 := by
  obtain ⟨h,he⟩ := hF a b (hr.trans_lt ha) hab f hf
  refine ⟨h,?_⟩
  rw [← F.norm_map,map_sub,map_smul,F.apply_symm_apply]
  suffices ‖F (d.A (F.symm f)) - r^2 • f‖ ≤ (b^2-r^2) * ‖f‖ by simpa [hn] using this
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he,hf,Lp.coeFn_sub (F (d.A (F.symm f))) (r^2 • f),
    Lp.coeFn_smul (r^2) f] with t ht hfr hsub hsm
  rw [hsub,Pi.sub_apply,hsm,Pi.smul_apply,smul_eq_mul,ht,← sub_mul,norm_mul]
  by_cases hm : t ∈ Ioc a b
  · have ht0 := ha.trans hm.1
    have ht1 := hm.2
    rw [Real.norm_of_nonneg (show 0 ≤ t^2-r^2 by nlinarith)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  · simp [hfr hm]

theorem weak_orth {x : ℕ → X} (h : Orthonormal ℝ x) (y : X) :
    Tendsto (fun n => ⟪y,x n⟫) atTop (𝓝 0) := by
  have ha := (h.inner_products_summable y).tendsto_atTop_zero.sqrt
  rw [Real.sqrt_zero] at ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact ha.congr' (Eventually.of_forall fun n => by
    simp only [Real.sqrt_sq (norm_nonneg _), real_inner_comm (x n) y])

theorem free (d : Dirichlet) (F : X ≃ₗᵢ[ℝ] X) (hF : Diagonalizes d F) :
    weyl d 0 = Ici 0 := by
  ext t
  constructor
  · rintro ⟨x,hx,hn,_,he⟩
    have he' : Tendsto (fun n => ‖d.A (x n) - (0 : X →L[ℝ] X) (x n) - t • x n‖)
        atTop (𝓝 0) := by simpa only [norm_zero] using he.norm
    have ht : -t ≤ 0 := by
      apply ge_of_tendsto he'
      filter_upwards with n
      have hi := real_inner_le_norm (x n) (d.A (x n) - t • x n)
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,← d.energy _ (hx n)] at hi
      simp only [zero_apply,sub_zero]
      nlinarith [sq_nonneg (‖d.D (x n)‖)]
    exact neg_nonpos.mp ht
  · intro ht
    let r := Real.sqrt t
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2 = t := Real.sq_sqrt ht
    obtain ⟨b,hb,hpos,hlim⟩ := exists_seq_strictAnti_tendsto r
    have h (n : ℕ) := window_unit (hr.trans_lt (hpos (n+1))) (hb (Nat.lt_succ_self n))
    choose u hu hv using h
    let x := fun n => F.symm (u n)
    have hp (n : ℕ) := packet_bound hF hr (hpos (n+1)) (hb (Nat.lt_succ_self n)) (hu n) (hv n)
    have hx (n : ℕ) : ‖x n‖ = 1 := by simp [x,hu]
    have hlt {m n : ℕ} (hmn : m < n) : ⟪x m,x n⟫ = 0 := by
      unfold x
      rw [F.symm.inner_map_map]
      exact window_orth (hv m) (hv n) (hb.antitone hmn)
    have hO : Orthonormal ℝ x := by
      refine ⟨hx,?_⟩
      intro m n hne
      rcases lt_or_gt_of_ne hne with h|h
      · exact hlt h
      · rw [real_inner_comm]; exact hlt h
    refine ⟨x,fun n => (hp n).1,hx,weak_orth hO,?_⟩
    have hlim' := (hlim.pow 2).sub_const (r^2)
    rw [sub_self] at hlim'
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim'
    simpa only [zero_apply,sub_zero,← hr2,x] using (hp n).2

#print axioms window_unit
#print axioms packet_bound
#print axioms weak_orth
#print axioms free
end HBL.V7.Item08

/-! Conjugation with genuine Euclidean Lebesgue convolution for L² radial
representatives. The row integrability comes from the Hilbert--Schmidt bound. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item08
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Item19 HBL.V7.Item19RadialReturn HBL.V7.Item19PhysicalRieszRow

abbrev Space := EuclideanSpace ℝ (Fin 3)
def lift (a : ℝ → ℝ) (x : Space) := a ‖x‖ / ‖x‖
def minus (u : Space → ℝ) (x : Space) :=
  -Laplacian.laplacian u x - potential ‖x‖ * u x

lemma rowGeneric {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {k : α → α → ℝ} (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (k x) 2 μ := by
  have hmeas := hk.aestronglyMeasurable.prodMk_left
  have hint := hk.integrable_sq.prod_right_ae
  filter_upwards [hmeas, hint] with x hmx hix
  exact (memLp_two_iff_integrable_sq hmx).2 hix

lemma rowL2 : ∀ᵐ r ∂halfLineMeasure, MemLp (hartreeKernel r) 2 halfLineMeasure :=
  rowGeneric (k := hartreeKernel) hartreeKernel_memLp_two

lemma discard (a : ℝ → ℝ) (r : ℝ)
    (hi : Integrable (fun t => hartreeKernel r t*a t) halfLineMeasure) :
    Integrable (fun t => t * hartreeRadialLog r t * (bubble t^3 * (a t/t))) halfLineMeasure := by
  let C := 8*Real.pi*hartreeKappa*bubble r^3
  have hc : 0 < C := by unfold C hartreeKappa bubble; positivity
  let g := fun t => t * hartreeRadialLog r t * (bubble t^3 * (a t/t))
  have he : (fun t => hartreeKernel r t*a t) =ᵐ[halfLineMeasure] (fun t => C*g t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have h0 : 0 < t := ht
    unfold hartreeKernel C g hartreeRadialLog
    field_simp [h0.ne']
  exact (integrable_const_mul_iff (μ := halfLineMeasure)
    (isUnit_iff_ne_zero.mpr hc.ne') g).mp (hi.congr he)

lemma rep (f : X) {a : ℝ → ℝ} (ha : (f : ℝ → ℝ) =ᵐ[halfLineMeasure] a) (r : ℝ) :
    (∫ t, hartreeKernel r t*f t ∂halfLineMeasure) = nonlocalApply a r := by
  unfold nonlocalApply
  exact integral_congr_ae (ha.mono fun t ht => congrArg (hartreeKernel r t * ·) ht)

lemma op_row (f : X) : (hartreeKernelOperator f : ℝ → ℝ) =ᵐ[halfLineMeasure]
    fun r => ∫ t, hartreeKernel r t * f t ∂halfLineMeasure :=
  operator_toLp_ae_eq_integral hartreeKernel hartreeKernel_memLp_two f

theorem rows (f : X) {a : ℝ → ℝ} (ha : (f : ℝ → ℝ) =ᵐ[halfLineMeasure] a) :
    ∀ᵐ r ∂halfLineMeasure, IntegrableOn
      (fun t => t * hartreeRadialLog r t * (bubble t^3 * (a t/t))) (Ioi 0) ∧
      (hartreeKernelOperator f) r = nonlocalApply a r := by
  have ha2 : MemLp a 2 halfLineMeasure := (Lp.memLp f).ae_eq ha
  filter_upwards [rowL2,op_row f] with r h he
  exact ⟨discard a r (h.integrable_mul ha2),he.trans (rep f ha r)⟩

#print axioms rowGeneric
#print axioms rowL2
#print axioms discard
#print axioms rep
#print axioms op_row
def pair (d : Dirichlet) (f : X) (a : ℝ → ℝ) : Prop :=
  f ∈ d.dom ∧ Measurable a ∧ (f : ℝ → ℝ) =ᵐ[halfLineMeasure] a ∧
  (∀ t, 0 < t → DifferentiableAt ℝ a t) ∧
  ∀ᵐ r ∂halfLineMeasure, DifferentiableAt ℝ (deriv a) r ∧
    (d.A f) r = -deriv (deriv a) r

def conjugate (d : Dirichlet) (f : X) (a : ℝ → ℝ) : Prop :=
  ∀ᵐ x : Space, Integrable (fun y : Space => physicalHartreeKernel (y-x) *
    (bubble ‖y‖ ^ 3 * lift a y)) volume ∧
    ‖x‖ * minus (lift a) x = (d.A f - V f : X) ‖x‖ ∧
    ‖x‖ * cartesianRealOperator (lift a) x =
      (d.A f - ((3:ℝ) • V + hartreeKernelOperator : X →L[ℝ] X) f : X) ‖x‖

theorem physical {d : Dirichlet} {f : X} {a : ℝ → ℝ} (h : pair d f a) : conjugate d f a := by
  obtain ⟨_,hm,ha,hd,hdd⟩ := h
  have happ : ∀ᵐ r ∂halfLineMeasure, 0 < r ∧
      (d.A f - V f : X) r = hMinusApply a r ∧
      (d.A f - ((3:ℝ) • V + hartreeKernelOperator : X →L[ℝ] X) f : X) r = hPlusApply a r ∧
      DifferentiableAt ℝ (deriv a) r ∧
      IntegrableOn (fun t => t * hartreeRadialLog r t * (bubble t^3 * (a t/t))) (Ioi 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,ha,hdd,rows f ha,
      V_apply f,Lp.coeFn_sub (d.A f) (V f),Lp.coeFn_sub (d.A f)
      ((3:ℝ) • V f + hartreeKernelOperator f),Lp.coeFn_add ((3:ℝ) • V f) (hartreeKernelOperator f),
      Lp.coeFn_smul (3:ℝ) (V f)] with r hr h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨hr,?_,?_,h1.1,h2.1⟩
    · rw [h4,Pi.sub_apply,h1.2,h3,h0]; rfl
    · change (d.A f - ((3:ℝ) • V f + hartreeKernelOperator f) : X) r = _
      rw [h5,Pi.sub_apply,h6,Pi.add_apply,h7,Pi.smul_apply,smul_eq_mul,h1.2,h3,h0,h2.2]
      unfold hPlusApply
      ring
  filter_upwards [ae_physical_radius happ] with x hx
  obtain ⟨hr,hmin,hplus,hder,hrow⟩ := hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hr
  have hm' : Measurable (fun t => bubble t^3 * (a t/t)) := by
    unfold bubble
    fun_prop
  obtain ⟨hi,hp⟩ := physical_riesz_row x hx0 _ hm' hrow
  have hD (t : ℝ) (ht : 0 < t) := (div_radius_hasDerivAt a ht (hd t ht)).differentiableAt
  have hl : Laplacian.laplacian (lift a) x = deriv (deriv a) ‖x‖ / ‖x‖ :=
    (cartesian_laplacian_radial _ hD x hx0
      (div_radius_second_hasDerivAt a hd hr hder).differentiableAt).trans
      (radialLaplacian_div_radius a hd hr hder)
  refine ⟨hi,?_,?_⟩
  · rw [hmin]
    unfold minus hMinusApply
    rw [hl]
    unfold lift
    field_simp [hr.ne']
  · rw [hplus]
    unfold cartesianRealOperator hPlusApply
    rw [hl,nonlocal_radial_conjugacy a hr]
    unfold lift
    rw [hp]
    field_simp [hr.ne']

def completePair (d : Dirichlet) : Prop := ∀ f ∈ d.dom, ∃ a, pair d f a

theorem original08_corrected (d : Dirichlet) (F : X ≃ₗᵢ[ℝ] X)
    (hF : Diagonalizes d F) (hrep : completePair d) :
    (∀ f ∈ d.dom, ∃ a, pair d f a ∧ conjugate d f a) ∧
    (∀ (f : X), (hartreeKernelOperator f : ℝ → ℝ) =ᵐ[halfLineMeasure]
        fun r => ∫ t, hartreeKernel r t * f t ∂halfLineMeasure) ∧
    (∀ (b : HilbertBasis ℕ ℝ X), Summable (fun i => ‖hartreeKernelOperator (b i)‖ ^ 2) ∧
      (∑' i, ‖hartreeKernelOperator (b i)‖ ^ 2) ≤ ‖hartreeKernelL2‖ ^ 2) ∧
    IsCompactOperator hartreeKernelOperator ∧ IsSelfAdjoint hartreeKernelOperator ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r s : ℝ, 0 < r → 0 < s →
        2 * min r s ≤ max r s → |hartreeKernel r s| ≤
          C * (max r s)⁻¹ ^ 4 * min r s * (kernelBracket (min r s))⁻¹ ^ 3) ∧
    weyl d V = Ici 0 ∧ weyl d ((3:ℝ) • V + hartreeKernelOperator) = Ici 0 := by
  obtain ⟨_,_,_,hcompact,hself,_,C,hC,hsep,_⟩ := kernelShortManuscriptEnvironment_closed
  refine ⟨?_,operator_toLp_ae_eq_integral hartreeKernel hartreeKernel_memLp_two,
    hartree_real_HS,hcompact,hself,⟨C,hC,hsep⟩,?_,?_⟩
  · intro f hf
    obtain ⟨a,h⟩ := hrep f hf
    exact ⟨a,h,physical h⟩
  · have ht : (1:ℝ) • V + (0:ℝ) • hartreeKernelOperator = V := by
      ext1 y
      change (1:ℝ) • V y + (0:ℝ) • hartreeKernelOperator y = V y
      rw [one_smul,zero_smul,add_zero]
    exact ht ▸ (perturb d 1 0).trans (free d F hF)
  · simpa using (perturb d 3 1).trans (free d F hF)

#print axioms rows
#print axioms physical
#print axioms original08_corrected
end HBL.V7.Item08
