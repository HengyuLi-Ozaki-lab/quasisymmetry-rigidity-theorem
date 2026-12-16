import QSR.Release2.a3_divergence.divergence_estimate_local
import QSR.Release2.a3_product.spatial_gap

/-! Genuine fourth-order composition with no second factor estimate as a premise. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.RotationVariation QSR.ProductPhase
open QSR.FrontCarleman QSR.FrontCarleman.Smooth Set Metric
open scoped Topology ContDiff

theorem lap_support (f : Smooth) : tsupport (lap f).value⊆tsupport f.value := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra outside
  apply hx
  have gone (i : Fin 3) : D i (D i f) x=0 :=
    (not_mem_tsupport_iff_eventuallyEq.mp fun h => outside (derivative_support i f (derivative_support i (D i f) h))).self_of_nhds
  simp [lap,total_val,gone]

/-- The true Laplacian estimate on f and all its first derivatives and the
true lower-order-perturbed second factor estimate on Δf, with the very same
lambda and support region and with constants selected before all tests. -/
theorem local_full_product (A : MatrixField) (hs : Symmetric A) (S : Smooth) {y : V}
    (level : S y=0) (reg : 0<normSq (normal S y)) {c : ℝ} (cp : 0<c)
    (coercive : ∀ ξ : V,c*normSq ξ≤principal A y ξ) (b : VectorField) (q : Smooth)
    (requested : ℝ) :
    ∃ (lam : ℝ) (O : Set V) (C T : ℝ),requested≤lam ∧ 0<lam ∧ IsOpen O ∧ y∈O ∧ 0<C ∧ 1≤T ∧
      ∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ τ≥T,let φ := expScale (-lam) S
        fourthOrderEnergy τ φ f≤C*weighted τ φ (square (fullOperator A b q (lap f))) := by
  obtain ⟨L,_,second⟩ := local_full_estimate A hs S level reg cp coercive b q
  obtain ⟨lam,lg,lp,O₁,C₁,T₁,op₁,y₁,cp₁,tp₁,first⟩ := laplace_above S level reg (max requested L)
  obtain ⟨O₂,C₂,T₂,op₂,y₂,cp₂,_,factor⟩ := second lam ((le_max_right ..).trans lg)
  let O := O₁∩O₂
  refine ⟨lam,O,C₁*C₂,max T₁ T₂,(le_max_left ..).trans lg,lp,op₁.inter op₂,⟨y₁,y₂⟩,
    mul_pos cp₁ cp₂,tp₁.trans (le_max_left ..),?_⟩
  intro f fc supp τ ht
  have tl := (le_max_left T₁ T₂).trans ht
  have tr := (le_max_right T₁ T₂).trans ht
  have lc : CS (lap f) := CS_total fun i => CS_D (CS_D fc i) i
  exact compose_at_test (expScale (-lam) S) f O (fullOperator A b q) (zero_lt_one.trans_le (tp₁.trans tl))
    cp₁.le fc supp (fun z zc zs => first z zc (zs.trans inter_subset_left) τ tl)
    (factor (lap f) lc ((lap_support f).trans (supp.trans inter_subset_right)) τ tr)

private theorem energy_scale (s : ℝ) (v : V) : normSq (s • v)=s^2*normSq v := by
  simp only [normSq,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul];ring

private theorem strictly_coercive (A : MatrixField) (y : V) (pos : ∀ ξ : V,ξ≠0 → 0<principal A y ξ) :
    ∃ c>0,∀ ξ : V,c*normSq ξ≤principal A y ξ := by
  let sphere := Metric.sphere (0:V) 1
  have ne : sphere.Nonempty := by
    refine ⟨fun _ => 1,?_⟩
    simp [sphere,Metric.mem_sphere,dist_zero_right,pi_norm_const]
  have nn (v : V) (mem : v∈sphere) : v≠0 := by rintro rfl; simp [sphere] at mem
  have epos {v : V} (nz : v≠0) : 0<normSq v := by
    obtain ⟨i,hi⟩ : ∃ i,v i≠0 := by contrapose! nz; exact funext nz
    exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have pc : Continuous (fun v : V => principal A y v) := by unfold principal dot action; fun_prop
  have nc : Continuous (fun v : V => normSq v) := by unfold normSq; fun_prop
  let ratio := fun v : V => principal A y v/normSq v
  have cont : ContinuousOn ratio sphere := pc.continuousOn.div nc.continuousOn fun v hv => (epos (nn v hv)).ne'
  obtain ⟨w,hw,bnd⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn ne cont
  refine ⟨ratio w,div_pos (pos w (nn w hw)) (epos (nn w hw)),?_⟩
  intro ξ
  by_cases z : ξ=0
  · simp [z,normSq,principal,dot,action]
  let u := ‖ξ‖⁻¹ • ξ
  have hn := norm_pos_iff.mpr z
  have onSphere : u∈sphere := by simp [u,sphere,mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),hn.ne']
  have h := (le_div_iff₀ (epos (nn u onSphere))).1 (bnd onSphere)
  have sf : principal A y u=‖ξ‖⁻¹^2*principal A y ξ := by
    simp only [u,principal,dot,action,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three];ring
  change ratio w*normSq u≤principal A y u at h
  rw [sf,show normSq u=‖ξ‖⁻¹^2*normSq ξ from energy_scale ..] at h
  apply le_of_mul_le_mul_left (a:=‖ξ‖⁻¹^2) (by linarith only [h]) (sq_pos_of_pos (inv_pos.mpr hn))

/-- The purely pointwise, qualitative positive-definiteness condition suffices. -/
theorem positive_full_product (A : MatrixField) (hs : Symmetric A) (S : Smooth) {y : V}
    (level : S y=0) (reg : 0<normSq (normal S y))
    (positive : ∀ ξ : V,ξ≠0 → 0<principal A y ξ) (b : VectorField) (q : Smooth) (requested : ℝ) :
    ∃ (lam : ℝ) (O : Set V) (C T : ℝ),requested≤lam ∧ 0<lam ∧ IsOpen O ∧ y∈O ∧ 0<C ∧ 1≤T ∧
      ∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ τ≥T,let φ := expScale (-lam) S
        fourthOrderEnergy τ φ f≤C*weighted τ φ (square (fullOperator A b q (lap f))) := by
  obtain ⟨c,cp,ell⟩ := strictly_coercive A y positive
  exact local_full_product A hs S level reg cp ell b q requested

theorem rank_full_product (d S : Smooth) (e g : Components) {y : V}
    (small : rankSize d e g y<1) (reg : 0<normSq (normal S y)) (level : S y=0)
    (b : VectorField) (q : Smooth) (requested : ℝ) :
    ∃ (lam : ℝ) (O : Set V) (C T : ℝ),requested≤lam ∧ 0<lam ∧ IsOpen O ∧ y∈O ∧ 0<C ∧ 1≤T ∧
      ∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ τ≥T,let φ := expScale (-lam) S
        fourthOrderEnergy τ φ f≤C*weighted τ φ (square (fullOperator (rankMatrix d e g) b q (lap f))) := by
  have sy : Symmetric (rankMatrix d e g) := fun i j => (Smooth.mk.injEq ..).mpr (funext (rank_symmetric d e g i j))
  exact local_full_product _ sy S level reg (sub_pos.mpr small) (rank_lower d e g y) b q requested

/-- Local quantitative tolerance for a third-order differential row, measured
on the actual support using the constant obtained from the two real PDE estimates. -/
theorem product_with_cubic_row (A : MatrixField) (hs : Symmetric A) (S : Smooth) {y : V}
    (level : S y=0) (reg : 0<normSq (normal S y)) (positive : ∀ ξ : V,ξ≠0 → 0<principal A y ξ)
    (b : VectorField) (q : Smooth) (requested : ℝ) :
    ∃ (lam : ℝ) (O : Set V) (C T : ℝ),requested≤lam ∧ 0<lam ∧ IsOpen O ∧ y∈O ∧ 0<C ∧ 1≤T ∧
      ∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ τ≥T,∀ (a : ThirdCoefficients) (k : ℝ),
        0≤k → (∀ x∈tsupport f.value,rowSq a x≤k) → 2*C*k<1 → let φ := expScale (-lam) S
        fourthOrderEnergy τ φ f≤2*C/(1-2*C*k)*weighted τ φ
          (square (fullOperator A b q (lap f)+thirdTerm a f)) := by
  obtain ⟨lam,O,C,T,large,lp,op,iny,cp,tp,est⟩ := positive_full_product A hs S level reg positive b q requested
  refine ⟨lam,O,C,T,large,lp,op,iny,cp,tp,?_⟩
  intro f cf supp τ ht a k kn row small
  have lc : CS (lap f) := CS_total fun i => CS_D (CS_D cf i) i
  exact absorb_third τ _ f _ a cf (cs_full A b q lc) cp.le kn row small (est f cf supp τ ht)

#print axioms product_with_cubic_row
#print axioms lap_support
#print axioms local_full_product
#print axioms positive_full_product
#print axioms rank_full_product
end QSR.Divergence
