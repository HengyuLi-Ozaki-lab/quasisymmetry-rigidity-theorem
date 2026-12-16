import QSR.Release2.a3_product.shared_estimate
import QSR.Release2.front_coupling.original_phase
import QSR.RegularProfile
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace QSR.ProductPhase
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.RotationVariation QSR.FrontCarleman QSR.FrontCarleman.Smooth
open Set Filter Matrix Metric
open scoped Topology Manifold ContDiff

private theorem extend_germ {f : Scalar} {y : V}
    (sm : ∀ᶠ x in 𝓝 y,ContDiffAt ℝ ∞ f x) : ∃ g : Smooth,g.value =ᶠ[𝓝 y] f := by
  obtain ⟨O,small,op,mem⟩ := _root_.mem_nhds_iff.mp sm
  have dis : Disjoint Oᶜ ({y}:Set V) := disjoint_left.mpr (by rintro z hz rfl; exact hz mem)
  obtain ⟨χ,h0,h1,_⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ,V) op.isClosed_compl isClosed_singleton dis
  let G := fun x : V => χ x*f x
  have sG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x∈O
    · exact χ.contMDiff.contDiff.contDiffAt.mul (small hx)
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [eventually_nhdsSet_iff_forall.mp h0 x hx] with z hz
      simp [G,hz]
  refine ⟨⟨G,sG⟩,?_⟩
  filter_upwards [eventually_nhdsSet_iff_forall.mp h1 y (mem_singleton y)] with z hz
  simp [G,hz]

def unitField (B : Field) (x : V) : V := fun i => B x i/Real.sqrt (strength B x)
def multiplier (B : Field) (ψ m : Scalar) (P : ℝ→ℝ) (x : V) : ℝ := deriv P (ψ x)*m x/strength B x
def directedTag (ψ T : Scalar) (y : V) (σ ε : ℝ) : Scalar := fun x =>
  σ*(ψ x-ψ y)+ε*(T x-T y)^2

/-- The two outstanding local inputs here are the smooth Cramer slope and its
smallness at the marked point. The regular pressure and actual factors and tag
are supplied from the original fields; the conclusion measures both physical
Poisson brackets throughout the same neighborhood. -/
theorem original_factor_germs {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (flux : Flux Ω B p ψ) {y : V} (inside : y∈Ω) (reg : grad ψ y≠0)
    {P : ℝ→ℝ} (profile : ∀ x∈closure Ω,p x=P (ψ x)) {m : Scalar}
    (sm : ∀ᶠ x in 𝓝 y,ContDiffAt ℝ ∞ m x) {σ : ℝ} (orient : σ≠0) (ε : ℝ)
    (small : 2*|multiplier B ψ m P y| *Real.sqrt (normSq (unitField B y))*
      Real.sqrt (normSq (grad (totalPressure p B) y))<1) :
    ∃ (d S : Smooth) (e g : Components),
      d.value =ᶠ[𝓝 y] multiplier B ψ m P ∧
      vector e =ᶠ[𝓝 y] unitField B ∧ vector g =ᶠ[𝓝 y] grad (totalPressure p B) ∧
      S.value =ᶠ[𝓝 y] directedTag ψ (totalPressure p B) y σ ε ∧
      rankSize d e g y<1 ∧ 0<normSq (normal S y) ∧ S y=0 := by
  let T := totalPressure p B
  have sh (x : V) (hx : x∈Ω) : ContDiffAt ℝ ∞ (strength B) x := by
    have hb := smoothAt_of_near eq.smoothB (subset_closure hx)
    exact (dotCLM.contDiff.contDiffAt.comp x hb).clm_apply hb
  have st (x : V) (hx : x∈Ω) : ContDiffAt ℝ ∞ T x :=
    (contDiffAt_const.mul (smoothAt_of_near eq.smoothP (subset_closure hx))).add (sh x hx)
  have sf (x : V) (hx : x∈Ω) := smoothAt_of_near flux.smoothFlux (subset_closure hx)
  have nn (x : V) (hx : x∈Ω) : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (eq.nonzero x (subset_closure hx))
  have posh (x : V) (hx : x∈Ω) : 0<strength B x :=
    lt_of_le_of_ne (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => mul_self_nonneg (B x i))) (nn x hx).symm
  have df : fderiv ℝ ψ y≠0 := fun zero => reg (funext fun i => by simp [grad,zero])
  have cdf := ((sf y inside).fderiv_right (m:=0) (by simp)).continuousAt
  have md : ∀ᶠ x in 𝓝 y,ContDiffAt ℝ ∞ (multiplier B ψ m P) x := by
    filter_upwards [sm,dom.isOpen.mem_nhds inside,cdf.eventually_ne df] with x hm hx nz
    have pd := (regular_pressure_profile dom eq flux hx profile nz).1
    have sd : ContDiffAt ℝ ∞ (deriv P) (ψ x) := (pd.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact ((sd.comp x (sf x hx)).mul hm).div (sh x hx) (nn x hx)
  obtain ⟨d,dd⟩ := extend_germ md
  have ee (i : Fin 3) : ∃ E : Smooth,E.value =ᶠ[𝓝 y] fun x => unitField B x i := by
    apply extend_germ
    filter_upwards [dom.isOpen.mem_nhds inside] with x hx
    exact (contDiffAt_pi.mp (smoothAt_of_near eq.smoothB (subset_closure hx)) i).div
      ((sh x hx).sqrt (nn x hx)) (Real.sqrt_pos.mpr (posh x hx)).ne'
  have gg (i : Fin 3) : ∃ G : Smooth,G.value =ᶠ[𝓝 y] fun x => grad T x i := by
    apply extend_germ
    filter_upwards [dom.isOpen.mem_nhds inside] with x hx
    exact ((st x hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  choose e he using ee
  choose g hg using gg
  have he' : vector e =ᶠ[𝓝 y] unitField B := (eventually_all.mpr he).mono fun x h => funext h
  have hg' : vector g =ᶠ[𝓝 y] grad T := (eventually_all.mpr hg).mono fun x h => funext h
  obtain ⟨S,ss⟩ := extend_germ (f:=directedTag ψ T y σ ε) (y:=y) (by
    filter_upwards [dom.isOpen.mem_nhds inside] with x hx
    exact (contDiffAt_const.mul ((sf x hx).sub contDiffAt_const)).add
      (contDiffAt_const.mul (((st x hx).sub contDiffAt_const).pow 2)))
  have dt := ((st y inside).differentiableAt (by simp)).hasFDerivAt.sub_const (T y)
  have dtag : HasFDerivAt (fun z => σ*(ψ z-ψ y)+ε*((T z-T y)*(T z-T y))) _ y :=  ((((sf y inside).differentiableAt (by simp)).hasFDerivAt.sub_const (ψ y)).const_mul σ).add
    ((dt.mul dt).const_mul ε)
  have dn : normal S y=σ • grad ψ y := by
    funext i
    change fderiv ℝ S.value y (basisVec i)=_
    rw [ss.fderiv_eq (𝕜:=ℝ)]
    change fderiv ℝ (fun x => σ*(ψ x-ψ y)+ε*(T x-T y)^2) y (basisVec i)=_
    rw [show (fun x => σ*(ψ x-ψ y)+ε*(T x-T y)^2)=(fun x => σ*(ψ x-ψ y)+ε*((T x-T y)*(T x-T y))) by simp [pow_two],dtag.fderiv]
    simp [grad]
  have rn : 0<normSq (normal S y) := by
    obtain ⟨i,hi⟩ : ∃ i,grad ψ y i≠0 := by contrapose! reg; exact funext reg
    apply Finset.sum_pos' (fun j _ => sq_nonneg _)
    exact ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (dn ▸ (mul_ne_zero orient hi))⟩
  have rs : rankSize d e g y<1 := by
    dsimp only [rankSize]
    rw [dd.self_of_nhds,he'.self_of_nhds,hg'.self_of_nhds]
    exact small
  have sy : S y=0 := by simp [ss.self_of_nhds,directedTag]
  exact ⟨d,S,e,g,dd,he',hg',ss,rs,rn,sy⟩

theorem original_regular_poisson {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (flux : Flux Ω B p ψ) {y : V} (inside : y∈Ω) (reg : grad ψ y≠0)
    {P : ℝ→ℝ} (profile : ∀ x∈closure Ω,p x=P (ψ x)) {m : Scalar}
    (sm : ∀ᶠ x in 𝓝 y,ContDiffAt ℝ ∞ m x) {σ : ℝ} (orient : σ≠0) (ε : ℝ)
    (small : 2*|multiplier B ψ m P y| *Real.sqrt (normSq (unitField B y))*
      Real.sqrt (normSq (grad (totalPressure p B) y))<1) :
    ∃ (d S : Smooth) (e g : Components),
      d.value =ᶠ[𝓝 y] multiplier B ψ m P ∧
      vector e =ᶠ[𝓝 y] unitField B ∧ vector g =ᶠ[𝓝 y] grad (totalPressure p B) ∧
      S.value =ᶠ[𝓝 y] directedTag ψ (totalPressure p B) y σ ε ∧
      ∃ L>0,∀ᶠ x in 𝓝 y,∀ lam≥L,∀ t : Smooth,(t=cn 0∨t=d) →
        ∀ τ>0,∀ ξ : V,let φ := expScale (-lam) S
        let A := rankMatrix t e g
        realPart A φ τ ξ x=0 → 4*τ^3*(lam*φ x)^3≤poisson A φ τ x ξ := by
  obtain ⟨d,S,e,g,dd,ee,gg,ss,rs,rn,_⟩ := original_factor_germs dom eq flux inside reg profile sm orient ε small
  exact ⟨d,S,e,g,dd,ee,gg,ss,common_physical_poisson d e g S rs rn⟩

theorem original_shared_estimate {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (flux : Flux Ω B p ψ) {y : V} (inside : y∈Ω) (reg : grad ψ y≠0)
    {P : ℝ→ℝ} (profile : ∀ x∈closure Ω,p x=P (ψ x)) {m : Scalar}
    (sm : ∀ᶠ x in 𝓝 y,ContDiffAt ℝ ∞ m x) {σ : ℝ} (orient : σ≠0) (ε : ℝ)
    (small : 2*|multiplier B ψ m P y| *Real.sqrt (normSq (unitField B y))*
      Real.sqrt (normSq (grad (totalPressure p B) y))<1) :
    ∃ (d S : Smooth) (e g : Components) (lam : ℝ) (O : Set V) (C T : ℝ),
      0<lam ∧ IsOpen O ∧ y∈O ∧ O⊆Ω ∧
      EqOn d.value (multiplier B ψ m P) O ∧ EqOn (vector e) (unitField B) O ∧
      EqOn (vector g) (grad (totalPressure p B)) O ∧ EqOn S.value (directedTag ψ (totalPressure p B) y σ ε) O ∧
      0<C ∧ 1≤T ∧ let φ := expScale (-lam) S
      (∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ τ≥T,
        τ^3*weighted τ φ (square f)+τ*weighted τ φ (gradSq f)+τ⁻¹*weighted τ φ (hessSq f)≤
          C*weighted τ φ (square (lap f))) ∧
      ∀ x∈O,∀ t : Smooth,(t=cn 0∨t=d) → ∀ τ>0,∀ ξ : V,
        let A := rankMatrix t e g
        realPart A φ τ ξ x=0 → 4*τ^3*(lam*φ x)^3≤poisson A φ τ x ξ := by
  obtain ⟨d,S,e,g,dd,ee,gg,ss,rs,rn,sy⟩ := original_factor_germs dom eq flux inside reg profile sm orient ε small
  obtain ⟨lam,W,C,T,lp,wo,wy,cp,tp,est,pos⟩ := shared_estimate_and_poisson d e g S rs rn sy
  obtain ⟨V₀,hv,vo,vy⟩ := _root_.mem_nhds_iff.mp (dd.and (ee.and (gg.and ss)))
  let O := W∩V₀∩Ω
  exact ⟨d,S,e,g,lam,O,C,T,lp,(wo.inter vo).inter dom.isOpen,⟨⟨wy,vy⟩,inside⟩,inter_subset_right,
    fun _ h => (hv h.1.2).1,fun _ h => (hv h.1.2).2.1,
    fun _ h => (hv h.1.2).2.2.1,fun _ h => (hv h.1.2).2.2.2,cp,tp,
    fun f cf supp => est f cf (fun x hx => (supp hx).1.1),fun x hx => pos x hx.1.1⟩

#print axioms original_regular_poisson
#print axioms original_shared_estimate
end QSR.ProductPhase
