import QSR.Release2.a3_product.physical_tag

/-! The original total-pressure tag is constant on the central equal-strength
surface; a centered Euclidean square gives a strict unknown-side cutoff gap. -/
noncomputable section
namespace QSR.ProductPhase
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.RotationVariation QSR.FrontCarleman QSR.FrontCarleman.Smooth
open Set Filter Matrix Metric
open scoped Topology ContDiff

/-- Any nonempty tangential transition contained in this central level actually
attains weight one, for every choice of the original convexification parameters. -/
theorem equal_surface_no_low_gap {Ω : Set V} {B : Field} {p ψ : Scalar} (flux : Flux Ω B p ψ)
    {y : V} (iy : y∈closure Ω) {E : Set V} (nonempty : E.Nonempty)
    (center : ∀ x∈E,x∈closure Ω ∧ ψ x=ψ y ∧ strength B x=strength B y)
    (σ ε lam : ℝ) {b : ℝ} (low : b<1) :
    (∀ x∈E,Real.exp (-lam*directedTag ψ (totalPressure p B) y σ ε x)=1) ∧
      ¬∀ x∈E,Real.exp (-lam*directedTag ψ (totalPressure p B) y σ ε x)≤b := by
  obtain ⟨P,pressure⟩ := flux.pressureProfile
  have one (x : V) (hx : x∈E) : Real.exp (-lam*directedTag ψ (totalPressure p B) y σ ε x)=1 := by
    obtain ⟨ix,same,h⟩ := center x hx
    simp [directedTag,totalPressure,pressure x ix,pressure y iy,same,h]
  refine ⟨one,?_⟩
  obtain ⟨x,hx⟩ := nonempty
  exact fun bounded => (not_le_of_gt low) ((one x hx) ▸ bounded x hx)

private def coordGap (y : V) (i : Fin 3) : Smooth :=
  ⟨fun x => x i-y i,(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i).contDiff.sub contDiff_const⟩

def radialPenalty (y : V) : Smooth := total fun i => coordGap y i*coordGap y i

theorem radialPenalty_value (y x : V) : radialPenalty y x=normSq (x-y) := by
  simp [radialPenalty,total_val,mul_val,normSq,pow_two,coordGap]

theorem radialPenalty_center (y : V) : radialPenalty y y=0 ∧ normal (radialPenalty y) y=0 := by
  constructor
  · simp [radialPenalty_value,normSq]
  · funext i; simp only [normal,radialPenalty,total,D_add,D_mul]
    simp [coordGap]

def spatialTag (ψ : Scalar) (y : V) (σ ε : ℝ) (x : V) := σ*(ψ x-ψ y)+ε*normSq (x-y)

/-- Here the physical radius uses the actual Euclidean sum of squares. -/
theorem unknown_side_gap {ψ : Scalar} {y x : V} {σ ε lam ρ : ℝ}
    (ep : 0<ε) (lp : 0<lam) (rp : 0<ρ) (unknown : 0≤σ*(ψ x-ψ y))
    (outside : ρ^2≤normSq (x-y)) :
    Real.exp (-lam*spatialTag ψ y σ ε x)≤Real.exp (-lam*ε*ρ^2) ∧ Real.exp (-lam*ε*ρ^2)<1 := by
  constructor
  · apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left outside ep.le
    have bound : ε*ρ^2≤spatialTag ψ y σ ε x := by dsimp [spatialTag]; linarith
    linarith only [mul_le_mul_of_nonneg_left bound lp.le]
  · apply Real.exp_lt_one_iff.mpr
    have := mul_pos (mul_pos lp ep) (sq_pos_of_pos rp)
    linarith

/-- On the same actual physical open set the spatially penalized phase supports
the established Laplacian estimate, both principal-symbol brackets, and the
strict subcentral weight for every fixed radial edge on the unknown side. -/
theorem spatial_physical_estimate {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (flux : Flux Ω B p ψ) {y : V} (inside : y∈Ω) (reg : grad ψ y≠0)
    {P : ℝ→ℝ} (profile : ∀ x∈closure Ω,p x=P (ψ x)) {m : Scalar}
    (sm : ∀ᶠ x in 𝓝 y,ContDiffAt ℝ ∞ m x) {σ ε : ℝ} (orient : σ≠0) (ep : 0<ε)
    (small : 2*|multiplier B ψ m P y| *Real.sqrt (normSq (unitField B y))*
      Real.sqrt (normSq (grad (totalPressure p B) y))<1) :
    ∃ (d S : Smooth) (e g : Components) (lam : ℝ) (O : Set V) (C T : ℝ),
      0<lam ∧ IsOpen O ∧ y∈O ∧ O⊆Ω ∧ EqOn d.value (multiplier B ψ m P) O ∧
      EqOn (vector e) (unitField B) O ∧ EqOn (vector g) (grad (totalPressure p B)) O ∧
      EqOn S.value (spatialTag ψ y σ ε) O ∧ S y=0 ∧ 0<normSq (normal S y) ∧
      0<C ∧ 1≤T ∧ let φ := expScale (-lam) S
      (∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ τ≥T,
        τ^3*weighted τ φ (square f)+τ*weighted τ φ (gradSq f)+τ⁻¹*weighted τ φ (hessSq f)≤
          C*weighted τ φ (square (lap f))) ∧
      (∀ x∈O,∀ t : Smooth,(t=cn 0∨t=d) → ∀ τ>0,∀ ξ : V,
        let A := rankMatrix t e g
        realPart A φ τ ξ x=0 → 4*τ^3*(lam*φ x)^3≤poisson A φ τ x ξ) ∧
      ∀ ρ>0,Real.exp (-lam*ε*ρ^2)<1 ∧ ∀ x∈O,0≤σ*(ψ x-ψ y) → ρ^2≤normSq (x-y) →
        φ x≤Real.exp (-lam*ε*ρ^2) := by
  obtain ⟨d,S₀,e,g,dd,ee,gg,ss,rs,rn,sy⟩ := original_factor_germs dom eq flux inside reg profile sm orient 0 small
  let S := S₀+cn ε*radialPenalty y
  have n : normal S y=normal S₀ y := by
    funext i
    have z : D i (radialPenalty y) y=0 := congrFun (radialPenalty_center y).2 i
    simp [S,normal,D_add,D_mul,D_cn,z]
  have sp : 0<normSq (normal S y) := n ▸ rn
  have s0 : S y=0 := by simp [S,add_val,mul_val,sy,(radialPenalty_center y).1]
  have actual : S.value =ᶠ[𝓝 y] spatialTag ψ y σ ε := by
    filter_upwards [ss] with x hx
    simp [S,spatialTag,add_val,mul_val,cn_val,radialPenalty_value,hx,directedTag]
  obtain ⟨lam,W,C,T,lp,wo,wy,cp,tp,est,pos⟩ := shared_estimate_and_poisson d e g S rs sp s0
  obtain ⟨V₀,hv,vo,vy⟩ := _root_.mem_nhds_iff.mp (dd.and (ee.and (gg.and actual)))
  let O := W∩V₀∩Ω
  refine ⟨d,S,e,g,lam,O,C,T,lp,(wo.inter vo).inter dom.isOpen,⟨⟨wy,vy⟩,inside⟩,inter_subset_right,
    fun _ h => (hv h.1.2).1,fun _ h => (hv h.1.2).2.1,
    fun _ h => (hv h.1.2).2.2.1,fun _ h => (hv h.1.2).2.2.2,s0,sp,cp,tp,
    fun f cf supp => est f cf (fun x hx => (supp hx).1.1),fun x hx => pos x hx.1.1,?_⟩
  intro ρ rp
  have strict : Real.exp (-lam*ε*ρ^2)<1 := Real.exp_lt_one_iff.mpr (by
    have := mul_pos (mul_pos lp ep) (sq_pos_of_pos rp);linarith)
  refine ⟨strict,fun x hx unknown outside => ?_⟩
  change Real.exp (-lam*S x)≤_
  rw [(hv hx.1.2).2.2.2]
  exact (unknown_side_gap ep lp rp unknown outside).1

#print axioms equal_surface_no_low_gap
#print axioms unknown_side_gap
#print axioms spatial_physical_estimate
end QSR.ProductPhase
