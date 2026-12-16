import QSR.VacuumRank
import QSR.Release2.ma.nondegenerate_input

/-! Positive smooth changes of flux for the weak Cartesian equations, including
the critical circle, its normal Hessian, and the original pressure profile. -/
noncomputable section
namespace QSR.Target

open QSR.LocalJet QSR.FluxTransport Matrix Function Set Filter
open scoped ContDiff Topology

structure WeakQS (Ω : Set V) (B : Field) (p ψ : Scalar) (u : Field) : Prop where
  flux : Flux Ω B p ψ
  smoothU : SmoothNear (closure Ω) u
  nontrivial : ∃ x ∈ closure Ω, u x ≠ 0
  divZero : ∀ x ∈ Ω, (fieldJet u x).trace = 0
  crossEq : ∀ x ∈ Ω, B x ×₃ u x = grad ψ x
  strengthEq : ∀ x ∈ Ω, fderiv ℝ (fun y => B y ⬝ᵥ B y) x (u x) = 0

theorem weak_relabel_grad {F : ℝ → ℝ} {ψ : Scalar} {x : V}
    (hF : ContDiff ℝ ∞ F) (hψ : DifferentiableAt ℝ ψ x) :
    grad (F ∘ ψ) x = deriv F (ψ x) • grad ψ x := by
  funext i
  change fderiv ℝ (F ∘ ψ) x (basisVec i) = _
  rw [(((hF.differentiable (by simp)) (ψ x)).hasDerivAt.comp_hasFDerivAt x hψ.hasFDerivAt).fderiv]
  rfl

theorem Flux.relabel {Ω : Set V} {B : Field} {p ψ : Scalar} (f : Flux Ω B p ψ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (pos : ∀ t, 0 < deriv F t) :
    Flux Ω B p (F ∘ ψ) := by
  obtain ⟨U,op,inc,sm⟩ := f.smoothFlux
  have grd (x : V) (hx : x ∈ U) :=
    weak_relabel_grad hF ((sm.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
  refine ⟨⟨U,op,inc,hF.comp_contDiffOn sm⟩,?_,?_,?_,?_⟩
  · intro x hx
    simp only [grd x (inc (subset_closure hx)),dotProduct_smul,f.fieldTangent x hx,smul_zero]
  · obtain ⟨b,hb⟩ := f.boundaryConstant
    exact ⟨F b,fun x hx => congrArg F (hb x hx)⟩
  · obtain ⟨γ,emb,inn,crit,normal⟩ := f.axis
    refine ⟨γ,emb,inn,fun x hx => by simp [grd x (inc hx),(pos _).ne',crit x hx],?_⟩
    intro s
    let x := γ s
    have mem : x ∈ closure Ω := subset_closure (inn (mem_range_self s))
    have vanish : grad ψ x = 0 := (crit x mem).2 (mem_range_self s)
    have hs := sm.contDiffAt (op.mem_nhds (inc mem))
    have hslope : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
    have slope := (hslope.contDiffAt.comp x hs).differentiableAt (by simp)
    have hg : DifferentiableAt ℝ (grad ψ) x := coordGradient.differentiableAt.comp x
      ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    have near : grad (F ∘ ψ) =ᶠ[𝓝 x] fun y => deriv F (ψ y) • grad ψ y := by
      filter_upwards [op.mem_nhds (inc mem)] with y hy using grd y hy
    have Hess (v : V) : fderiv ℝ (grad (F ∘ ψ)) x v = deriv F (ψ x) • fderiv ℝ (grad ψ) x v := by
      rw [near.fderiv_eq (𝕜 := ℝ)]
      change (fderiv ℝ (fun y => (deriv F ∘ ψ) y • grad ψ y) x) v = _
      rw [fderiv_smul slope hg]
      simp [vanish]
    change NormalDefinite (F ∘ ψ) x (deriv γ s)
    unfold NormalDefinite
    simp only [Hess,smul_dotProduct,smul_eq_mul]
    rcases normal s with hp | hn
    · exact Or.inl fun v nz per => mul_pos (pos _) (hp v nz per)
    · exact Or.inr fun v nz per => mul_neg_of_pos_of_neg (pos _) (hn v nz per)
  · obtain ⟨P,hp⟩ := f.pressureProfile
    have left := leftInverse_invFun (strictMono_of_deriv_pos pos).injective
    exact ⟨P ∘ invFun F,fun x hx => by simpa [comp_def,left (ψ x)] using hp x hx⟩

theorem WeakQS.relabel {Ω : Set V} {B u : Field} {p ψ : Scalar} (w : WeakQS Ω B p ψ u)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (pos : ∀ t, 0 < deriv F t) :
    WeakQS Ω B p (F ∘ ψ) (fun x => deriv F (ψ x) • u x) := by
  have slope : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  refine ⟨w.flux.relabel hF pos,?_,?_,?_,?_,?_⟩
  · obtain ⟨U,opU,inU,smU⟩ := w.smoothU
    obtain ⟨S,opS,inS,smS⟩ := w.flux.smoothFlux
    exact ⟨S ∩ U,opS.inter opU,fun _ hx => ⟨inS hx,inU hx⟩,
      ((slope.comp_contDiffOn smS).mono inter_subset_left).smul (smU.mono inter_subset_right)⟩
  · obtain ⟨x,hx,nz⟩ := w.nontrivial
    exact ⟨x,hx,smul_ne_zero (pos _).ne' nz⟩
  · intro x hx
    have ψd := (smoothAt_of_near w.flux.smoothFlux (subset_closure hx)).differentiableAt (by simp)
    have ud := (smoothAt_of_near w.smoothU (subset_closure hx)).differentiableAt (by simp)
    have d := ((slope.differentiable (by simp) (ψ x)).hasDerivAt.comp_hasFDerivAt x ψd.hasFDerivAt)
    have tang : fderiv ℝ ψ x (u x) = 0 := by rw [←eval_grad,←w.crossEq x hx,dot_cross_self]
    change (fieldJet (fun y => (deriv F ∘ ψ) y • u y) x).trace = 0
    rw [QSR.VacuumRank.div_smul d.differentiableAt ud,d.fderiv,ContinuousLinearMap.smul_apply,
      tang,smul_zero,w.divZero x hx,mul_zero,add_zero]
  · intro x hx
    rw [map_smul,w.crossEq x hx,weak_relabel_grad hF]
    exact (smoothAt_of_near w.flux.smoothFlux (subset_closure hx)).differentiableAt (by simp)
  · intro x hx
    rw [map_smul,w.strengthEq x hx,smul_zero]

theorem weak_relabel_condition_N {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (f : Flux Ω B p ψ) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (pos : ∀ t, 0 < deriv F t)
    (cond : NondegenerateFluxSurfaces Ω B u ψ) :
    NondegenerateFluxSurfaces Ω B (fun x => deriv F (ψ x) • u x) (F ∘ ψ) := by
  intro x hx reg
  have grd := weak_relabel_grad hF ((smoothAt_of_near f.smoothFlux (subset_closure hx)).differentiableAt (by simp))
  have nz : grad ψ x ≠ 0 := fun z => reg (by rw [grd,z,smul_zero])
  obtain ⟨y,hy,level,Cu,g⟩ := cond x hx nz
  refine ⟨y,hy,congrArg F level,?_,g⟩
  simpa only [dotProduct_smul,smul_eq_mul] using mul_ne_zero (pos (ψ y)).ne' Cu

#print axioms weak_relabel_grad
#print axioms Flux.relabel
#print axioms WeakQS.relabel
#print axioms weak_relabel_condition_N
end QSR.Target
