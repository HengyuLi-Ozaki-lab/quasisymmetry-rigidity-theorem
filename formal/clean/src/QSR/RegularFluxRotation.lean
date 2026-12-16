import QSR.RegularProfile
import QSR.RotationVariation
import Mathlib.Analysis.Calculus.Implicit

/-! Fixed points of a rotation commuting with the physical field are detected
by tangential variation of the original flux, already on a single regular leaf. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation Matrix Filter Set
open scoped Topology ContDiff

private theorem derivative_on_level {ψ f : Scalar} {x v : V}
    (hs : HasStrictFDerivAt ψ (fderiv ℝ ψ x) x) (hn : fderiv ℝ ψ x ≠ 0)
    (hf : DifferentiableAt ℝ f x)
    (hz : ∀ᶠ y in 𝓝 x, ψ y = ψ x → f y = 0)
    (hv : fderiv ℝ ψ x v = 0) : fderiv ℝ f x v = 0 := by
  let A := fderiv ℝ ψ x
  have nl : A.toLinearMap ≠ 0 := by
    intro h
    apply hn
    ext z
    exact LinearMap.congr_fun h z
  have sur : LinearMap.range A.toLinearMap = ⊤ := Module.Dual.range_eq_top_of_ne_zero nl
  let sectionMap := hs.implicitFunction ψ A sur (ψ x)
  have at0 : sectionMap 0 = x := hs.implicitFunction_apply_image sur
  have ds : HasFDerivAt sectionMap (LinearMap.ker A.toLinearMap).subtypeL 0 :=
    (hs.to_implicitFunction sur).hasFDerivAt
  have near : Tendsto sectionMap (𝓝 0) (𝓝 x) := at0 ▸ ds.continuousAt
  have level : ∀ᶠ t in 𝓝 (0 : LinearMap.ker A.toLinearMap), ψ (sectionMap t) = ψ x :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hs.map_implicitFunction_eq sur)
  have ident : f ∘ sectionMap =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [near.eventually hz,level] with t ht ht'
    exact ht ht'
  have chain := ((at0.symm ▸ hf).hasFDerivAt.comp 0 ds).fderiv
  have vanish := congrArg (fun M : LinearMap.ker A.toLinearMap →L[ℝ] ℝ =>
    M ⟨v,hv⟩) (chain.symm.trans ident.fderiv_eq)
  simpa [at0] using vanish

private theorem rotation_deriv (a o x : V) : HasFDerivAt (K a o) (crossCLM a) x :=
  (crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)

/-- At a fixed point, the derivative of rotational flux drift in the physical
leaf direction B × ∇ψ is nonzero. Only pointwise magnetic commutation is used. -/
theorem fixed_rotation_flux_drift {Ω : Set V} {B : Field} {p ψ : Scalar} {x a o : V}
    (he : Equilibrium Ω B p) (flux : Flux Ω B p ψ) (hx : x ∈ Ω)
    (ha : a ≠ 0) (regular : grad ψ x ≠ 0) (fixed : K a o x = 0)
    (comm : fderiv ℝ B x (K a o x) = fderiv ℝ (K a o) x (B x)) :
    fderiv ℝ (act (K a o) ψ) x (B x ×₃ grad ψ x) =
      -(a ⬝ᵥ B x) * (grad ψ x ⬝ᵥ grad ψ x) ∧
    fderiv ℝ (act (K a o) ψ) x (B x ×₃ grad ψ x) ≠ 0 := by
  have hs := smoothAt_of_near flux.smoothFlux (subset_closure hx)
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have dk := rotation_deriv a o x
  have cross : a ×₃ B x = 0 := by
    rw [fixed,map_zero,dk.fderiv] at comm
    exact comm.symm
  have pairing : a ⬝ᵥ B x ≠ 0 := by
    intro ort
    have e := cross_dot_cross a (B x) a (B x)
    rw [cross,zero_dotProduct,ort,zero_mul,sub_zero] at e
    exact (mul_ne_zero (dotProduct_self_eq_zero.not.mpr ha)
      (dotProduct_self_eq_zero.not.mpr (he.nonzero _ (subset_closure hx)))) e.symm
  have deriv : fderiv ℝ (act (K a o) ψ) x (B x ×₃ grad ψ x) =
      -(a ⬝ᵥ B x) * (grad ψ x ⬝ᵥ grad ψ x) := by
    change fderiv ℝ (fun y => fderiv ℝ ψ y (K a o y)) x (B x ×₃ grad ψ x) = _
    rw [fderiv_clm_apply hd dk.differentiableAt,dk.fderiv]
    change fderiv ℝ ψ x (a ×₃ (B x ×₃ grad ψ x)) +
      fderiv ℝ (fderiv ℝ ψ) x (B x ×₃ grad ψ x) (K a o x) = _
    rw [fixed,map_zero,add_zero,← eval_grad,dotProduct_comm,
      triple_product_permutation (grad ψ x) a (B x ×₃ grad ψ x),
      triple_product_permutation a (B x ×₃ grad ψ x) (grad ψ x),cross_dot_cross,
      flux.fieldTangent x hx,dotProduct_comm (B x) a]
    ring
  exact ⟨deriv,deriv ▸ mul_ne_zero (neg_ne_zero.mpr pairing)
    (dotProduct_self_eq_zero.not.mpr regular)⟩

/-- A nontrivial rotation tangent just to the germ of one regular original flux
surface has no fixed point there if it commutes with B at the marked point. -/
theorem rotation_nonzero_on_tangent_flux_leaf {Ω : Set V} {B : Field} {p ψ : Scalar}
    {x a o : V} (he : Equilibrium Ω B p) (flux : Flux Ω B p ψ) (hx : x ∈ Ω)
    (ha : a ≠ 0) (regular : grad ψ x ≠ 0)
    (tangent : ∀ᶠ y in 𝓝 x, ψ y = ψ x → fderiv ℝ ψ y (K a o y) = 0)
    (comm : fderiv ℝ B x (K a o x) = fderiv ℝ (K a o) x (B x)) :
    K a o x ≠ 0 := by
  intro fixed
  have hs := smoothAt_of_near flux.smoothFlux (subset_closure hx)
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have dn : fderiv ℝ ψ x ≠ 0 := by
    intro hz
    exact regular (by funext i; simp [grad,hz])
  have leaf := derivative_on_level (f := act (K a o) ψ)
    (hs.hasStrictFDerivAt (by simp)) dn (hd.clm_apply (rotation_deriv a o x).differentiableAt)
    tangent (v := B x ×₃ grad ψ x) (by rw [← eval_grad,dotProduct_comm,dot_cross_self])
  exact (fixed_rotation_flux_drift he flux hx ha regular fixed comm).2 leaf

/-- Tangency and commutation on one interior regular flux value yield a uniform
lower bound for the rotation speed on an entire neighboring band of the closed domain. -/
theorem regular_flux_rotation_band {Ω : Set V} {B : Field} {p ψ : Scalar}
    {a o : V} {level : ℝ} (ho : Domain Ω) (he : Equilibrium Ω B p) (flux : Flux Ω B p ψ)
    (ha : a ≠ 0) (boundary : ∀ y ∈ frontier Ω, ψ y ≠ level)
    (regular : ∀ y ∈ Ω, ψ y = level → grad ψ y ≠ 0)
    (tangent : ∀ y ∈ Ω, ψ y = level → fderiv ℝ ψ y (K a o y) = 0)
    (comm : ∀ y ∈ Ω, ψ y = level →
      fderiv ℝ B y (K a o y) = fderiv ℝ (K a o) y (B y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ closure Ω, |ψ y - level| < ε → ε ≤ ‖K a o y‖ := by
  let f : Scalar := fun y => |ψ y - level| + ‖K a o y‖
  have continuous : ContinuousOn f (closure Ω) := by
    intro y hy
    exact (((smoothAt_of_near flux.smoothFlux hy).continuousAt.sub continuousAt_const).abs.add
      (rotation_deriv a o y).continuousAt.norm).continuousWithinAt
  obtain ⟨x,hx,minimum⟩ := ho.bounded.isCompact_closure.exists_isMinOn
    ho.isConnected.nonempty.closure continuous
  have pos : 0 < f x := by
    by_cases atLevel : ψ x = level
    · have inside : x ∈ Ω := by
        by_contra outside
        exact boundary x ⟨hx,by simpa [ho.isOpen.interior_eq] using outside⟩ atLevel
      have nz := rotation_nonzero_on_tangent_flux_leaf he flux inside ha (regular x inside atLevel)
        (by filter_upwards [ho.isOpen.mem_nhds inside] with y hy eq; exact tangent y hy (eq.trans atLevel))
        (comm x inside atLevel)
      simpa [f,atLevel] using norm_pos_iff.mpr nz
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr atLevel)) (norm_nonneg _)
  refine ⟨f x / 2,half_pos pos,fun y hy close => ?_⟩
  have bound := minimum hy
  change f x ≤ |ψ y - level| + ‖K a o y‖ at bound
  calc
    f x / 2 = f x - f x / 2 := by ring
    _ ≤ f x - |ψ y - level| := sub_le_sub_left close.le _
    _ ≤ _ := (sub_le_iff_le_add').mpr bound

#print axioms fixed_rotation_flux_drift
#print axioms rotation_nonzero_on_tangent_flux_leaf
#print axioms regular_flux_rotation_band

end QSR.Target
