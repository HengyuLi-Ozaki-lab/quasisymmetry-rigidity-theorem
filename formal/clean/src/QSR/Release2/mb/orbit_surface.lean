import QSR.TokamakRegularInterface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Connected.Clopen

/-! Local and global orbit geometry for a regular original flux surface. -/
noncomputable section
namespace QSR.MagneticOrbit
open QSR.LocalJet QSR.Target Set Filter Matrix Function
open scoped Topology ContDiff NNReal

/-- The first coordinate is reserved for the physical normal to the surface. -/
def orbitPlane (b u : V) : V →L[ℝ] V :=
  (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).smulRight b +
  (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).smulRight u

private theorem normal_fibre_separates {ψ : Scalar} {x : V} (sm : ContDiffAt ℝ ∞ ψ x)
    (nz : grad ψ x ≠ 0) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ∀ t : ℝ, y-z=t • grad ψ x → ψ y=ψ z → t=0 := by
  let g := grad ψ x
  let d := fderiv ℝ ψ x g
  have pos : 0 < d := by
    rw [show d = g ⬝ᵥ g from (eval_grad ..).symm]
    exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (g i)))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr nz))
  have ng : 0 < ‖g‖ := norm_pos_iff.mpr nz
  let c : ℝ≥0 := ⟨d/(2*‖g‖), (div_pos pos (by positivity)).le⟩
  have cp : 0 < c := by change 0 < d/(2*‖g‖); positivity
  obtain ⟨U,mem,approx⟩ := (sm.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds (Or.inr cp)
  refine ⟨U,mem,?_⟩
  intro y ym z zm t eqn level
  have bound := approx y ym z zm
  rw [level,sub_self,zero_sub,norm_neg,eqn,map_smul,norm_smul,norm_smul] at bound
  change ‖t‖ * ‖d‖ ≤ d/(2*‖g‖) * (‖t‖*‖g‖) at bound
  rw [Real.norm_of_nonneg pos.le] at bound
  by_contra nonzero
  have nt : 0 < ‖t‖ := norm_pos_iff.mpr nonzero
  have half : d/(2*‖g‖)*(‖t‖*‖g‖) = (‖t‖*d)/2 := by field_simp; ring
  rw [half] at bound
  linarith only [bound,mul_pos nt pos]

/-- An actual two-time chart with the two magnetic velocities covers an entire
relative neighbourhood in the regular level. This uses only its first derivative
at the origin and the original Q2, even for a self-returning pair of flows. -/
theorem strongQS_two_time_level_neighborhood {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hq : StrongQS Ω B p ψ u) {x : V} (hx : x ∈ Ω) (reg : grad ψ x ≠ 0)
    {f : ℝ × ℝ → V} (zero : f 0=x)
    (smooth : HasStrictFDerivAt (fun v : V => f (v 1,v 2)) (orbitPlane (B x) (u x)) 0)
    (level : ∀ v, ψ (f v)=ψ x) : ∀ᶠ y in 𝓝 x, ψ y=ψ x → ∃ v, f v=y := by
  let g := grad ψ x
  let base := fun v : V => f (v 1,v 2)
  let full := fun v : V => base v+v 0 • g
  let P := (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)
  let L := orbitPlane (B x) (u x)+P.smulRight g
  have hd : HasStrictFDerivAt full L 0 := smooth.add (P.hasStrictFDerivAt.smul_const g)
  let m : Matrix (Fin 3) (Fin 3) ℝ := ![g,B x,u x]
  have det : m.det ≠ 0 := by
    rw [show m.det = g ⬝ᵥ (B x ×₃ u x) from (triple_product_eq_det ..).symm, hq.crossEq _ hx]
    exact dotProduct_self_eq_zero.not.mpr reg
  have sur : Function.Surjective L := by
    have bij := Matrix.vecMul_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det m).mpr (isUnit_iff_ne_zero.mpr det))
    intro y
    obtain ⟨v,h⟩ := bij y
    refine ⟨v,Eq.trans ?_ h⟩
    funext i
    simp [L,orbitPlane,P,m,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
    ring
  have z : full 0=x := by simpa [full,base] using zero
  have b0 : base 0=x := by simpa [base] using zero
  have range : map full (𝓝 0)=𝓝 x := z ▸ hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr sur)
  obtain ⟨U,mem,uniq⟩ := normal_fibre_separates (smoothAt_of_near hq.flux.smoothFlux (subset_closure hx)) reg
  have bf : Tendsto base (𝓝 0) (𝓝 x) := b0 ▸ smooth.continuousAt.tendsto
  have im : full '' (base ⁻¹' U) ∈ 𝓝 x := by rw [←range]; exact image_mem_map (bf mem)
  filter_upwards [im,mem] with y hy ym yl
  obtain ⟨v,vm,rfl⟩ := hy
  have vanish : v 0=0 := uniq _ ym _ vm _ (by simp [full,g]) (yl.trans (level (v 1,v 2)).symm)
  exact ⟨(v 1,v 2), by simp [full,base,vanish]⟩

/-- The two-time action of physical fields has a single orbit on each connected
regular level component. The differentiability assumption is at time zero only. -/
theorem strongQS_orbit_transitive {Ω S : Set V} {B u : Field} {p ψ : Scalar}
    (hq : StrongQS Ω B p ψ u) (inside : S ⊆ Ω) (regular : ∀ x ∈ S, grad ψ x ≠ 0)
    (level : ∀ x ∈ S, ∀ y ∈ S, ψ x = ψ y) (connected : IsPreconnected S)
    (flow : ℝ × ℝ → S → S) (idFlow : ∀ x, flow 0 x=x)
    (plus : ∀ q r x, flow (q+r) x=flow q (flow r x))
    (velocity : ∀ x : S, HasStrictFDerivAt (fun v : V => (flow (v 1,v 2) x : V))
      (orbitPlane (B x) (u x)) 0) : ∀ x y : S, ∃ q, flow q x=y := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp connected
  have patch (x : S) : ∀ᶠ y : S in 𝓝 x, ∃ q, flow q x=y := by
    have zero : (flow 0 x : V)=x := congrArg Subtype.val (idFlow x)
    have ambient := strongQS_two_time_level_neighborhood hq (inside x.2) (regular _ x.2)
      (f:=fun q => (flow q x : V)) zero (velocity x) (fun q => level _ (flow q x).2 _ x.2)
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually ambient] with y hy
    obtain ⟨q,hit⟩ := hy (level _ y.2 _ x.2)
    exact ⟨q,Subtype.ext hit⟩
  intro x y
  let O : Set S := {z | ∃ q, flow q x=z}
  have op : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨s,rfl⟩
    filter_upwards [patch (flow s x)] with v hv
    obtain ⟨t,rt⟩ := hv
    exact ⟨t+s,(plus _ _ _).trans rt⟩
  have oc : IsOpen Oᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [patch z] with v hv
    obtain ⟨t,rfl⟩ := hv
    rintro ⟨r,hit⟩
    apply hz
    refine ⟨-t+r,?_⟩
    rw [plus,hit,←plus,neg_add_cancel,idFlow]
  have closed : IsClosed O := isOpen_compl_iff.mp oc
  have eq : O=univ := (show IsClopen O from ⟨closed,op⟩).eq_univ ⟨x,0,idFlow x⟩
  change y ∈ O
  rw [eq]
  exact mem_univ y

#print axioms strongQS_orbit_transitive

#print axioms strongQS_two_time_level_neighborhood
end QSR.MagneticOrbit
