import QSR.Release2.mb.nearest_flow
import QSR.Release2.mb.b_crossing
import QSR.TokamakSphericalEnergy

/-! Along any physical magnetic trajectory in the regular region, lack of
a two-sided zero germ propagates. The speed multiplier may have either sign. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FrontPropagation
open QSR.MagneticCrossing Set Metric Filter Matrix
open scoped Topology ContDiff InnerProductSpace
open private point_norm from QSR.TokamakSphericalEnergy

private abbrev coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

private theorem physical_dist (x y : TokamakEuclidean) :
    dist x y = cartLength (coords x-coords y) := by
  rw [dist_eq_norm,← map_sub]
  exact (point_norm (x-y)).symm

private theorem physical_inner (x y : TokamakEuclidean) :
    ⟪x,y⟫_ℝ = coords x ⬝ᵥ coords y := by
  simp [PiLp.inner_apply,dotProduct,coords,mul_comm]

/-- If one point reached by a (possibly reversed) magnetic integral arc
has a full symmetry neighbourhood, its starting point has one as well. -/
theorem strongQS_magnetic_arc_zero_germ {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (v o : V) {γ : ℝ → V} {a b m : ℝ} (ord : a≤b)
    (cont : ContinuousOn γ (Icc a b))
    (inside : ∀ t∈Icc a b, γ t∈Ω ∧ grad ψ (γ t)≠0)
    (vel : ∀ t∈Ico a b, HasDerivAt γ (m • B (γ t)) t)
    (good : {x : V | variation (K v o) B x=0 ∧ act (K v o) ψ x=0}∈𝓝 (γ b)) :
    {x : V | variation (K v o) B x=0 ∧ act (K v o) ψ x=0}∈𝓝 (γ a) := by
  classical
  let G : Set V := {x : V | variation (K v o) B x=0 ∧ act (K v o) ψ x=0}
  let S := coords ⁻¹' (interior G)ᶜ
  let U := coords ⁻¹' {x : V | x∈Ω ∧ grad ψ x≠0}
  let X := fun q : TokamakEuclidean => coords.symm (m • B (coords q))
  let g := fun t : ℝ => coords.symm (γ t)
  have cS : IsClosed S := isOpen_interior.isClosed_compl.preimage coords.continuous
  have oU : IsOpen U := by
    apply IsOpen.preimage coords.continuous
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,reg⟩
    have smooth := smoothAt_of_near qs.flux.smoothFlux (subset_closure hx)
    have cg : ContinuousAt (grad ψ) x := by
      exact (coordGradient.contDiff.contDiffAt.comp _
        (smooth.fderiv_right (m:=∞) (by simp))).continuousAt
    exact inter_mem (dom.isOpen.mem_nhds hx) (cg.eventually_ne reg)
  have gc : ContinuousOn g (Icc a b) := coords.symm.continuous.comp_continuousOn cont
  have gi : MapsTo g (Icc a b) U := by
    intro t ht
    simpa only [g,U,mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using inside t ht
  have gv (t : ℝ) (ht : t∈Ico a b) : HasDerivAt g (X (g t)) t := by
    simpa only [g,X,ContinuousLinearEquiv.apply_symm_apply] using
      coords.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (vel t ht)
  have lip (x : TokamakEuclidean) (hx : x∈U) :
      ∃ k : NNReal, ∃ V ∈ 𝓝 x, LipschitzOnWith k X V := by
    have inΩ := (show coords x∈Ω ∧ grad ψ (coords x)≠0 from hx).1
    have smooth := smoothAt_of_near equ.smoothB (subset_closure inΩ)
    have sm : ContDiffAt ℝ 1 X x :=
      coords.symm.contDiff.contDiffAt.comp x (contDiffAt_const.smul
        ((smooth.of_le (by simp)).comp x coords.contDiff.contDiffAt))
    exact sm.exists_lipschitzOnWith
  have barrier (y : TokamakEuclidean) (hy : y∈U) (q : TokamakEuclidean)
      (ball : Metric.ball q (dist q y) ⊆ Sᶜ) (trans : ⟪q-y,X y⟫_ℝ≠0) : y∉S := by
    intro bad
    have reg : coords y∈Ω ∧ grad ψ (coords y)≠0 := hy
    have stop : G∉𝓝 (coords y) := fun h => bad (mem_interior_iff_mem_nhds.mpr h)
    have tang := magnetic_bad_ball_contact_tangent dom equ qs v o (o:=coords q) reg.1 reg.2 (by
      intro w hw
      have hw' : coords.symm w ∈ Metric.ball q (dist q y) := by
        rw [mem_ball,dist_comm q y,physical_dist,physical_dist,ContinuousLinearEquiv.apply_symm_apply]
        exact hw
      have yes : coords (coords.symm w)∈interior G := not_not.mp (ball hw')
      have inG : w∈interior G := by simpa only [coords.apply_symm_apply] using yes
      exact (interior_subset inG : w∈G)) stop
    apply trans
    rw [physical_inner,map_sub]
    change (coords q-coords y) ⬝ᵥ coords (coords.symm (m • B (coords y))) = 0
    rw [coords.apply_symm_apply,dotProduct_smul,smul_eq_mul,dotProduct_comm,
      show coords q-coords y = -(coords y-coords q) by abel,dotProduct_neg,tang,neg_zero,mul_zero]
  apply Classical.byContradiction
  intro start
  have gs : g a∈S := by simpa only [g,S,mem_preimage,mem_compl_iff,
    ContinuousLinearEquiv.apply_symm_apply,mem_interior_iff_mem_nhds] using start
  have ends := integral_arc_in_closed_of_ball_crossing cS oU gc gi gv lip barrier gs b ⟨ord,le_rfl⟩
  have goodEnd : coords (g b) ∈ interior G := by
    simpa only [g,ContinuousLinearEquiv.apply_symm_apply] using
      (mem_interior_iff_mem_nhds.mpr (show G∈𝓝 (γ b) from good))
  exact ends goodEnd

#print axioms strongQS_magnetic_arc_zero_germ
end QSR.Target
