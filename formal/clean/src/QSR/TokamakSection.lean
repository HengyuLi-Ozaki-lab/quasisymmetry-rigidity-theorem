import QSR.AxisStrength
import QSR.RankNecessity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The height and the two genuine first integrals give local coordinates at an
original critical-axis point. The affine disk used by the return theorem is constructed. -/

noncomputable section

namespace QSR.Target

open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank Matrix Set Filter
open scoped ContDiff Topology

/-- The normal is held fixed at the base point when measuring height. -/
def axisSectionCoordinates (B : Field) (x y : V) : V :=
  ![B x ⬝ᵥ y, strength B y, alongB B y]

/-- Labels of the affine section through a chosen mark. -/
abbrev AxisSectionPlane (B : Field) (x : V) := LinearMap.ker (dotCLM (B x)).toLinearMap

/-- At any original critical mark the height and the two observations are a smooth
coordinate germ. Its derivative is the matrix of the three physical frame rows. -/
theorem strongQS_axis_section_coordinates {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
    ∃ e : PartialHomeomorph V V, (e : V → V) = axisSectionCoordinates B x ∧ x ∈ e.source ∧
      ContDiffAt ℝ ∞ (axisSectionCoordinates B x) x ∧
      ContDiffAt ℝ ∞ e.symm (axisSectionCoordinates B x x) := by
  classical
  have data := data_smooth (smoothAt_of_near he.smoothB hx)
  let f := axisSectionCoordinates B x
  let M := intrinsicAxisFrame B x
  have det : M.det ≠ 0 := by
    simpa only [M,intrinsicAxisFrame,← triple_product_eq_det] using strongQS_axis_rank ho he hq hx hz
  have inj : Function.Injective M.mulVecLin := by
    intro v w eqn
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_mulVec_eq_zero det
    change M.mulVecLin (v-w) = _
    rw [map_sub,eqn,sub_self]
  let L := (LinearEquiv.ofBijective M.mulVecLin
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have dc : ContDiffAt ℝ ∞ f x := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact (dotCLM (B x)).contDiff.contDiffAt
    · exact data.1
    · exact data.2.1
  have derivative : HasFDerivAt f (L : V →L[ℝ] V) x := by
    apply hasFDerivAt_pi''
    intro i
    fin_cases i
    · convert (dotCLM (B x)).hasFDerivAt using 1
    · convert (data.1.differentiableAt (by simp)).hasFDerivAt using 1
      ext v
      change grad (strength B) x ⬝ᵥ v = fderiv ℝ (strength B) x v
      rw [dotProduct_comm,eval_grad]
    · convert (data.2.1.differentiableAt (by simp)).hasFDerivAt using 1
      ext v
      change grad (alongB B) x ⬝ᵥ v = fderiv ℝ (alongB B) x v
      rw [dotProduct_comm,eval_grad]
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let e := dc.toPartialHomeomorph f derivative hn
  exact ⟨e,rfl,dc.mem_toPartialHomeomorph_source derivative hn,dc,dc.to_localInverse derivative hn⟩

/-- A genuine two-dimensional transverse disk with positive radius, containing
only interior points, on which (h,g) are injective. Both the transverse velocity
and the coefficient used in the return-time identity are nonzero throughout. -/
theorem strongQS_axis_section_disk {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
    Module.finrank ℝ (AxisSectionPlane B x) = 2 ∧
    ∃ r : ℝ, 0 < r ∧
      (∀ w ∈ Metric.ball (0 : AxisSectionPlane B x) r,
        let y := x + (w : V)
        y ∈ Ω ∧ B x ⬝ᵥ u y ≠ 0 ∧ B y ⬝ᵥ u y ≠ 0) ∧
      InjOn (fun w : AxisSectionPlane B x =>
        (strength B (x+(w:V)), alongB B (x+(w:V)))) (Metric.ball 0 r) := by
  classical
  obtain ⟨e,eqe,src,_,_⟩ := strongQS_axis_section_coordinates ho he hq hx hz
  obtain ⟨c,H,cn,Hp,geo⟩ := strongQS_axis_geometry ho he hq
  have gp := geo x hx hz
  have bb : B x ⬝ᵥ B x ≠ 0 := gp.2.1.trans_ne Hp.ne'
  have lin : (dotCLM (B x)).toLinearMap ≠ 0 := by
    intro zero
    apply bb
    exact LinearMap.congr_fun zero (B x)
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero lin
  change Module.finrank ℝ (AxisSectionPlane B x) + 1 = Module.finrank ℝ V at dim
  have three : Module.finrank ℝ V = 3 := by simp [V]
  rw [three] at dim
  refine ⟨by omega,?_⟩
  obtain ⟨_,_,inside,crit,_⟩ := hq.flux.axis
  have xin := inside ((crit x hx).mp hz)
  have nb : B x ⬝ᵥ u x ≠ 0 := by
    rw [gp.1,dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero cn bb
  have db := (smoothAt_of_near he.smoothB hx).differentiableAt (by simp)
  have du := (smoothAt_of_near hq.smoothU hx).differentiableAt (by simp)
  have uu := (smoothAt_of_near hq.smoothU hx).continuousAt
  have n₁ : ∀ᶠ y in 𝓝 x, B x ⬝ᵥ u y ≠ 0 := ((dotCLM (B x)).continuous.continuousAt.comp uu).eventually_ne nb
  have n₂ : ∀ᶠ y in 𝓝 x, B y ⬝ᵥ u y ≠ 0 := ((dotCLM.differentiableAt.comp x db).clm_apply du).continuousAt.eventually_ne nb
  let sectionPoint := fun w : AxisSectionPlane B x => x+(w:V)
  have tending : Tendsto sectionPoint (𝓝 0) (𝓝 x) := by
    have cont : Continuous sectionPoint := continuous_const.add continuous_subtype_val
    simpa [sectionPoint] using (cont.continuousAt (x := 0)).tendsto
  have near : ∀ᶠ w in 𝓝 (0 : AxisSectionPlane B x), sectionPoint w ∈ e.source ∧
      sectionPoint w ∈ Ω ∧ B x ⬝ᵥ u (sectionPoint w) ≠ 0 ∧ B (sectionPoint w) ⬝ᵥ u (sectionPoint w) ≠ 0 := by
    apply tending.eventually (p := fun y => y ∈ e.source ∧ y ∈ Ω ∧ B x ⬝ᵥ u y ≠ 0 ∧ B y ⬝ᵥ u y ≠ 0)
    filter_upwards [e.open_source.mem_nhds src,ho.isOpen.mem_nhds xin,n₁,n₂] with y ys yi yt yn
    exact ⟨ys,yi,yt,yn⟩
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨r,hr,fun w hw => (ball hw).2,?_⟩
  intro w hw v hv obs
  have height (z : AxisSectionPlane B x) : B x ⬝ᵥ sectionPoint z = B x ⬝ᵥ x := by
    change B x ⬝ᵥ (x+(z:V)) = _
    rw [dotProduct_add,show B x ⬝ᵥ (z:V) = 0 from z.2,add_zero]
  have same : e (sectionPoint w) = e (sectionPoint v) := by
    rw [eqe]
    funext i
    fin_cases i
    · exact (height w).trans (height v).symm
    · exact congrArg Prod.fst obs
    · exact congrArg Prod.snd obs
  exact Subtype.ext (add_left_cancel (e.injOn (ball hw).1 (ball hv).1 same))

#print axioms strongQS_axis_section_coordinates
#print axioms strongQS_axis_section_disk

end QSR.Target
