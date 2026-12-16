import QSR.Release2.front_coupling.marked_chart

/-! The original transverse field is transported by the physical generator. -/
noncomputable section
namespace QSR.FrontCoordinates
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.RotationVariation QSR.FluxTransport QSR.TransverseFlux QSR.TokamakTaylor
open Matrix Set Filter Function Metric
open scoped Topology ContDiff
open private generator_total smooth_total from QSR.TransverseFlux
open private flow_variation linear_unique pathD from QSR.TokamakFlowInvariants
open private total_smooth from QSR.Release2.front_coupling.marked_tube

theorem transverse_smooth {Ω : Set V} {B : Field} {p : Scalar} (eq : Equilibrium Ω B p) {x : V}
    (ix : x∈Ω) : ContDiffAt ℝ ∞ (transverse B p) x := by
  have gt : ContDiffAt ℝ ∞ (grad (totalPressure p B)) x :=
    coordGradient.contDiff.contDiffAt.comp _ ((total_smooth eq ix).fderiv_right (m:=∞) (by simp))
  exact (crossCLM.contDiff.contDiffAt.comp _ (smoothAt_of_near eq.smoothB (subset_closure ix))).clm_apply gt

/-- Both metric covectors forming the cross product are Lie transported,
and the generator's divergence cancels the cofactor trace. -/
theorem transverse_commutes {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (ix : x∈Ω) :
    fderiv ℝ (transverse B p) x (u x)=fderiv ℝ u x (transverse B p x) := by
  let T := totalPressure p B
  have db := (smoothAt_of_near eq.smoothB (subset_closure ix)).differentiableAt (by simp)
  have du := (smoothAt_of_near qs.smoothU (subset_closure ix)).differentiableAt (by simp)
  have preserve : PreservesAt B u x := by
    refine ⟨db,du,sub_eq_zero.mp (interior_identities dom eq qs ix).2.1,?_⟩
    rw [show (fun z => B z ⬝ᵥ u z)=(fun z => u z ⬝ᵥ B z) by funext z; exact dotProduct_comm ..]
    exact qs.covectorEq _ ix
  have cv := (preservation_values preserve).1
  have ev : (fun y => fderiv ℝ T y (u y)) =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.mem_of_superset (dom.isOpen.mem_nhds ix) fun y hy => generator_total dom eq qs hy
  obtain ⟨dg,cg⟩ := grad_transport (smooth_total eq ix) du ev
  have dn := crossCLM.hasFDerivAt_of_bilinear db.hasFDerivAt dg.hasFDerivAt
  change fderiv ℝ (fun y => crossCLM (B y) (grad T y)) x (u x)=_
  rw [dn.fderiv]
  change B x ×₃ fderiv ℝ (grad T) x (u x) + fderiv ℝ B x (u x) ×₃ grad T x=_
  rw [cv,cg,←eval_fieldJet]
  have tr := cross_trace (fieldJet u x) (B x) (grad T x)
  rw [qs.divZero x ix,zero_smul] at tr
  simp only [map_neg,LinearMap.neg_apply]
  change _=(B x ×₃ grad T x) ᵥ* fieldJet u x
  rw [add_assoc] at tr
  rw [eq_neg_of_add_eq_zero_left tr]
  abel

theorem generator_pushes_transverse {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {J : Set ℝ} {D : Set (ℝ×ℝ)} {F : Cyl→V} (patch : GeneratorFlowPatch Ω u J D F)
    {w : ℝ×ℝ} (hw : w∈D) {t : ℝ} (ht : t∈J) {b : Cyl}
    (base : fderiv ℝ F (0,w) b=transverse B p (F (0,w))) :
    fderiv ℝ F (t,w) b=transverse B p (F (t,w)) := by
  let A := fun s : ℝ => fderiv ℝ u (F (s,w))
  have ca : ContinuousOn A J := by
    intro s hs
    have su := smoothAt_of_near qs.smoothU (subset_closure (patch.inside (s,w) ⟨hs,hw⟩))
    exact ((su.fderiv_right (m:=∞) (by simp)).continuousAt.comp (f:=fun t : ℝ => F (t,w))
      (pathD patch hw hs).continuousAt).continuousWithinAt
  apply linear_unique (f:=fun s => fderiv ℝ F (s,w) b) (g:=fun s => transverse B p (F (s,w)))
    patch.timeConvex patch.zeroMem ht ca (fun s hs => flow_variation qs patch hw hs b) _ base
  intro s hs
  have inside := patch.inside (s,w) ⟨hs,hw⟩
  have dz : DifferentiableAt ℝ (transverse B p) (F (s,w)) := (transverse_smooth eq inside).differentiableAt (by simp)
  have realDer := dz.hasFDerivAt.comp_hasDerivAt s (pathD patch hw hs)
  change HasDerivAt _ (fderiv ℝ u _ (transverse B p _)) s
  rw [←transverse_commutes dom eq qs inside]
  exact realDer

/-- Actual unnormalized components calculated on the initial physical section. -/
def pullBase (F : Cyl→V) (Y : Field) (w : ℝ×ℝ) : Cyl := (fderiv ℝ F (0,w)).inverse (Y (F (0,w)))

theorem pullBase_data {Ω : Set V} {u Y : Field} {J : Set ℝ} {D : Set (ℝ×ℝ)} {F : Cyl→V}
    (patch : GeneratorFlowPatch Ω u J D F) (sf : ContDiffOn ℝ ∞ F (J ×ˢ D))
    (sy : ∀ x∈Ω, ContDiffAt ℝ ∞ Y x) (bij : ∀ w∈D, Bijective (fderiv ℝ F (0,w))) :
    ContDiffOn ℝ ∞ (pullBase F Y) D ∧ ∀ w∈D, fderiv ℝ F (0,w) (pullBase F Y w)=Y (F (0,w)) := by
  have inv (w : ℝ×ℝ) (hw : w∈D) : (fderiv ℝ F (0,w)).IsInvertible := by
    let A := fderiv ℝ F (0,w)
    let L := (LinearEquiv.ofBijective A.toLinearMap (bij w hw)).toContinuousLinearEquiv
    exact ⟨L,rfl⟩
  refine ⟨?_,fun w hw => ((inv w hw).inverse_apply_eq.mp rfl).symm⟩
  intro w hw
  have m : ((0:ℝ),w)∈J ×ˢ D := ⟨patch.zeroMem,hw⟩
  have fs := sf.contDiffAt ((patch.timeOpen.prod patch.labelsOpen).mem_nhds m)
  have sectionMap : ContDiffAt ℝ ∞ (fun z : ℝ×ℝ => ((0:ℝ),z)) w := contDiffAt_const.prodMk contDiffAt_id
  have df := (fs.fderiv_right (m:=∞) (by simp)).comp w sectionMap
  have ys := (sy _ (patch.inside _ m)).comp w (fs.comp w sectionMap)
  exact (((inv w hw).contDiffAt_map_inverse.comp w df).clm_apply ys).contDiffWithinAt

#print axioms transverse_smooth
#print axioms transverse_commutes
#print axioms generator_pushes_transverse
#print axioms pullBase_data
end QSR.FrontCoordinates
