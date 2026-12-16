import QSR.TokamakFlowTube
import Mathlib.Analysis.ODE.Gronwall

/-! Physical flow invariants in the true generator chart. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank QSR.TokamakTaylor Matrix Set Filter
open scoped ContDiff Topology Interval

/-- Signed Cartesian volume of the three image columns of the actual flow. -/
def generatorChartVolume (F : Cyl → V) (q : Cyl) : ℝ :=
  (fderiv ℝ F q et) ⬝ᵥ ((fderiv ℝ F q ex) ×₃ (fderiv ℝ F q ey))

theorem generatorChartVolume_eq_det (F : Cyl → V) (q : Cyl) :
    generatorChartVolume F q =
      Matrix.det (Matrix.transpose ![fderiv ℝ F q et, fderiv ℝ F q ex, fderiv ℝ F q ey]) := by
  rw [Matrix.det_transpose]
  exact triple_product_eq_det ..

private theorem flow_variation {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hq : StrongQS Ω B p ψ u) {J : Set ℝ} {D : Set (ℝ × ℝ)} {F : Cyl → V}
    (patch : GeneratorFlowPatch Ω u J D F) {w : ℝ × ℝ} (hw : w ∈ D) {s : ℝ} (hs : s ∈ J)
    (d : Cyl) : HasDerivAt (fun t => fderiv ℝ F (t,w) d)
      (fderiv ℝ u (F (s,w)) (fderiv ℝ F (s,w) d)) s := by
  let z := (s,w)
  have m : z ∈ J ×ˢ D := ⟨hs,hw⟩
  have sm := patch.regular z m
  have df := sm.differentiableAt (by norm_num)
  have dd := (sm.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have evalD (v : Cyl) := (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp z dd.hasFDerivAt
  have ode : (fun y => fderiv ℝ F y et) =ᶠ[𝓝 z] u ∘ F := by
    filter_upwards [(patch.timeOpen.prod patch.labelsOpen).mem_nhds m] with y hy using patch.velocity y hy
  have du := (smoothAt_of_near hq.smoothU (subset_closure (patch.inside z m))).differentiableAt (by simp)
  have mixed : fderiv ℝ (fderiv ℝ F) z et d = fderiv ℝ u (F z) (fderiv ℝ F z d) := by
    have eqn := DFunLike.congr_fun (ode.fderiv_eq (𝕜 := ℝ)) d
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ V et) ∘ fderiv ℝ F) z d = _ at eqn
    rw [(evalD et).fderiv,(du.hasFDerivAt.comp z df.hasFDerivAt).fderiv] at eqn
    rw [sm.isSymmSndFDerivAt (by norm_num) et d]
    exact eqn
  rw [← mixed]
  have arg : HasDerivAt (fun t : ℝ => (t,w)) et s := HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s w)
  exact (evalD d).comp_hasDerivAt (f := fun t : ℝ => (t,w)) s arg

private theorem trace_triple (A : Jet) (a b c : V) :
    a ⬝ᵥ ((b ×₃ (c ᵥ* A)) + ((b ᵥ* A) ×₃ c)) + (a ᵥ* A) ⬝ᵥ (b ×₃ c) =
      A.trace * (a ⬝ᵥ (b ×₃ c)) := by
  simp [Matrix.vecMul,Matrix.trace,Matrix.diag,cross_apply,dotProduct,Fin.sum_univ_three]
  ring

private theorem pathD {Ω : Set V} {u : Field} {J : Set ℝ} {D : Set (ℝ × ℝ)} {F : Cyl → V}
    (patch : GeneratorFlowPatch Ω u J D F) {w : ℝ × ℝ} (hw : w ∈ D) {s : ℝ} (hs : s ∈ J) :
    HasDerivAt (fun t => F (t,w)) (u (F (s,w))) s := by
  rw [← patch.velocity (s,w) ⟨hs,hw⟩]
  exact ((patch.regular _ ⟨hs,hw⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))

private theorem const_time {J : Set ℝ} (cv : Convex ℝ J) {t : ℝ} (h₀ : 0 ∈ J) (ht : t ∈ J)
    {f : ℝ → ℝ} (d : ∀ t ∈ J, HasDerivAt f 0 t) : f t = f 0 := by
  have bound := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
    (fun j hj => (d j hj).hasDerivWithinAt) (C := 0) (fun _ _ => by simp) h₀ ht
  simpa [← dist_eq_norm] using bound

/-- The signed volume and all three components of the physical magnetic covector
are independent of time. This does not require invertibility of the chart derivative. -/
theorem strongQS_generator_flow_volume_covector {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {J : Set ℝ} {D : Set (ℝ × ℝ)} {F : Cyl → V} (patch : GeneratorFlowPatch Ω u J D F)
    {w : ℝ × ℝ} (hw : w ∈ D) {t : ℝ} (ht : t ∈ J) :
    generatorChartVolume F (t,w) = generatorChartVolume F (0,w) ∧
    ∀ v : Cyl, B (F (t,w)) ⬝ᵥ fderiv ℝ F (t,w) v = B (F (0,w)) ⬝ᵥ fderiv ℝ F (0,w) v := by
  constructor
  · apply const_time (f := fun s => generatorChartVolume F (s,w)) patch.timeConvex patch.zeroMem ht
    intro s hs
    have col := flow_variation hq patch hw hs
    have d := dotCLM.hasDerivAt_of_bilinear (col et) (crossCLM.hasDerivAt_of_bilinear (col ex) (col ey))
    have e := trace_triple (fieldJet u (F (s,w))) (fderiv ℝ F (s,w) et) (fderiv ℝ F (s,w) ex)
      (fderiv ℝ F (s,w) ey)
    simp only [eval_fieldJet,hq.divZero _ (patch.inside (s,w) ⟨hs,hw⟩),zero_mul] at e
    exact e ▸ d
  · intro d
    apply const_time (f := fun s => B (F (s,w)) ⬝ᵥ fderiv ℝ F (s,w) d) patch.timeConvex patch.zeroMem ht
    intro s hs
    let x := F (s,w)
    let v := fderiv ℝ F (s,w) d
    have inside := patch.inside (s,w) ⟨hs,hw⟩
    have db := (smoothAt_of_near he.smoothB (subset_closure inside)).differentiableAt (by simp)
    have du := (smoothAt_of_near hq.smoothU (subset_closure inside)).differentiableAt (by simp)
    have cov : PreservesAt B u x := by
      refine ⟨db,du,sub_eq_zero.mp (interior_identities ho he hq inside).2.1,?_⟩
      rw [show (fun z => B z ⬝ᵥ u z) = (fun z => u z ⬝ᵥ B z) by funext z; exact dotProduct_comm ..]
      exact hq.covectorEq _ inside
    have vanish : B x ⬝ᵥ fderiv ℝ u x v + fderiv ℝ B x (u x) ⬝ᵥ v = 0 := by
      rw [(preservation_values cov).1,neg_dotProduct,dotProduct_comm (_ *ᵥ _) v,dotProduct_mulVec,
        eval_fieldJet,dotProduct_comm,add_neg_cancel]
    exact vanish ▸ dotCLM.hasDerivAt_of_bilinear
      (db.hasFDerivAt.comp_hasDerivAt s (pathD patch hw hs)) (flow_variation hq patch hw hs d)

/-- The longitudinal component of the magnetic covector is the physical scalar (B·u). -/
theorem strongQS_generator_flow_magnetic_dot_generator {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {J : Set ℝ} {D : Set (ℝ × ℝ)} {F : Cyl → V} (patch : GeneratorFlowPatch Ω u J D F)
    {w : ℝ × ℝ} (hw : w ∈ D) {t : ℝ} (ht : t ∈ J) :
    B (F (t,w)) ⬝ᵥ u (F (t,w)) = B (F (0,w)) ⬝ᵥ u (F (0,w)) := by
  have e := (strongQS_generator_flow_volume_covector ho he hq patch hw ht).2 (1,0)
  rwa [patch.velocity (t,w) ⟨ht,hw⟩, patch.velocity (0,w) ⟨patch.zeroMem,hw⟩] at e

private theorem linear_unique {J : Set ℝ} (cv : Convex ℝ J) {t : ℝ} (h₀ : 0 ∈ J) (ht : t ∈ J)
    {A : ℝ → V →L[ℝ] V} {f g : ℝ → V} (ca : ContinuousOn A J)
    (df : ∀ s ∈ J, HasDerivAt f (A s (f s)) s) (dg : ∀ s ∈ J, HasDerivAt g (A s (g s)) s)
    (base : f 0 = g 0) : f t = g t := by
  let U := uIcc 0 t
  have cover : U ⊆ J := cv.ordConnected.uIcc_subset h₀ ht
  obtain ⟨M,bound⟩ := isCompact_uIcc.exists_bound_of_continuousOn (ca.mono cover)
  have lip (s : ℝ) (hs : s ∈ U) : LipschitzWith (Real.toNNReal M) (A s) :=
    (A s).lipschitz.weaken (by exact_mod_cast (bound s hs).trans (Real.le_coe_toNNReal M))
  have cf : ContinuousOn f U := fun s hs => (df s (cover hs)).continuousAt.continuousWithinAt
  have cg : ContinuousOn g U := fun s hs => (dg s (cover hs)).continuousAt.continuousWithinAt
  rcases le_total 0 t with pos | neg
  · have e : U = Icc 0 t := uIcc_of_le pos
    rw [e] at cover lip cf cg
    exact ODE_solution_unique_of_mem_Icc_right (v := fun s => A s) (s := fun _ => univ)
      (fun s hs => (lip s (Ico_subset_Icc_self hs)).lipschitzOnWith)
      cf (fun s hs => (df s (cover (Ico_subset_Icc_self hs))).hasDerivWithinAt) (fun _ _ => trivial)
      cg (fun s hs => (dg s (cover (Ico_subset_Icc_self hs))).hasDerivWithinAt) (fun _ _ => trivial)
      base (right_mem_Icc.mpr pos)
  · have e : U = Icc t 0 := uIcc_of_ge neg
    rw [e] at cover lip cf cg
    exact ODE_solution_unique_of_mem_Icc_left (v := fun s => A s) (s := fun _ => univ)
      (fun s hs => (lip s (Ioc_subset_Icc_self hs)).lipschitzOnWith)
      cf (fun s hs => (df s (cover (Ioc_subset_Icc_self hs))).hasDerivWithinAt) (fun _ _ => trivial)
      cg (fun s hs => (dg s (cover (Ioc_subset_Icc_self hs))).hasDerivWithinAt) (fun _ _ => trivial)
      base (left_mem_Icc.mpr neg)

/-- A fixed label tangent equal to the initial magnetic vector evolves to the
actual magnetic vector. Both satisfy the same linear variational equation. -/
theorem strongQS_generator_pushes_magnetic_field {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {J : Set ℝ} {D : Set (ℝ × ℝ)} {F : Cyl → V} (patch : GeneratorFlowPatch Ω u J D F)
    {w : ℝ × ℝ} (hw : w ∈ D) {t : ℝ} (ht : t ∈ J)
    {b : Cyl} (base : fderiv ℝ F (0,w) b = B (F (0,w))) :
    fderiv ℝ F (t,w) b = B (F (t,w)) := by
  let A := fun s : ℝ => fderiv ℝ u (F (s,w))
  have ca : ContinuousOn A J := by
    intro s hs
    have su := smoothAt_of_near hq.smoothU (subset_closure (patch.inside (s,w) ⟨hs,hw⟩))
    have path : ContinuousAt (fun t : ℝ => F (t,w)) s := (pathD patch hw hs).continuousAt
    exact ((su.fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (f := fun t : ℝ => F (t,w)) path).continuousWithinAt
  apply linear_unique (f := fun s => fderiv ℝ F (s,w) b) (g := fun s => B (F (s,w)))
    patch.timeConvex patch.zeroMem ht ca (fun s hs => flow_variation hq patch hw hs b) _ base
  intro s hs
  have inside := patch.inside (s,w) ⟨hs,hw⟩
  have db := (smoothAt_of_near he.smoothB (subset_closure inside)).differentiableAt (by simp)
  have comm := sub_eq_zero.mp (interior_identities ho he hq inside).2.1
  exact comm ▸ db.hasFDerivAt.comp_hasDerivAt s (pathD patch hw hs)

/-- Actual field components on the initial section of the true flow chart. -/
def generatorChartMagnetic (F : Cyl → V) (B : Field) (w : ℝ × ℝ) : Cyl :=
  (fderiv ℝ F (0,w)).inverse (B (F (0,w)))

/-- The original strong-QS fields supply a smooth full-period, locally invertible
flow chart. In this very chart its volume, pulled-back magnetic covector, and
contravariant magnetic components are independent of time; the latter are smooth
and computed by inversion of the initial Jacobian. -/
theorem strongQS_axis_flow_tensor_invariants {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (J : Set ℝ) (r T H : ℝ) (F : Cyl → V), 0 < r ∧ 0 < T ∧ T ∈ J ∧ 0 < H ∧
      GeneratorFlowPatch Ω u J (Metric.ball 0 r) F ∧ ContDiffOn ℝ ∞ F (J ×ˢ Metric.ball 0 r) ∧
      {x ∈ closure Ω | grad ψ x = 0} = (fun t : ℝ => F (t,0)) '' J ∧
      (∀ w ∈ Metric.ball 0 r, F (T,w) = F (0,w)) ∧
      ContDiffOn ℝ ∞ (generatorChartMagnetic F B) (Metric.ball 0 r) ∧
      ∀ q ∈ J ×ˢ Metric.ball 0 r, Function.Bijective (fderiv ℝ F q) ∧
        (strength B (F q)-H,alongB B (F q)) = q.2 ∧
        generatorChartVolume F q = generatorChartVolume F (0,q.2) ∧
        fderiv ℝ F q (generatorChartMagnetic F B q.2) = B (F q) ∧
        ∀ d : Cyl, B (F q) ⬝ᵥ fderiv ℝ F q d = B (F (0,q.2)) ⬝ᵥ fderiv ℝ F (0,q.2) d := by
  obtain ⟨J,r,T,H,F,rp,tp,tm,hp,patch,smooth,labels,axis,ret,localInv⟩ :=
    strongQS_axis_regular_periodic_flow_tube ho he hq
  have invert (w : ℝ × ℝ) (hw : w ∈ Metric.ball 0 r) : (fderiv ℝ F (0,w)).IsInvertible := by
    let A := fderiv ℝ F (0,w)
    let L := (LinearEquiv.ofBijective A.toLinearMap (localInv (0,w) ⟨patch.zeroMem,hw⟩).1).toContinuousLinearEquiv
    exact ⟨L,rfl⟩
  refine ⟨J,r,T,H,F,rp,tp,tm,hp,patch,smooth,axis,ret,?_,?_⟩
  · intro w hw
    have m : ((0:ℝ),w) ∈ J ×ˢ Metric.ball 0 r := ⟨patch.zeroMem,hw⟩
    have fs := smooth.contDiffAt ((patch.timeOpen.prod Metric.isOpen_ball).mem_nhds m)
    have sectionMap : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => ((0:ℝ),z)) w := contDiffAt_const.prodMk contDiffAt_id
    have df := (fs.fderiv_right (m := ∞) (by simp)).comp w sectionMap
    have bsm := (smoothAt_of_near he.smoothB (subset_closure (patch.inside _ m))).comp w (fs.comp w sectionMap)
    exact (((invert w hw).contDiffAt_map_inverse.comp w df).clm_apply bsm).contDiffWithinAt
  · rintro ⟨t,w⟩ m
    have tens := strongQS_generator_flow_volume_covector ho he hq patch m.2 m.1
    refine ⟨(localInv (t,w) m).1,labels (t,w) m,tens.1,?_,tens.2⟩
    apply strongQS_generator_pushes_magnetic_field ho he hq patch m.2 m.1
    exact ((invert w m.2).inverse_apply_eq.mp rfl).symm

#print axioms generatorChartVolume_eq_det
#print axioms strongQS_generator_flow_volume_covector
#print axioms strongQS_generator_flow_magnetic_dot_generator
#print axioms strongQS_generator_pushes_magnetic_field
#print axioms strongQS_axis_flow_tensor_invariants
end QSR.Target
