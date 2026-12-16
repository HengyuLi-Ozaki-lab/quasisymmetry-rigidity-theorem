import QSR.TokamakFlowTube
import QSR.TokamakAxisFrame

/-! The moving physical first jet of the actual time chart, reconstructed
directly from magnetic observations and the conserved magnetic covector. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank QSR.TokamakTaylor QSR.CircleElimination
open Matrix Set Filter Function
open scoped Topology ContDiff

private theorem label_pairing {Ω : Set V} {B u : Field} {p : Scalar} {I : Set ℝ} {D : Set Plane}
    {F : Cyl → V} (he : Equilibrium Ω B p) (patch : GeneratorFlowPatch Ω u I D F) {H : ℝ}
    (obs : ∀ q ∈ I ×ˢ D, (strength B (F q)-H,alongB B (F q)) = q.2)
    {q : Cyl} (hq : q ∈ I ×ˢ D) (v : Cyl) :
    grad (strength B) (F q) ⬝ᵥ fderiv ℝ F q v = v.2.1 ∧
    grad (alongB B) (F q) ⬝ᵥ fderiv ℝ F q v = v.2.2 := by
  have eg : (fun y => (strength B (F y)-H,alongB B (F y))) =ᶠ[𝓝 q] Prod.snd :=
    Filter.mem_of_superset ((patch.timeOpen.prod patch.labelsOpen).mem_nhds hq) fun y hy => obs y hy
  have data := data_smooth (smoothAt_of_near he.smoothB (subset_closure (patch.inside q hq)))
  have dp := ((patch.regular q hq).differentiableAt (by norm_num)).hasFDerivAt
  have df := (((data.1.differentiableAt (by simp)).hasFDerivAt.comp q dp).sub_const H).prodMk
    ((data.2.1.differentiableAt (by simp)).hasFDerivAt.comp q dp)
  have eqn := DFunLike.congr_fun (eg.fderiv_eq (𝕜 := ℝ)) v
  change fderiv ℝ (fun y => ((strength B ∘ F) y-H,(alongB B ∘ F) y)) q v = _ at eqn
  rw [df.fderiv,fderiv_snd] at eqn
  constructor
  · rw [dotProduct_comm, eval_grad]
    exact congrArg Prod.fst eqn
  · rw [dotProduct_comm, eval_grad]
    exact congrArg Prod.snd eqn

theorem tokamak_chart_derivative_of_frame_transport {Ω : Set V} {B u : Field} {p ψ : Scalar} {I : Set ℝ} {D : Set Plane}
    {F : Cyl → V} (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (patch : GeneratorFlowPatch Ω u I D F) {H : ℝ}
    (obs : ∀ q ∈ I ×ˢ D, (strength B (F q)-H,alongB B (F q)) = q.2)
    (center : (0 : Plane) ∈ D) {t : ℝ} (ht : t ∈ I)
    (z0 : grad ψ (F (0,0)) = 0) (zt : grad ψ (F (t,0)) = 0)
    (U : V ≃L[ℝ] V) (metric : ∀ x y : V, U x ⬝ᵥ U y = x ⬝ᵥ y)
    (bu : U (B (F (0,0))) = B (F (t,0)))
    (gh : U (grad (strength B) (F (0,0))) = grad (strength B) (F (t,0)))
    (gg : U (grad (alongB B) (F (0,0))) = grad (alongB B) (F (t,0))) :
    ∀ v : Cyl, fderiv ℝ F (t,0) v = U (fderiv ℝ F (0,0) v) := by
  let x := F (0,0)
  let y := F (t,0)
  have m0 : ((0:ℝ),(0:Plane)) ∈ I ×ˢ D := ⟨patch.zeroMem,center⟩
  have mt : (t,(0:Plane)) ∈ I ×ˢ D := ⟨ht,center⟩
  have hy := subset_closure (patch.inside _ mt)
  have hx := subset_closure (patch.inside _ m0)
  obtain ⟨c,_,_,_,geom⟩ := strongQS_axis_geometry ho he hq
  have time : fderiv ℝ F (t,0) (1,0) = U (fderiv ℝ F (0,0) (1,0)) := by
    rw [patch.velocity _ mt,patch.velocity _ m0,(geom _ hx z0).1,(geom _ hy zt).1,map_smul,bu]
  have crossSection (w : Plane) : fderiv ℝ F (t,0) (0,w) = U (fderiv ℝ F (0,0) (0,w)) := by
    let v : Cyl := (0,w)
    have bt := (strongQS_generator_flow_observations ho he hq patch ht center).2.2 w
    have atT := label_pairing he patch obs mt v
    have at0 := label_pairing he patch obs m0 v
    apply sub_eq_zero.mp
    apply separates (strongQS_axis_rank ho he hq hy zt)
    · rw [dotProduct_sub,← bu,metric,bu]
      exact sub_eq_zero.mpr bt
    · rw [dotProduct_sub,← gh,metric,gh]
      exact sub_eq_zero.mpr (atT.1.trans at0.1.symm)
    · rw [dotProduct_sub,← gg,metric,gg]
      exact sub_eq_zero.mpr (atT.2.trans at0.2.symm)
  intro v
  have split : v = v.1 • ((1,0) : Cyl) + (0,v.2) := by ext <;> simp
  conv_lhs => rw [split,map_add,map_smul,time,crossSection]
  conv_rhs => rw [split,map_add,map_smul,map_add,map_smul]

/-- For a circular magnetic axis the full first derivative of a true periodic
generator chart moves by rigid rotations, in actual magnetic observation
labels. The chart, radius and common positive return time are constructed. -/
theorem strongQS_circle_equivariant_first_jet {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a c : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-c) = 0 ∧ (y-c) ⬝ᵥ (y-c) = R₂) :
    ∃ (I : Set ℝ) (r T H : ℝ) (F : Cyl → V), 0 < r ∧ 0 < T ∧ T ∈ I ∧ 0 < H ∧
      GeneratorFlowPatch Ω u I (Metric.ball 0 r) F ∧ ContDiffOn ℝ ∞ F (I ×ˢ Metric.ball 0 r) ∧
      (∀ q ∈ I ×ˢ Metric.ball 0 r, (strength B (F q)-H, alongB B (F q)) = q.2) ∧
      {x ∈ closure Ω | grad ψ x = 0} = (fun t : ℝ => F (t,0)) '' I ∧
      (∀ w ∈ Metric.ball 0 r, F (T,w) = F (0,w)) ∧
      (∀ q ∈ I ×ˢ Metric.ball 0 r, Bijective (fderiv ℝ F q)) ∧
      ∀ t ∈ I, ∀ U : V ≃L[ℝ] V, (∀ x y : V, U x ⬝ᵥ U y = x ⬝ᵥ y) →
        (∀ x y : V, U (x ×₃ y) = U x ×₃ U y) → U a = a →
        U (F (0,0)-c) = F (t,0)-c →
        ∀ v : Cyl, fderiv ℝ F (t,0) v = U (fderiv ℝ F (0,0) v) := by
  obtain ⟨I,r,T,H,F,hr,hT,ti,hH,patch,smooth,labels,axis,period,invert⟩ :=
    strongQS_axis_regular_periodic_flow_tube ho he hq
  refine ⟨I,r,T,H,F,hr,hT,ti,hH,patch,smooth,labels,axis,period,fun q m => (invert q m).1,?_⟩
  intro t ht U metric orient norm rad
  have crit (s : ℝ) (hs : s ∈ I) : F (s,0) ∈ {x ∈ closure Ω | grad ψ x = 0} :=
    axis ▸ mem_image_of_mem (fun z : ℝ => F (z,0)) hs
  have x := crit 0 patch.zeroMem
  have y := crit t ht
  obtain ⟨bu,gh,gg⟩ := strongQS_circle_axis_frame_transport ho he hq an rp circle x.1 x.2
    y.1 y.2 U metric orient norm rad
  exact tokamak_chart_derivative_of_frame_transport ho he hq patch labels (Metric.mem_ball_self hr) ht x.2 y.2 U metric bu gh gg

#print axioms tokamak_chart_derivative_of_frame_transport
#print axioms strongQS_circle_equivariant_first_jet

end QSR.Target
