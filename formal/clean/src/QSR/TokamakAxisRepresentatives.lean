import QSR.TokamakGlobalTensors

/-! All physical points of a circular magnetic axis have representatives in a
single half-open fundamental interval of the same generator chart. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination QSR.FluxTransport Matrix Set Filter Function
open scoped ContDiff Topology

/-- Every point of the original critical set has a true chart preimage in
[0,T). At this preimage the periodic extension agrees with the original chart
on a joint open neighbourhood in all three label-time coordinates. -/
theorem tokamak_circle_axis_representatives {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔
      a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    {I : Set ℝ} {D : Set Plane} {F : Cyl → V} {H T : ℝ}
    (patch : GeneratorFlowPatch Ω u I D F) (fs : ContDiffOn ℝ ∞ F (I ×ˢ D))
    (center : (0:Plane)∈D) (hT : 0<T) (endT : T∈I)
    (labels : ∀ q ∈ I ×ˢ D, (strength B (F q)-H,alongB B (F q))=q.2)
    (axis : {x ∈ closure Ω | grad ψ x = 0} = (fun t : ℝ => F (t,0)) '' I)
    (loop : ∀ w∈D, F (T,w)=F (0,w)) (x : V) (hx : x∈closure Ω) (critical : grad ψ x=0) :
    ∃ s ∈ Ico 0 T, s∈I ∧ F (s,0)=x ∧ tokamakPeriodicFlow hT F =ᶠ[𝓝 (s,0)] F := by
  have phys (t : ℝ) (ht : t∈I) : grad ψ (F (t,0))=0 := by
    have m : F (t,0)∈{x ∈ closure Ω | grad ψ x = 0} := axis ▸ mem_image_of_mem (fun z : ℝ => F (z,0)) ht
    exact m.2
  obtain ⟨l,_,turn,curve⟩ := strongQS_circle_flow_turn_data ho he hq an rp circle
    patch center labels phys endT (loop 0 center)
  obtain ⟨t,ht,value⟩ := axis ▸ (show x∈{y ∈ closure Ω | grad ψ y = 0} from ⟨hx,critical⟩)
  let s := toIcoMod hT 0 t
  have hs : s∈Ico 0 T := toIcoMod_mem_Ico' hT t
  have sI : s∈I := patch.timeConvex.ordConnected.out patch.zeroMem endT (Ico_subset_Icc_self hs)
  have equalTurn : tokamakTurn (l • a) t = tokamakTurn (l • a) s := by
    have e := turn.zsmul (toIcoDiv hT 0 t) s
    rwa [show s + toIcoDiv hT 0 t • T=t from toIcoMod_add_toIcoDiv_zsmul hT 0 t] at e
  have same : F (s,0)=F (t,0) := by
    have minus : F (s,0)-o=F (t,0)-o := by rw [(curve s sI).1,(curve t ht).1,equalTurn]
    exact sub_left_inj.mp minus
  have su (y : V) (hy : y∈Ω) : ContDiffAt ℝ 1 u y :=
    (smoothAt_of_near hq.smoothU (subset_closure hy)).of_le (by simp)
  have agree := (tokamak_periodic_flow_extension patch fs su hT endT loop).2.2 (s,0)
    ⟨Ico_subset_Icc_self hs,center⟩
  exact ⟨s,hs,sI,same.trans value,agree⟩

#print axioms tokamak_circle_axis_representatives
end QSR.Target
