import QSR.TokamakSection
import QSR.TokamakSectionHit

/-! An actual generator patch containing a positive central return has the same
return time on a full transverse disk, with no candidate return map as an input. -/

noncomputable section

namespace QSR.Target

open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank Matrix Set Filter
open scoped ContDiff Topology

/-- A local affine section and one return of its central trajectory force all
nearby trajectories to return to their own initial point at that exact time. -/
theorem strongQS_axis_uniform_return_on_disk {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0)
    {I : Set ℝ} {D : Set (AxisSectionPlane B x)} {F : ℝ × AxisSectionPlane B x → V}
    (patch : GeneratorFlowPatch Ω u I D F) (mark : 0 ∈ D)
    (initial : (fun w => F (0,w)) =ᶠ[𝓝 0] fun w => x + (w:V))
    {T₀ : ℝ} (ht : T₀ ∈ I) (pos : 0 < T₀) (center : F (T₀,0) = F (0,0)) :
    ∃ r > 0, Metric.ball (0 : AxisSectionPlane B x) r ⊆ D ∧
      ∀ w ∈ Metric.ball (0 : AxisSectionPlane B x) r,
        F (T₀,w) = F (0,w) ∧ F (0,w) = x + (w:V) := by
  obtain ⟨e,eqe,src,_,_⟩ := strongQS_axis_section_coordinates ho he hq hx hz
  obtain ⟨_,r₁,hr₁,regular,coordinates⟩ := strongQS_axis_section_disk ho he hq hx hz
  have base : F (0,0) = x := by simpa using initial.eq_of_nhds
  let ell := dotCLM (B x)
  have trans : ell (u (F (0,0))) ≠ 0 := by
    rw [base]
    simpa [ell] using (regular 0 (Metric.mem_ball_self hr₁)).2.1
  obtain ⟨T,Tmark,hitlim,_,ε,hε,subsetD,hits⟩ :=
    generator_transverse_section_hit_time patch ht mark pos center ell trans
  rw [base] at hitlim
  have startNear : Tendsto (fun w => F (0,w)) (𝓝 0) (𝓝 x) := by
    have cont : Continuous (fun w : AxisSectionPlane B x => x + (w:V)) :=
      continuous_const.add continuous_subtype_val
    apply Tendsto.congr' initial.symm
    simpa using (cont.continuousAt (x := 0)).tendsto
  have good : ∀ᶠ w in 𝓝 (0 : AxisSectionPlane B x),
      w ∈ Metric.ball 0 ε ∧ w ∈ Metric.ball 0 r₁ ∧ F (0,w) = x + (w:V) ∧
        F (0,w) ∈ e.source ∧ F (T w,w) ∈ e.source := by
    filter_upwards [Metric.ball_mem_nhds 0 hε, Metric.ball_mem_nhds 0 hr₁, initial,
      startNear (e.open_source.mem_nhds src), hitlim (e.open_source.mem_nhds src)]
        with w wi wr eqn ys yt using ⟨wi,wr,eqn,ys,yt⟩
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp good
  let A := Metric.ball (0 : AxisSectionPlane B x) r
  have incl : A ⊆ D := fun w hw => subsetD (small hw).1
  have fst (w : AxisSectionPlane B x) (hw : w ∈ A) := (small hw).2.2.1
  have endpoint (w : AxisSectionPlane B x) (hw : w ∈ A) : F (T w,w) = F (0,w) := by
    obtain ⟨_,_,inI,height⟩ := hits w (small hw).1
    have ob := strongQS_generator_flow_observations ho he hq patch inI (incl hw)
    apply e.injOn (small hw).2.2.2.2 (small hw).2.2.2.1
    rw [eqe]
    funext i
    fin_cases i
    · change ell (F (T w,w)) = ell (F (0,w))
      rw [height,base,fst w hw,map_add,show ell (w:V) = 0 from w.2,add_zero]
    · exact ob.1
    · exact ob.2.1
  have subpatch : GeneratorFlowPatch Ω u I A F :=
    ⟨patch.timeOpen,patch.timeConvex,patch.zeroMem,Metric.isOpen_ball,
     fun z h => patch.inside z ⟨h.1,incl h.2⟩, fun z h => patch.regular z ⟨h.1,incl h.2⟩,
     fun z h => patch.velocity z ⟨h.1,incl h.2⟩⟩
  have coord : InjOn (fun w => (strength B (F (0,w)),alongB B (F (0,w)))) A := by
    intro w hw v hv equal
    dsimp only at equal
    rw [fst w hw,fst v hv] at equal
    exact coordinates (small hw).2.1 (small hv).2.1 equal
  have nonorth (w : AxisSectionPlane B x) (hw : w ∈ A) :
      B (F (0,w)) ⬝ᵥ u (F (0,w)) ≠ 0 := by
    rw [fst w hw]
    exact (regular w (small hw).2.1).2.2
  obtain ⟨_,uniform⟩ := strongQS_generator_return_time_constant ho he hq subpatch (convex_ball _ _)
    (fun w hw => ((hits w (small hw).1).1).differentiableAt (by norm_num))
    (fun w hw => (hits w (small hw).1).2.2.1) (fun w hw => ⟨w,hw,endpoint w hw⟩) coord nonorth
  refine ⟨r,hr,incl,?_⟩
  intro w hw
  have timer : T w = T₀ := (uniform w hw 0 (Metric.mem_ball_self hr)).trans Tmark
  exact ⟨timer ▸ endpoint w hw,fst w hw⟩

#print axioms strongQS_axis_uniform_return_on_disk

end QSR.Target
