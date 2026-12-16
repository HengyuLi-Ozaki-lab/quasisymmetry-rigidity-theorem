import QSR.Release2.front_coordinates.periodic_chart

noncomputable section
namespace QSR.FrontPeriodic
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.TokamakTaylor QSR.CircleElimination
open QSR.Rotation QSR.RotationVariation QSR.FluxTransport Matrix Set Filter Function Metric
open scoped Topology ContDiff

/-- A single upstream physical chart supplies the all-angle smooth periodic representative
and all its mixed jets. The same half-open representative remains injective. -/
theorem pure_stopping_periodic_chart {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {z : V} (iz : z∈Ω) (pos : 0< |ψ z-α|)
    (covered : ∀ x∈Ω, |ψ x-α|< |ψ z-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (nonconstant : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω, ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∃ y∈Ω, ψ y=ψ z ∧ ∃ (J : Set ℝ) (r : ℝ) (H : ℝ→ℝ) (F : Cyl→V), 0<r ∧
      GeneratorFlowPatch Ω u J (ball 0 r) F ∧ ContDiffOn ℝ ∞ F (J ×ˢ ball 0 r) ∧
      ContDiffOn ℝ ∞ H (Ioo (-r) r) ∧
      (∀ w∈ball (0:Plane) r, 0<H w.1 ∧ H w.1∈J ∧ F (H w.1,w)=F (0,w)) ∧
      (∀ q∈J ×ˢ ball 0 r, (ψ (F q)-ψ y,totalPressure p B (F q)-totalPressure p B y)=q.2 ∧
        Function.Bijective (fderiv ℝ F q)) ∧
      (∀ t∈J, alongB B (F (t,0))≠0 ∧ fderiv ℝ (totalPressure p B) (F (t,0)) (grad ψ (F (t,0)))≠0) ∧
      let X := normalized (fun w => H w.1) F
      let E := lift X
      (∀ w, Periodic (fun t => E (t,w)) 1) ∧ ContDiffOn ℝ ∞ E (univ ×ˢ ball 0 r) ∧
      InjOn E (Ico 0 1 ×ˢ ball 0 r) ∧
      (∀ q∈Icc 0 1 ×ˢ ball 0 r, E =ᶠ[𝓝 q] X ∧ ∀ n, iteratedFDeriv ℝ n E q=iteratedFDeriv ℝ n X q) ∧
      ∀ w∈ball (0:Plane) r, ∀ t : ℝ, E (t,w)∈Ω ∧
        (ψ (E (t,w))-ψ y,totalPressure p B (E (t,w))-totalPressure p B y)=w ∧
        HasDerivAt (fun θ => E (θ,w)) (H w.1 • u (E (t,w))) t := by
  obtain ⟨y,iy,val,J,r,H,F,rp,patch,sf,sh,ret,lab,marks,inj,_,localX⟩ :=
    pure_stopping_flow_chart dom eq qs ax axisValue iz pos covered nonconstant pure
  let D := ball (0:Plane) r
  have smoothR : ContDiffOn ℝ ∞ (fun w : Plane => H w.1) D := by
    apply sh.comp contDiff_fst.contDiffOn
    intro w hw
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hw
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hw.1)
  obtain ⟨per,sE,germ,phys⟩ := normalized_flow_extension patch
    (fun x hx => (smoothAt_of_near qs.smoothU (subset_closure hx)).of_le (by simp)) sf smoothR ret
  refine ⟨y,iy,val,J,r,H,F,rp,patch,sf,sh,ret,lab,marks,per,sE,?_,germ,?_⟩
  · intro s hs t ht e
    apply inj hs ht
    exact (germ s ⟨⟨hs.1.1,hs.1.2.le⟩,hs.2⟩).1.self_of_nhds.symm.trans
      (e.trans (germ t ⟨⟨ht.1.1,ht.1.2.le⟩,ht.2⟩).1.self_of_nhds)
  · intro w hw t
    let b := toIcoMod (p:=(1:ℝ)) zero_lt_one 0 t
    have hb : b∈Ico (0:ℝ) 1 := toIcoMod_mem_Ico' zero_lt_one t
    exact ⟨(phys w hw t).1,(localX (b,w) ⟨⟨hb.1,hb.2.le⟩,hw⟩).2.2.1,(phys w hw t).2⟩

#print axioms pure_stopping_periodic_chart
end QSR.FrontPeriodic
