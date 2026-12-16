import QSR.TokamakGlobalTensors
import QSR.TokamakRelabel
import QSR.TokamakAngularMean
import QSR.TokamakPolarComponents

/-! Periodic, zero-mean, first-order flat physical displacement in the actual
moving polar frame of the same averaged chart. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval

structure TokamakDisplacementData (period : ℝ) (K : Set Plane) (X : Cyl → Cyl) : Prop where
  smooth : ContDiffOn ℝ ∞ X (univ ×ˢ K)
  base : AxisFirstZero (fun q => (X q).1) ∧ AxisFirstZero (fun q => (X q).2.1) ∧
    AxisFirstZero (fun q => (X q).2.2)
  means : AngularMeanZero period K (fun q => (X q).1) ∧
    AngularMeanZero period K (fun q => (X q).2.1) ∧ AngularMeanZero period K (fun q => (X q).2.2)
  periodic : ∀ p ∈ K, Periodic (fun θ => X (θ,p)) period

theorem TokamakDisplacementData.seam {period : ℝ} {K : Set Plane} {X : Cyl → Cyl}
    (data : TokamakDisplacementData period K X) (w : Plane) (hw : w∈K) :
    (X (period,w)).1 = (X (0,w)).1 ∧ (X (period,w)).2.1 = (X (0,w)).2.1 ∧
      (X (period,w)).2.2 = (X (0,w)).2.2 := by
  have e : X (period,w)=X (0,w) := by simpa using data.periodic w hw 0
  rw [e]
  simp

private theorem first_zero_projection {X : Cyl → Cyl}
    (base : ∀ φ : ℝ, X (φ,0)=0 ∧ HasFDerivAt X (0 : Cyl →L[ℝ] Cyl) (φ,0))
    (π : Cyl →L[ℝ] ℝ) : AxisFirstZero (fun q => π (X q)) := by
  intro φ
  obtain ⟨v,d⟩ := base φ
  have c := π.hasFDerivAt.comp (φ,0) d
  simp only [ContinuousLinearMap.comp_zero] at c
  exact ⟨(congrArg π v).trans (map_zero π), DFunLike.congr_fun c.fderiv ex, DFunLike.congr_fun c.fderiv ey⟩

/-- Use the physical-angle period speed*T. The map S sends the chosen open
physical disk K into the original label disk D, uniformly in the lifted phase.
The same exact displacement is used in the base jets, period, and means. -/
theorem tokamak_displacement_data {Ω : Set V} {u : Field} {I : Set ℝ} {D K : Set Plane}
    {F : Cyl → V} (patch : GeneratorFlowPatch Ω u I D F) (fs : ContDiffOn ℝ ∞ F (I ×ˢ D))
    (su : ∀ y ∈ Ω, ContDiffAt ℝ 1 u y) {T : ℝ} (hT : 0<T) (endT : T∈I)
    (loop : ∀ w ∈ D, F (T,w) = F (0,w)) {b o : V} (turn : Periodic (tokamakTurn b) T)
    (frame : TokamakPolarFrame) {speed R : ℝ} (sn : speed ≠ 0) (angular : b=speed • frame.n)
    (ok : IsOpen K) (center : (0:Plane)∈K) {S : Plane → Plane} (s0 : S 0=0)
    (maps : MapsTo S K D) (ss : ContDiffOn ℝ ∞ S K) {δ : Plane → ℝ}
    (sd : ∀ p ∈ K, ContDiffAt ℝ ∞ δ (S p))
    (smA : ContDiffOn ℝ ∞ (tokamakFlowAverage T (tokamakTurnEquiv b) o F) (univ ×ˢ D))
    (first : ∀ t : ℝ, let E := tokamakPeriodicFlow hT F
      let A := tokamakFlowAverage T (tokamakTurnEquiv b) o F
      E (t,0)=A (t,0) ∧ fderiv ℝ E (t,0)=fderiv ℝ A (t,0))
    (phase : ∀ q : Cyl, q.2∈K → tokamakFlowAverage T (tokamakTurnEquiv b) o F
      (tokamakToLabels speed δ S q) = frame.cylinder o R q) :
    TokamakDisplacementData (speed*T) K
      (frame.displacement o R (tokamakPeriodicFlow hT F ∘ tokamakToLabels speed δ S)) := by
  let E := tokamakPeriodicFlow hT F
  let U := tokamakTurnEquiv b
  let A := tokamakFlowAverage T U o F
  let C := tokamakToLabels speed δ S
  let X := frame.displacement o R (E ∘ C)
  let L := fun q : Cyl => frame.componentMap q.1
  let ξ := fun q : Cyl => E (C q)-A (C q)
  obtain ⟨ep,es,_⟩ := tokamak_periodic_flow_extension patch fs su hT endT loop
  have sL (q : Cyl) : ContDiffAt ℝ ∞ L q := frame.componentMap_smooth.contDiffAt.comp q contDiffAt_fst
  have sC (q : Cyl) (h : q.2∈K) : ContDiffAt ℝ ∞ C q :=
    tokamak_toLabels_smooth (ss.contDiffAt (ok.mem_nhds h)) (sd _ h)
  have dom (q : Cyl) (h : q.2∈K) : C q ∈ univ ×ˢ D := ⟨trivial,maps h⟩
  have eA (q : Cyl) (h : q.2∈K) : ContDiffAt ℝ ∞ A (C q) :=
    smA.contDiffAt ((isOpen_univ.prod patch.labelsOpen).mem_nhds (dom q h))
  have eE (q : Cyl) (h : q.2∈K) : ContDiffAt ℝ ∞ E (C q) :=
    es.contDiffAt ((isOpen_univ.prod patch.labelsOpen).mem_nhds (dom q h))
  have point (q : Cyl) (h : q.2∈K) : X q = L q (ξ q) :=
    congrArg (fun j => L q (E (C q)-j)) (phase q h).symm
  have germ (q : Cyl) (h : q.2∈K) : X =ᶠ[𝓝 q] fun z => L z (ξ z) := by
    filter_upwards [continuous_snd.continuousAt (ok.mem_nhds h)] with z mz using point z mz
  have smooth (q : Cyl) (h : q.2∈K) : ContDiffAt ℝ ∞ X q :=
    ((sL q).clm_apply (((eE q h).comp q (sC q h)).sub ((eA q h).comp q (sC q h)))).congr_of_eventuallyEq (germ q h)
  have base (φ : ℝ) : X (φ,0)=0 ∧ HasFDerivAt X (0 : Cyl →L[ℝ] Cyl) (φ,0) := by
    let q : Cyl := (φ,0)
    have h : q.2∈K := center
    have ax : C q = ((C q).1,0) := Prod.ext rfl s0
    have values : E (C q)=A (C q) := ax ▸ (first (C q).1).1
    have cols : fderiv ℝ E (C q)=fderiv ℝ A (C q) := ax ▸ (first (C q).1).2
    have dc := ((sC q h).differentiableAt (by simp)).hasFDerivAt
    have de := ((eE q h).differentiableAt (by simp)).hasFDerivAt.comp q dc
    have da := ((eA q h).differentiableAt (by simp)).hasFDerivAt.comp q dc
    have dξ : HasFDerivAt ξ (0 : Cyl →L[ℝ] V) q := by simpa only [cols,sub_self] using de.sub da
    have vξ : ξ q = 0 := sub_eq_zero.mpr values
    have d := ((sL q).differentiableAt (by simp)).hasFDerivAt.clm_apply dξ
    simp only [vξ,ContinuousLinearMap.comp_zero,map_zero,add_zero] at d
    exact ⟨(point q h).trans (by rw [vξ,map_zero]),d.congr_of_eventuallyEq (germ q h)⟩
  have repr (θ : ℝ) (p : Plane) (hp : p∈K) :
      let w := S p
      let t := (θ-δ w)/speed
      X (θ,p) = frame.componentMap (δ w) ((U t).symm (E (t,w)-A (t,w))) := by
    intro w t
    have rotate := frame.turn_components angular t (δ w) ((U t).symm (E (t,w)-A (t,w)))
    have angle : speed*t+δ w=θ := by dsimp [t]; field_simp
    have undo : tokamakTurn b t ((U t).symm (E (t,w)-A (t,w))) = E (t,w)-A (t,w) :=
      (U t).apply_symm_apply _
    rw [angle,undo] at rotate
    exact (point (θ,p) hp).trans rotate
  have mean (π : Cyl →L[ℝ] ℝ) : AngularMeanZero (speed*T) K (fun q => π (X q)) := by
    intro p hp
    have av := tokamak_rephased_displacement_mean patch fs su hT endT loop turn o sn δ
      (fun w => π.comp (frame.componentMap (δ w))) (maps hp)
    refine (intervalIntegral.integral_congr (fun θ _ => congrArg π (repr θ p hp))).trans av
  have periodic (p : Plane) (hp : p∈K) : Periodic (fun θ => X (θ,p)) (speed*T) := by
    intro θ
    let w := S p
    let t := (θ-δ w)/speed
    have sh : (θ+speed*T-δ w)/speed=t+T := by dsimp [t]; field_simp; ring
    change X (θ+speed*T,p) = X (θ,p)
    rw [repr (θ+speed*T) p hp,repr θ p hp]
    change frame.componentMap (δ w) ((U ((θ+speed*T-δ w)/speed)).symm
      (E ((θ+speed*T-δ w)/speed,w)-A ((θ+speed*T-δ w)/speed,w))) = _
    rw [sh,show E (t+T,w)=E (t,w) from ep w t,show A (t+T,w)=A (t,w) from tokamak_average_time_periodic turn o F w t]
    change frame.componentMap (δ w) (tokamakTurn b (-(t+T)) _) = frame.componentMap (δ w) (tokamakTurn b (-t) _)
    rw [show -(t+T) = -t + -T by ring,turn.neg (-t)]
  let a := ContinuousLinearMap.fst ℝ ℝ Plane
  let b' := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
  let c := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
  exact ⟨fun q h => (smooth q h.2).contDiffWithinAt,⟨first_zero_projection base a,
    first_zero_projection base b',first_zero_projection base c⟩,⟨mean a,mean b',mean c⟩,periodic⟩

/-- Recover the actual map F∘G near the physical mark. Only a germ of the
inverse in each chart is used. Phase, radius and three displacement components
are exactly those used in the periodic mean and strain equations. -/
theorem tokamak_displacement_reconstruction (frame : TokamakPolarFrame) {o : V} {R speed : ℝ}
    (speedNe : speed≠0) {δ : Plane → ℝ} {P S : Plane → Plane} {E F A : Cyl → V}
    {G : V → Cyl} {x : V} (gc : ContinuousAt G x)
    (agree : E =ᶠ[𝓝 (G x)] F) (right : A ∘ G =ᶠ[𝓝 x] id)
    (left : S ∘ P =ᶠ[𝓝 (G x).2] id) {K : Set Plane} (ok : IsOpen K)
    (inside : P (G x).2 ∈ K) (cp : ContinuousAt P (G x).2)
    (phase : ∀ q : Cyl, q.2∈K → A (tokamakToLabels speed δ S q) = frame.cylinder o R q) :
    let coord := tokamakToCylinder speed δ P ∘ G
    let X := frame.displacement o R (E ∘ tokamakToLabels speed δ S)
    F ∘ G =ᶠ[𝓝 x] fun y => y + frame.reconstruct (coord y).1 (X (coord y)) := by
  intro coord X
  have cg : ContinuousAt (fun y => (G y).2) x := continuous_snd.continuousAt.comp gc
  filter_upwards [gc.tendsto.eventually agree, right, cg.tendsto.eventually left,
    (cp.comp (f := fun y => (G y).2) cg) (ok.mem_nhds inside)] with y ef ag si mem
  let q := coord y
  have reset : tokamakToLabels speed δ S q = G y :=
    (tokamak_relabel_inverse speedNe δ (G y)).1 si
  have cyl : frame.cylinder o R q=y := by
    rw [← phase q mem,reset]
    exact ag
  change F (G y) = y + frame.reconstruct q.1 (frame.componentMap q.1
    (E (tokamakToLabels speed δ S q) - frame.cylinder o R q))
  rw [frame.reconstruct_componentMap,reset,ef,cyl]
  abel

#print axioms TokamakDisplacementData.seam
#print axioms tokamak_displacement_data
#print axioms tokamak_displacement_reconstruction
end QSR.Target
