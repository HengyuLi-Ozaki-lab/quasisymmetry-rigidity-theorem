import QSR.TokamakSeam
import QSR.TokamakFlowInvariants

/-! Lift the actual flow and its first-order tensors to every real phase. The
full derivative is carried across the seam by a *constant* translation of the
time coordinate on each marked germ. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination QSR.FluxTransport Matrix Set Filter Function
open scoped ContDiff Topology

/-- Use the given F evaluated at the half-open representative. -/
def tokamakPeriodicFlow {T : ℝ} (hT : 0 < T) (F : Cyl → V) (q : Cyl) : V :=
  F (toIcoMod hT 0 q.1,q.2)

/-- Translation by any fixed multiple of the period preserves the *whole*
Jacobian, including both label columns, without differentiating a modular
representative map at its jumps. -/
theorem periodic_phase_representative {T : ℝ} (hT : 0<T) {G : Cyl → V}
    (period : ∀ w, Periodic (fun s => G (s,w)) T) (q : Cyl) :
    G q = G (toIcoMod hT 0 q.1,q.2) ∧ fderiv ℝ G q = fderiv ℝ G (toIcoMod hT 0 q.1,q.2) := by
  let n := toIcoDiv hT 0 q.1
  let c : Cyl := (n • T,0)
  let q₀ : Cyl := (toIcoMod hT 0 q.1,q.2)
  have e : (fun z : Cyl => G (z+c)) = G := by
    funext z
    change G (z.1+n • T,z.2+0) = G z
    rw [add_zero]
    exact (period z.2).zsmul n z.1
  have lift : q₀+c=q := by
    apply Prod.ext
    · exact toIcoMod_add_toIcoDiv_zsmul hT 0 q.1
    · simp [c,q₀]
  refine ⟨?_,?_⟩
  · exact (congrArg G lift).symm.trans (congrFun e q₀)
  · have d := congrArg (fun s : Cyl → V => fderiv ℝ s q₀) e
    change fderiv ℝ (fun z => G (z+c)) q₀ = fderiv ℝ G q₀ at d
    rw [fderiv_comp_add_right,lift] at d
    exact d

/-- The three-dimensional
Jacobian, the physical magnetic vector, signed volume, and the pulled-back
covector on every test tangent refer to this same extension E. -/
structure GlobalGeneratorTensors (Ω : Set V) (D : Set Plane) (B u : Field) (H T : ℝ)
    (hT : 0<T) (F E : Cyl → V) : Prop where
  periodic : ∀ w, Periodic (fun s => E (s,w)) T
  smooth : ContDiffOn ℝ ∞ E (univ ×ˢ D)
  representative : ∀ q : Cyl, q.2∈D → fderiv ℝ E q = fderiv ℝ F (toIcoMod hT 0 q.1,q.2)
  inside : ∀ q : Cyl, q.2∈D → E q∈Ω
  velocity : ∀ q : Cyl, q.2∈D → fderiv ℝ E q et = u (E q)
  labels : ∀ q : Cyl, q.2∈D → (strength B (E q)-H,alongB B (E q))=q.2
  volume : ∀ q : Cyl, q.2∈D → generatorChartVolume E q = generatorChartVolume E (0,q.2)
  push : ∀ q : Cyl, q.2∈D → fderiv ℝ E q (generatorChartMagnetic F B q.2) = B (E q)
  covector : ∀ q : Cyl, q.2∈D → ∀ d : Cyl,
    B (E q) ⬝ᵥ fderiv ℝ E q d = B (E (0,q.2)) ⬝ᵥ fderiv ℝ E (0,q.2) d
  initialMagnetic : ∀ w ∈ D, generatorChartMagnetic E B w = generatorChartMagnetic F B w

/-- Transfer exactly the chart and conservation data on a single circuit,
maintaining its actual Cartesian components and original initial label vector. -/
theorem tokamak_periodic_flow_tensors {Ω : Set V} {B u : Field} {I : Set ℝ} {D : Set Plane}
    {F : Cyl → V} (patch : GeneratorFlowPatch Ω u I D F) (fs : ContDiffOn ℝ ∞ F (I ×ˢ D))
    (su : ∀ y ∈ Ω, ContDiffAt ℝ 1 u y) {T H : ℝ} (hT : 0<T) (endT : T ∈ I)
    (loop : ∀ w ∈ D, F (T,w)=F (0,w))
    (actual : ∀ q ∈ I ×ˢ D, (strength B (F q)-H,alongB B (F q))=q.2 ∧
      generatorChartVolume F q = generatorChartVolume F (0,q.2) ∧
      fderiv ℝ F q (generatorChartMagnetic F B q.2) = B (F q) ∧
      ∀ d : Cyl, B (F q) ⬝ᵥ fderiv ℝ F q d = B (F (0,q.2)) ⬝ᵥ fderiv ℝ F (0,q.2) d) :
    GlobalGeneratorTensors Ω D B u H T hT F (tokamakPeriodicFlow hT F) := by
  let E := tokamakPeriodicFlow hT F
  obtain ⟨per,smooth,agree⟩ := tokamak_periodic_flow_extension patch fs su hT endT loop
  have ep : ∀ w, Periodic (fun s => E (s,w)) T := per
  let rep := fun q : Cyl => (toIcoMod hT 0 q.1,q.2)
  have range (q : Cyl) : (rep q).1 ∈ Icc 0 T :=
    (Ico_subset_Icc_self (toIcoMod_mem_Ico' hT q.1))
  have inside (q : Cyl) (hw : q.2 ∈ D) : rep q ∈ I ×ˢ D :=
    ⟨patch.timeConvex.ordConnected.out patch.zeroMem endT (range q),hw⟩
  have df (q : Cyl) (hw : q.2 ∈ D) : fderiv ℝ E q = fderiv ℝ F (rep q) :=
    (periodic_phase_representative hT ep q).2.trans
      ((agree (rep q) ⟨range q,hw⟩).fderiv_eq (𝕜 := ℝ))
  have zero (w : Plane) (hw : w ∈ D) : E =ᶠ[𝓝 (0,w)] F := agree (0,w) ⟨⟨le_rfl,hT.le⟩,hw⟩
  have volume (q : Cyl) (hw : q.2 ∈ D) : generatorChartVolume E q = generatorChartVolume F (rep q) := by
    unfold generatorChartVolume
    rw [df q hw]
  have baseVolume (w : Plane) (hw : w ∈ D) : generatorChartVolume E (0,w) = generatorChartVolume F (0,w) := by
    unfold generatorChartVolume
    rw [(zero w hw).fderiv_eq (𝕜 := ℝ)]
  refine ⟨ep,smooth,df,fun q hw => patch.inside _ (inside q hw),?_,?_,?_,?_,?_,?_⟩
  · intro q hw
    change fderiv ℝ E q et = u (F (rep q))
    rw [df q hw]
    exact patch.velocity (rep q) (inside q hw)
  · exact fun q hw => (actual _ (inside q hw)).1
  · intro q hw
    exact (volume q hw).trans ((actual _ (inside q hw)).2.1.trans (baseVolume _ hw).symm)
  · intro q hw
    change fderiv ℝ E q (generatorChartMagnetic F B q.2) = B (F (rep q))
    rw [df q hw]
    exact (actual _ (inside q hw)).2.2.1
  · intro q hw d
    change B (F (rep q)) ⬝ᵥ fderiv ℝ E q d = B (E (0,q.2)) ⬝ᵥ fderiv ℝ E (0,q.2) d
    rw [df q hw,(zero q.2 hw).eq_of_nhds,(zero q.2 hw).fderiv_eq (𝕜 := ℝ)]
    exact (actual _ (inside q hw)).2.2.2 d
  · intro w hw
    change (fderiv ℝ E (0,w)).inverse (B (E (0,w))) = _
    rw [(zero w hw).eq_of_nhds,(zero w hw).fderiv_eq (𝕜 := ℝ)]
    rfl


/-- Periodicity of the rotation makes the actual averaged chart periodic in
the same generator time, for every label. -/
theorem tokamak_average_time_periodic {T : ℝ} {b : V} (turn : Periodic (tokamakTurn b) T)
    (o : V) (F : Cyl → V) (w : Plane) :
    Periodic (fun t => tokamakFlowAverage T (tokamakTurnEquiv b) o F (t,w)) T := by
  intro s
  change o + tokamakTurn b (s+T) _ = o + tokamakTurn b s _
  rw [turn s]

/-- Actual flow and positioned average have the same full first physical
jet at every real lift of the axis. Only fundamental-interval jets on the
given patch need to be supplied. -/
theorem tokamak_periodic_average_center_first_jet {Ω : Set V} {u : Field} {I : Set ℝ} {D : Set Plane}
    {F : Cyl → V} (patch : GeneratorFlowPatch Ω u I D F) (fs : ContDiffOn ℝ ∞ F (I ×ˢ D))
    (su : ∀ y ∈ Ω, ContDiffAt ℝ 1 u y) {T : ℝ} (hT : 0<T) (endT : T ∈ I)
    (loop : ∀ w ∈ D, F (T,w)=F (0,w)) {b : V} (turn : Periodic (tokamakTurn b) T)
    (o : V) (center : (0:Plane)∈D)
    (repJet : ∀ t ∈ I, let A := tokamakFlowAverage T (tokamakTurnEquiv b) o F
      A (t,0)=F (t,0) ∧ fderiv ℝ A (t,0)=fderiv ℝ F (t,0)) (t : ℝ) :
    let E := tokamakPeriodicFlow hT F
    let A := tokamakFlowAverage T (tokamakTurnEquiv b) o F
    E (t,0)=A (t,0) ∧ fderiv ℝ E (t,0)=fderiv ℝ A (t,0) := by
  intro E A
  obtain ⟨per,_,agree⟩ := tokamak_periodic_flow_extension patch fs su hT endT loop
  let s := toIcoMod hT 0 t
  have hs : s ∈ Icc 0 T := Ico_subset_Icc_self (toIcoMod_mem_Ico' hT t)
  have ht := patch.timeConvex.ordConnected.out patch.zeroMem endT hs
  have germ : E =ᶠ[𝓝 (s,(0:Plane))] F := agree _ ⟨hs,center⟩
  have shiftE := periodic_phase_representative (G := E) hT per (t,0)
  have shiftA := periodic_phase_representative (G := A) hT (tokamak_average_time_periodic turn o F) (t,0)
  obtain ⟨v,d⟩ := repJet s ht
  exact ⟨shiftE.1.trans (germ.eq_of_nhds.trans (v.symm.trans shiftA.1.symm)),
    shiftE.2.trans ((germ.fderiv_eq (𝕜 := ℝ)).trans (d.symm.trans shiftA.2.symm))⟩

/-- Smoothness of any labelwise periodic map transfers to the whole real
lift from a single open neighbourhood of the closed fundamental interval. -/
theorem tokamak_periodic_chart_smooth {D : Set Plane} (hd : IsOpen D) {I : Set ℝ} (hi : IsOpen I)
    {T : ℝ} (hT : 0<T) (fundamental : Icc 0 T ⊆ I) {A : Cyl → V}
    (per : ∀ w, Periodic (fun s => A (s,w)) T) (smooth : ContDiffOn ℝ ∞ A (I ×ˢ D)) :
    ContDiffOn ℝ ∞ A (univ ×ˢ D) := by
  intro q hq
  let n := toIcoDiv hT 0 q.1
  let c : Cyl := ((-n) • T,0)
  have ce : (fun z : Cyl => A (z+c)) = A := by
    funext z
    change A (z.1+(-n) • T,z.2+0) = A z
    rw [add_zero]
    exact (per z.2).zsmul (-n) z.1
  have mt : (q+c).1 = toIcoMod hT 0 q.1 := by
    change q.1 + (-n) • T = _
    rw [neg_smul,← sub_eq_add_neg]
    rfl
  have mq : q+c ∈ I ×ˢ D := ⟨mt ▸ fundamental (Ico_subset_Icc_self (toIcoMod_mem_Ico' hT q.1)),
    by simpa [c] using hq.2⟩
  have orig := smooth.contDiffAt ((hi.prod hd).mem_nhds mq)
  have trans : ContDiffAt ℝ ∞ (fun z : Cyl => z+c) q := contDiffAt_id.add contDiffAt_const
  have extend : ContDiffAt ℝ ∞ (fun z : Cyl => A (z+c)) q := orig.comp q trans
  rw [ce] at extend
  exact extend.contDiffWithinAt

/-- The original circular-axis hypotheses provide one actual E and one actual
average A on the whole infinite lift, with matching physical first jets on the
whole lifted magnetic axis and simultaneous tensor transport off the axis. -/
theorem strongQS_circle_global_tensor_average {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0<R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂) :
    ∃ (I : Set ℝ) (r T H l : ℝ) (F : Cyl → V) (hT : 0<T),
      let D := Metric.ball (0:Plane) r
      let E := tokamakPeriodicFlow hT F
      let A := tokamakFlowAverage T (tokamakTurnEquiv (l • a)) o F
      0<r ∧ T∈I ∧ 0<H ∧ l≠0 ∧ Periodic (tokamakTurn (l • a)) T ∧
      GeneratorFlowPatch Ω u I D F ∧
      {x ∈ closure Ω | grad ψ x = 0} = (fun t : ℝ => F (t,0)) '' I ∧
      ContDiffOn ℝ ∞ (generatorChartMagnetic F B) D ∧
      GlobalGeneratorTensors Ω D B u H T hT F E ∧ ContDiffOn ℝ ∞ A (univ ×ˢ D) ∧
      ∀ t : ℝ, E (t,0)=A (t,0) ∧ fderiv ℝ E (t,0)=fderiv ℝ A (t,0) := by
  obtain ⟨I,r,T,H,l,F,hr,hT,endT,hH,ln,turn,patch,fs,as',axis,loop,bs,actual,localJet⟩ :=
    strongQS_circle_actual_average ho he hq an rp circle
  have center := Metric.mem_ball_self (x := (0:Plane)) hr
  have su (x : V) (hx : x ∈ Ω) : ContDiffAt ℝ 1 u x :=
    (smoothAt_of_near hq.smoothU (subset_closure hx)).of_le (by simp)
  have fundamental := patch.timeConvex.ordConnected.out patch.zeroMem endT
  exact ⟨I,r,T,H,l,F,hT,hr,endT,hH,ln,turn,patch,axis,bs,
    tokamak_periodic_flow_tensors patch fs su hT endT loop actual,
    tokamak_periodic_chart_smooth Metric.isOpen_ball patch.timeOpen hT fundamental
      (tokamak_average_time_periodic turn o F) as',
    tokamak_periodic_average_center_first_jet patch fs su hT endT loop turn o center
      (fun t ht => ⟨(localJet t ht).1,(localJet t ht).2.1⟩)⟩

#print axioms tokamak_periodic_chart_smooth
#print axioms strongQS_circle_global_tensor_average
#print axioms periodic_phase_representative
#print axioms tokamak_periodic_flow_tensors
#print axioms tokamak_average_time_periodic
#print axioms tokamak_periodic_average_center_first_jet
end QSR.Target
