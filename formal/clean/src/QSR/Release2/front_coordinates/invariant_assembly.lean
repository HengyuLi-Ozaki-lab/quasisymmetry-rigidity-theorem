import QSR.Release2.front_coordinates.invariant_slice
import QSR.Release2.front_coordinates.periodic_transport

/-! The actual frozen MeanFrame and its quantitative mean, on identical physical
charts for every pressure in a common interval. -/
noncomputable section
namespace QSR.FrontInvariant
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakTaylor QSR.CircleElimination QSR.FrontCoordinates QSR.TransverseFlux
open QSR.FrontPeriodic QSR.ProjectedTransport Matrix Set Filter Function Metric
open scoped Topology ContDiff Interval

abbrev around (x b : ℝ) := Ioo (x-b) (x+b)

structure PhysicalRows (r₀ l₀ b : ℝ) where
  observable : LocalLoop 1 (around l₀ b) (around r₀ b)
  A : LocalLoop 1 (around l₀ b) (around r₀ b)
  D : LocalLoop 1 (around l₀ b) (around r₀ b)
  Bθ : LocalLoop 1 (around l₀ b) (around r₀ b)

def physicalRows {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V}
    {J : Set ℝ} {r : ℝ} {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V}
    (ch : ActualChart Ω B u p ψ y J r H F) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {c d b ε : ℝ} (br : b≤r) (fr : PeriodicFrame (periodicPosition F H) (invariant a o c d) a o b ε) :
    PhysicalRows (ψ y) (totalPressure p B y) b := by
  let l₀ := totalPressure p B y
  let r₀ := ψ y
  let E := periodicPosition F H
  let S := invariant a o c d
  let z := coordinates r₀ l₀
  have disk {x : Three} (h : x∈strip (around l₀ b) (around r₀ b)) : (z x).2∈ball (0:Plane) r :=
    ball_subset_ball br (centered_open_rectangle (p:=(x.1,x.2.1)) h)
  let loops := coefficientLoops fr r₀ l₀
  refine ⟨⟨fun p => S (E (z p)),?_,?_⟩,loops.1.1,loops.2.1,⟨fun p => (normComponents F H B (z p).2).1,?_,?_⟩⟩
  · intro x hx
    exact (invariant_smooth ..).contDiffAt.comp x
      (((ch.periodic_fields dom eq qs (q:=z x) (disk hx)).2.1).comp x (coordinates_smooth ..).contDiffAt)
  · intro l _ v _; exact (invariant_rows_periodic F H S a o (v-r₀,l-l₀)).2.2
  · intro p hp
    have sB := ch.normalized_components_smooth (Y:=B) (fun _ hx => smoothAt_of_near eq.smoothB (subset_closure hx))
    have zl : ContDiffAt ℝ ∞ (fun x : Three => (z x).2) p := contDiffAt_snd.comp p (coordinates_smooth r₀ l₀).contDiffAt
    have coeff := (sB.contDiffAt (isOpen_ball.mem_nhds (disk hp))).comp p zl
    exact contDiffAt_fst.comp p coeff
  · intro _ _ _ _ _; rfl

/-- The only interface with the transport consumer identifies its position map and its
absolute pressure label. Every remaining frozen MeanFrame field is constructed here. -/
def assemble_frame {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V}
    {J : Set ℝ} {r : ℝ} {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V}
    (ch : ActualChart Ω B u p ψ y J r H F) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {c d b ε : ℝ} (br : b≤r) (fr : PeriodicFrame (periodicPosition F H) (invariant a o c d) a o b ε)
    {M K₀ : Set ℝ} (cb : Clamp K₀ (around (totalPressure p B y) b)) (cr : Clamp M (around (ψ y) b))
    {l : ℝ} (lk : l∈K₀) {d₀ : Data 1} {P : ℝ→ℝ} (chart : Chart d₀ M Ω B u p ψ P a o)
    (cart : chart.x=pressureSlice F H (ψ y) (l-totalPressure p B y)) (label : chart.label=l) :
    let rows := physicalRows ch dom eq qs br fr
    { m : MeanFrame chart // m.A=cb.extendRow cr rows.A l ∧ m.H=cb.extendRow cr rows.D l ∧
      m.bθ=cb.extendRow cr rows.Bθ l ∧ (∀ r∈M, ε≤|m.A.mean r|) } := by
  let r₀ := ψ y
  let l₀ := totalPressure p B y
  let v := fun q : ℝ×ℝ => (q.2,q.1-r₀,l-l₀)
  let E := periodicPosition F H
  let S := invariant a o c d
  let x₃ := fun j : ℝ => pressureSlice F H r₀ (j-l₀)
  let rows := physicalRows ch dom eq qs br fr
  let A := cb.extendRow cr rows.A l
  let D := cb.extendRow cr rows.D l
  let obs := cb.extendRow cr rows.observable l
  let Bθ := cb.extendRow cr rows.Bθ l
  have lc : cb.val l=l := (cb.germ l lk).self_of_nhds
  have rc {s : ℝ} (hs : s∈M) : cr.val s=s := (cr.germ s hs).self_of_nhds
  have disk {q : ℝ×ℝ} (hr : q.1∈M) : (v q).2∈ball (0:Plane) b :=
    centered_open_rectangle (p:=(l,q.1)) ⟨lc ▸ cb.inside l, rc hr ▸ cr.inside q.1⟩
  have close {q : ℝ×ℝ} (hr : q.1∈M) (f : LocalLoop 1 (around l₀ b) (around r₀ b)) :
      cb.extendRow cr f l q=f.val (l,q) := by simp [Clamp.extendRow,Clamp.args,lc,rc hr]
  have getA {q : ℝ×ℝ} (hr : q.1∈M) : A q=radialCoefficient E S a o (v q) := close hr rows.A
  have getD {q : ℝ×ℝ} (hr : q.1∈M) : D q=pressureCoefficient E S a o (v q) := close hr rows.D
  have getBθ {q : ℝ×ℝ} (hr : q.1∈M) : Bθ q=(normComponents F H B (v q).2).1 := close hr rows.Bθ
  have getObs {q : ℝ×ℝ} (hr : q.1∈M) : obs q=S (chart.x q) := by rw [cart]; exact close hr rows.observable
  have smoothL {q : ℝ×ℝ} (hr : q.1∈M) :
      HasDerivAt (fun j => x₃ j q) (fderiv ℝ E (v q) (0,0,1)) l := by
    have dz := (ch.periodic_fields dom eq qs (q:=v q) (ball_subset_ball br (disk hr))).2.1.differentiableAt (by simp)
    exact dz.hasFDerivAt.comp_hasDerivAt l ((hasDerivAt_const l q.2).prodMk
      ((hasDerivAt_const l (q.1-r₀)).prodMk ((hasDerivAt_id l).sub_const l₀)))
  have eqL {q : ℝ×ℝ} (hr : q.1∈M) : deriv (fun j => x₃ j q) chart.label=
      deriv (fun h => pressureSlice F H r₀ h q) (l-l₀) := by
    rw [label,(smoothL hr).deriv]
    have dz := (ch.periodic_fields dom eq qs (q:=v q) (ball_subset_ball br (disk hr))).2.1.differentiableAt (by simp)
    have D0 := dz.hasFDerivAt.comp_hasDerivAt (l-l₀) ((hasDerivAt_const (l-l₀) q.2).prodMk
      ((hasDerivAt_const (l-l₀) (q.1-r₀)).prodMk (hasDerivAt_id (l-l₀))))
    exact D0.deriv.symm
  have g {q : ℝ×ℝ} (hr : q.1∈M) : chart.g q.1=sectionSpeed F B (v q).2 := by
    have v₀ := (ch.periodic_fields dom eq qs (q:=v q) (ball_subset_ball br (disk hr))).2.2.2.2.2.1
    rw [←chart.magneticSpeed q hr,cart]
    exact v₀
  have geo {q : ℝ×ℝ} (hr : q.1∈M) := pressure_slice_frame_equations dom eq qs ch br fr (q:=q) (l:=l-l₀) (disk hr)
  let frame : MeanFrame chart := {
    X := S, observable := obs, A, H := D, k := fun q => killTheta E a o (v q), bθ := Bθ, x3 := x₃
    slice_eq := label ▸ cart.symm
    smoothL := fun q h => label ▸ (smoothL h).differentiableAt
    kn := fun q h => (fr.nonzero _ (disk h)).1
    diffX := fun q _ => (invariant_smooth ..).differentiable (by simp) _
    invariant := fun q _ => invariant_killing .. 
    trace := fun q h => getObs h
    rotation := fun q h => by
      rw [chart.deltaTrace q h,chart.sTrace q h,cart,eqL h]
      exact (geo h).1
    radialX := fun q h => by rw [cart,getA h]; exact (geo h).2.1
    pressureX := fun q h => by rw [cart,eqL h,getD h]; exact (geo h).2.2.1
    field := fun q h => by rw [cart,g h,eqL h,getBθ h]; exact (geo h).2.2.2 }
  refine ⟨frame,rfl,rfl,rfl,fun s hs => ?_⟩
  have idn := intervalIntegral.integral_congr (μ:=MeasureTheory.volume)
    (a:=(0:ℝ)) (b:=1) (f:=fun t => A (s,t)) (g:=fun t => radialCoefficient E S a o (t,s-r₀,l-l₀))
    fun t _ => getA (q:=(s,t)) hs
  change ε≤|(∫ t in (0:ℝ)..1, A (s,t))/1|
  rw [div_one,idn]
  exact fr.mean _ (disk (q:=(s,0)) hs)

#print axioms physicalRows
#print axioms assemble_frame
end QSR.FrontInvariant
