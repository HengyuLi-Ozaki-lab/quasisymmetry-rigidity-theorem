import QSR.Release2.front_coordinates.invariant_family
import QSR.Release2.front_coupling.projected_family_complete

/-! The five Cartesian rows of the physical transport trial, observed through the
same actual periodic map that gives the nonzero-mean frame. -/
noncomputable section
namespace QSR.FrontInvariant
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FrontMark QSR.FluxTransport
open QSR.FrontCoordinates QSR.FrontPeriodic QSR.ProjectedTransport QSR.TokamakTaylor
open Matrix Set Filter Function Metric
open scoped Topology ContDiff
open private total_smooth from QSR.Release2.front_coupling.marked_tube

private def scaleLabels {I J : Set ℝ} (k : ℝ×ℝ→ℝ) (sk : ContDiff ℝ ∞ k)
    (f : LocalLoop 1 I J) : LocalLoop 1 I J where
  val p := k (labels p)*f.val p
  smooth p h := ((sk.contDiffAt.comp p (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd))).mul (f.smooth _ h))
  per l hl r hr t := congrArg (fun z => k (l,r)*z) (f.per l hl r hr t)

private def subRows {I J : Set ℝ} (f g : LocalLoop 1 I J) : LocalLoop 1 I J where
  val p := f.val p-g.val p
  smooth p h := (f.smooth p h).sub (g.smooth p h)
  per l hl r hr t := congrArg₂ (·-·) (f.per l hl r hr t) (g.per l hl r hr t)

structure CartesianRows (I J : Set ℝ) where
  U : Fin 3→LocalLoop 1 I J
  S : Fin 3→LocalLoop 1 I J
  D : Fin 3→LocalLoop 1 I J
  A₀ : Fin 3→LocalLoop 1 I J
  N : Fin 3→LocalLoop 1 I J

namespace PhysicalFamily
variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

private def window (w : ℝ×ℝ) (r₀ l₀ : ℝ) : ℝ×ℝ := (w.2-r₀,w.1-l₀)
private def speed (F : QSR.TokamakTaylor.Cyl→V) (B : Field) (r₀ l₀ : ℝ) (w : ℝ×ℝ) :=
  sectionSpeed F B (window w r₀ l₀)

private theorem speedSmooth (f : PhysicalFamily ch a o) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {w : ℝ×ℝ} (hw : w∈around (totalPressure p B y) f.b ×ˢ around (ψ y) f.b) :
    ContDiffAt ℝ ∞ (speed F B (ψ y) (totalPressure p B y)) w :=
  ((ch.section_data_smooth eq qs).1.contDiffAt
    (isOpen_ball.mem_nhds (ball_subset_ball f.br (centered_open_rectangle hw)))).comp w
      ((contDiffAt_snd.sub contDiffAt_const).prodMk (contDiffAt_fst.sub contDiffAt_const))

private theorem speedNonzero (f : PhysicalFamily ch a o) {w : ℝ×ℝ}
    (hw : w∈around (totalPressure p B y) f.b ×ˢ around (ψ y) f.b) :
    speed F B (ψ y) (totalPressure p B y) w≠0 := by
  obtain ⟨ct,_,_,g,_⟩ := f.charts w.1 hw.1
  change sectionSpeed F B (w.2-ψ y,w.1-totalPressure p B y)≠0
  rw [←g w.2]
  exact ct.gn w.2 hw.2

private def sampling (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) :
    Sampling (around (totalPressure p B y) f.b) (around (ψ y) f.b) Ω := {
  E := periodicPosition F H, r₀ := ψ y, l₀ := totalPressure p B y
  smooth := fun q h => (ch.periodic_fields dom eq qs
    (q:=coordinates (ψ y) (totalPressure p B y) q) (ball_subset_ball f.br (centered_open_rectangle (p:=(q.1,q.2.1)) h))).2.1
  inside := fun q h => (ch.periodic_fields dom eq qs
    (q:=coordinates (ψ y) (totalPressure p B y) q) (ball_subset_ball f.br (centered_open_rectangle (p:=(q.1,q.2.1)) h))).1
  per := fun _ _ _ => by simp [periodicPosition,lift,toIcoMod_add_right] }

private theorem smoothCorrected (eq : Equilibrium Ω B p) (a o : V) {x : V} (hx : x∈Ω) :
    ContDiffAt ℝ ∞ (corrected (K a o) B p) x := by
  have sX : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have sB := smoothAt_of_near eq.smoothB (subset_closure hx)
  have sp := smoothAt_of_near eq.smoothP (subset_closure hx)
  have sh : ContDiffAt ℝ ∞ (strength B) x := (dotCLM.contDiff.contDiffAt.comp _ sB).clm_apply sB
  have non : strength B x≠0 := dotProduct_self_eq_zero.not.mpr (eq.nonzero x (subset_closure hx))
  exact ((sB.fderiv_right (m:=∞) (by simp)).clm_apply sX.contDiffAt).sub
    ((sX.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply sB) |>.add
    ((((sp.fderiv_right (m:=∞) (by simp)).clm_apply sX.contDiffAt).div sh non).smul sB)

def cartesianRows (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) :
    CartesianRows (around (totalPressure p B y) f.b) (around (ψ y) f.b) := by
  let sam := f.sampling dom eq qs
  let obs (Y : Field) (hY : ∀ x∈Ω, ContDiffAt ℝ ∞ Y x) (i : Fin 3) :=
    sam.observe (fun x => Y x i) (fun x hx => contDiffAt_pi.mp (hY x hx) i)
  let bRow := obs B (fun _ hx => smoothAt_of_near eq.smoothB (subset_closure hx))
  let uRow := obs u (fun _ hx => smoothAt_of_near qs.smoothU (subset_closure hx))
  let gradRow (g : Scalar) (sg : ∀ x∈Ω, ContDiffAt ℝ ∞ g x) := obs (grad g)
    (fun x hx => coordGradient.contDiff.contDiffAt.comp _ ((sg x hx).fderiv_right (m:=∞) (by simp)))
  let tRow := gradRow (totalPressure p B) (fun _ hx => total_smooth eq hx)
  let D := fun i => scaleLabels (fun w => 2*(f.data w.1).b w.2) (contDiff_const.mul f.joint.b) (bRow i)
  let g := speed F B (ψ y) (totalPressure p B y)
  let divT := fun i => divide_by_labels (tRow i) g (fun _ h => f.speedSmooth eq qs h) (fun _ h => f.speedNonzero h)
  exact {
    U := obs (corrected (K a o) B p) (fun _ hx => smoothCorrected eq a o hx)
    S := fun i => scaleLabels (fun _ => 2) contDiff_const (bRow i)
    D
    A₀ := fun i => subRows (subRows (scaleLabels _ f.joint.C (divT i)) (uRow i))
      (scaleLabels _ (joint_scalar_deriv f.joint.C) (D i))
    N := gradRow ψ (fun _ hx => smoothAt_of_near qs.flux.smoothFlux (subset_closure hx)) }

/-- The exact global coefficients a,C are inherited from the chart itself. Only the
remaining observed rows and g need extending through the two shared label clamps. -/
def cartesianBackground (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) :
    JointBackground 1 := by
  let rows := physicalRows ch dom eq qs f.br f.frame
  let cart := f.cartesianRows dom eq qs
  exact {
    b := fun l => {
      a := (f.data l).a, C := (f.data l).C, smoothA := (f.data l).sa, smoothC := (f.data l).sc, a_ne := (f.data l).an
      g := fun s => speed F B (ψ y) (totalPressure p B y) (f.cb.pair f.cr (l,s))
      A := f.cb.extendRow f.cr rows.A l, H := f.cb.extendRow f.cr rows.D l, bθ := f.cb.extendRow f.cr rows.Bθ l
      S := fun i => f.cb.extendRow f.cr (cart.S i) l, D := fun i => f.cb.extendRow f.cr (cart.D i) l
      A₀ := fun i => f.cb.extendRow f.cr (cart.A₀ i) l, N := fun i => f.cb.extendRow f.cr (cart.N i) l }
    sa := f.joint.a, sc := f.joint.C
    cg := (f.cb.scalar_smooth f.cr (fun _ h => f.speedSmooth eq qs h)).continuous
    sA := f.cb.extendRow_joint f.cr _, sH := f.cb.extendRow_joint f.cr _, bθ := f.cb.extendRow_joint f.cr _
    sS := fun i => f.cb.extendRow_joint f.cr _, sD := fun i => f.cb.extendRow_joint f.cr _
    sA₀ := fun i => f.cb.extendRow_joint f.cr _, sN := fun i => f.cb.extendRow_joint f.cr _ }

def cartesianU (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) (l : ℝ) (i : Fin 3) :
    Loop 1 := f.cb.extendRow f.cr ((f.cartesianRows dom eq qs).U i) l

theorem cartesian_samples (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {l : ℝ} (hl : l∈around (totalPressure p B y) (f.b/2)) {q : ℝ×ℝ} (hq : q.1∈around (ψ y) (f.b/2)) (i : Fin 3) :
    let x := pressureSlice F H (ψ y) (l-totalPressure p B y) q
    let bg := (f.cartesianBackground dom eq qs).b l
    let d := f.data l
    f.cartesianU dom eq qs l i q=corrected (K a o) B p x i ∧
      bg.S i q=2*B x i ∧ bg.D i q=2*d.b q.1*B x i ∧
      bg.A₀ i q=d.C q.1*(grad (totalPressure p B) x i/bg.g q.1)-u x i-deriv d.C q.1*bg.D i q ∧
      bg.N i q=grad ψ x i := by
  have lc := (f.cb.germ l hl).self_of_nhds
  have rc := (f.cr.germ q.1 hq).self_of_nhds
  dsimp only [cartesianU,cartesianBackground,cartesianRows,Clamp.extendRow,Clamp.args,Clamp.pair,
    scaleLabels,subRows,Sampling.observe,sampling,divide_by_labels,labels,uncurry,speed,window,coordinates,pressureSlice]
  simp only [lc,rc,id_eq,true_and]

theorem cartesian_speed (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {l s : ℝ} (hl : l∈around (totalPressure p B y) (f.b/2)) (hs : s∈around (ψ y) (f.b/2)) :
    ((f.cartesianBackground dom eq qs).b l).g s=sectionSpeed F B (s-ψ y,l-totalPressure p B y) := by
  change sectionSpeed F B (f.cr.val s-ψ y,f.cb.val l-totalPressure p B y)=_
  rw [(f.cb.germ l hl).self_of_nhds,(f.cr.germ s hs).self_of_nhds]
  rfl

#print axioms cartesian_samples
#print axioms cartesian_speed
#print axioms cartesianRows
#print axioms cartesianBackground
end PhysicalFamily
end QSR.FrontInvariant
