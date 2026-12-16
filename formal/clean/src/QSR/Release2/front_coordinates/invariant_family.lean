import QSR.Release2.front_coordinates.invariant_assembly

/-! A complete physical producer for a fixed background and every pressure slice
of one common two-label band. -/
noncomputable section
namespace QSR.FrontInvariant
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.FrontCoordinates QSR.TransverseFlux QSR.FrontPeriodic QSR.ProjectedTransport Matrix Set Filter Function Metric
open scoped Topology ContDiff Interval

def restrictChart {I J Ω B u p ψ P a o} {d : Data 1} (c : Chart d J Ω B u p ψ P a o) (sub : I⊆J) :
    Chart d I Ω B u p ψ P a o where
  x := c.x
  smoothAt := fun q h => c.smoothAt q (sub h)
  period := fun r h => c.period r (sub h)
  label := c.label
  g := c.g
  ν := c.ν
  gn := fun r h => c.gn r (sub h)
  regular := fun q h => c.regular q (sub h)
  flux := fun q h => c.flux q (sub h)
  pressure := fun q h => c.pressure q (sub h)
  magneticSpeed := fun q h => c.magneticSpeed q (sub h)
  generator := fun q h => c.generator q (sub h)
  angularZ := fun q h => c.angularZ q (sub h)
  bCoefficient := fun r h => c.bCoefficient r (sub h)
  deltaTrace := fun q h => c.deltaTrace q (sub h)
  sTrace := fun q h => c.sTrace q (sub h)
  innerTrace := fun q h => c.innerTrace q (sub h)
  transverseTrace := fun q h => c.transverseTrace q (sub h)

theorem around_mono (x : ℝ) {h k : ℝ} (le : h≤k) : around x h⊆around x k :=
  fun _ hz => ⟨(sub_le_sub_left le x).trans_lt hz.1,hz.2.trans_le (add_le_add_left le x)⟩

theorem half_clamp (x : ℝ) {b : ℝ} (bp : 0<b) : Nonempty (Clamp (around x (b/2)) (around x b)) := by
  have sub : Icc (x-b/2) (x+b/2)⊆around x b := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  obtain ⟨cut⟩ := exists_clamp isCompact_Icc isOpen_Ioo (convex_Ioo ..) sub (nonempty_Ioo.mpr (by linarith))
  exact ⟨⟨cut.val,cut.smooth,cut.inside,fun _ h => cut.germ _ ⟨h.1.le,h.2.le⟩⟩⟩

structure PhysicalFamily {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
    {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F) (a o : V) where
  c : ℝ
  d : ℝ
  b : ℝ
  ε : ℝ
  bp : 0<b
  br : b≤r
  ep : 0<ε
  frame : PeriodicFrame (periodicPosition F H) (invariant a o c d) a o b ε
  P : ℝ→ℝ
  pressure : ∀ x∈closure Ω, p x=P (ψ x)
  data : ℝ→Data 1
  joint : JointData data
  cb : Clamp (around (totalPressure p B y) (b/2)) (around (totalPressure p B y) b)
  cr : Clamp (around (ψ y) (b/2)) (around (ψ y) b)
  charts : ∀ l∈around (totalPressure p B y) b, ∃ ct : Chart (data l) (around (ψ y) b) Ω B u p ψ P a o,
    ct.x=pressureSlice F H (ψ y) (l-totalPressure p B y) ∧ ct.label=l ∧
    (∀ s, ct.g s=sectionSpeed F B (s-ψ y,l-totalPressure p B y)) ∧
      ∀ s∈around (ψ y) b, let w := (s-ψ y,l-totalPressure p B y)
        (data l).a s=angularCoefficient F H B p w ∧ (data l).C s=sectionPairing F B u w ∧
        (data l).b s=(l-2*P s)*(H w.1)⁻¹/(-(angularCoefficient F H B p w*sectionSpeed F B w))

namespace PhysicalFamily
variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

/-- Every slice is taken from the same actual flow, family of global extensions, and
globally chosen Cartesian polynomial. -/
theorem frames (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {l : ℝ} (hl : l∈around (totalPressure p B y) (f.b/2)) :
    let I := around (ψ y) (f.b/2)
    let rows := physicalRows ch dom eq qs f.br f.frame
    ∃ ct : Chart (f.data l) I Ω B u p ψ f.P a o, ct.x=pressureSlice F H (ψ y) (l-totalPressure p B y) ∧
      ct.label=l ∧ (∀ s, ct.g s=sectionSpeed F B (s-ψ y,l-totalPressure p B y)) ∧
      ∃ m : MeanFrame ct, m.A=f.cb.extendRow f.cr rows.A l ∧ m.H=f.cb.extendRow f.cr rows.D l ∧
        m.bθ=f.cb.extendRow f.cr rows.Bθ l ∧ ∀ s∈I, f.ε≤|m.A.mean s| := by
  intro I rows
  have h : f.b/2≤f.b := (half_lt_self f.bp).le
  obtain ⟨c,x,label,g,_⟩ := f.charts l (around_mono _ h hl)
  let ct := restrictChart c (around_mono (ψ y) h)
  obtain ⟨m,props⟩ := assemble_frame ch dom eq qs f.br f.frame f.cb f.cr hl ct x label
  exact ⟨ct,x,label,g,m,props⟩
end PhysicalFamily

theorem original_physical_family {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {z : V} (iz : z∈Ω) (pos : 0 < |ψ z-α|)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ z-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (nonconstant : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω, ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∃ y∈Ω, ψ y=ψ z ∧ ∃ J r H F, ∃ ch : ActualChart Ω B u p ψ y J r H F, Nonempty (PhysicalFamily ch a o) := by
  obtain ⟨y,iy,lv,J,r,H,F,ch,c,d,b,e,bp,br,ep,fr⟩ :=
    physical_marked_mean_frame dom eq qs ax axisValue iz pos covered nonconstant pure
  obtain ⟨P,pressure,t,tp,data,joint,real⟩ := actual_transport_family ch dom eq qs a o
  let b₀ := min b t
  have h : 0<b₀ := lt_min bp tp
  have cb := (half_clamp (totalPressure p B y) h).some
  have cr := (half_clamp (ψ y) h).some
  have fb : PeriodicFrame (periodicPosition F H) (invariant a o c d) a o b₀ e :=
    ⟨fun q m => fr.smooth q (ball_subset_ball (min_le_left ..) m),
      fun q m => fr.nonzero q (ball_subset_ball (min_le_left ..) m),fr.center,
      fun w m => fr.mean w (ball_subset_ball (min_le_left ..) m)⟩
  refine ⟨y,iy,lv,J,r,H,F,ch,⟨⟨c,d,b₀,e,h,(min_le_left ..).trans br,ep,fb,P,pressure,data,joint,cb,cr,?_⟩⟩⟩
  intro l hl
  have inc := around_mono (ψ y) (min_le_right b t)
  obtain ⟨ct,x,label,g,phys⟩ := real l (around_mono _ (min_le_right b t) hl)
  exact ⟨restrictChart ct inc,x,label,g,fun s hs => phys s (inc hs)⟩

#print axioms PhysicalFamily.frames
#print axioms original_physical_family
end QSR.FrontInvariant
