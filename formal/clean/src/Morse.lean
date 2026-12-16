import SectionStart
import Square
import Factor
import SpinAdjust

/-! The initial disk for every fixed genuine Ready mark. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open Set Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {c q K lam ε : ℝ}
  {m : Mark Ω B Ψ}

namespace Plate

theorem exact_labels (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (ax : Physical.Axis Ω B u p Ψ c q K lam ε)
    (ready : Ready u m) :
    ∃ R : Plane → V, (∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w) ∧ R 0 = m.x ∧
      colAt R (1,0) 0 = label B m.x 1 0 ∧ colAt R (0,1) 0 = label B m.x 0 1 ∧
      ∀ᶠ z : Plane in 𝓝 0, (Ψ (R z) - Ψ m.x)/(c*q^2) = quad m.a m.b z := by
  obtain ⟨R,sm,orig,x,y,sf,fz,df,hess⟩ := startPlane ho he hq ax ready
  obtain ⟨A,C,D,sa,sc,sd,za,zc,zd,fac⟩ := factor sf fz df hess
  obtain ⟨S,ss,sz,ds,lab⟩ := square_param m.laws.elliptic sa sc sd za zc zd fac
  have ts : Tendsto S (𝓝 0) (𝓝 0) := by simpa only [sz] using ds.continuousAt.tendsto
  have col (d : Plane) : colAt (R ∘ S) d 0 = colAt R d 0 := by
    have dr : DifferentiableAt ℝ R (S 0) := by rw [sz]; exact sm.self_of_nhds.differentiableAt (by simp)
    unfold colAt
    rw [(dr.hasFDerivAt.comp 0 ds).fderiv,sz]
    rfl
  refine ⟨R ∘ S,?_,by rw [Function.comp_apply,sz,orig],(col _).trans x,(col _).trans y,lab⟩
  filter_upwards [ts.eventually sm,ss] with z r t
  exact r.comp z t

theorem exists_unphased (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (ax : Physical.Axis Ω B u p Ψ c q K lam ε)
    (ready : Ready u m) :
    ∃ T : Plane → V, Unphased m u c q T := by
  obtain ⟨R,sm,z,x,y,l⟩ := exact_labels ho he hq ax ready
  obtain ⟨mass₀,ms⟩ := startMass ho he hq ax ready sm z x y
  exact adjust sm z x y l mass₀ ms

end Plate

theorem morseLift : MorseLift := by
  rintro O F p f v ho he hq c q K l e ax ⟨m,ready⟩
  obtain ⟨T,un⟩ := Plate.exists_unphased ho he hq ax ready
  exact ⟨m,T,ready,un⟩

theorem Ready.measured (ready : Ready u m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε) : m.MeasuredSections u p K c q := by
  obtain ⟨T,un⟩ := Plate.exists_unphased ho he hq ax ready
  obtain ⟨R,sh⟩ := Plate.realize ho he hq ax un
  obtain ⟨ix,iy⟩ := Plate.forced ho he hq ax ready sh
  obtain ⟨P,C,F,disk⟩ := Plate.recover ho he hq ax ready sh ix iy
  have flow := disk.initial ho he hq ax ready
  have forms := Moving.Initial.propagate flow ho he hq ax
  exact Mark.measured_of_moving (Mark.moving_of_frame ho he hq (Mark.frame_of_forms forms))

theorem Ready.six_rows (ready : Ready u m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ r : Remaining, m.Sections u p r ∧ m.CorrectRows r := by
  obtain ⟨c,q,K,lam,e,ax⟩ := physical_axis ho he hq
  obtain ⟨r,sec⟩ := m.sections_of_measured ho he hq ax (ready.measured ho he hq ax)
  exact ⟨r,sec,m.rows_of_sections ho he hq sec⟩

theorem sectionLift : SectionLift := by
  rintro O F p f v ho he hq ⟨m,ready⟩
  obtain ⟨r,sec,_⟩ := ready.six_rows ho he hq
  exact ⟨m,r,ready,sec⟩

end QSR.Integration
