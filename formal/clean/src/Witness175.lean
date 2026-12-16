import Witness174
import FinalGh
import FinalTE
import FinalStc
import Final0ae
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 42000000
set_option maxRecDepth 80000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {m : Mark Ω B ψ}
variable {h : Ready u m} {r : Remaining}

def Mixed175 (h : Ready u m) (r : Remaining) : Prop :=
  (∃ (S O : ValuationSubring K), ConstantsIn S ∧ StrongEnd h S ∧ ConstantsIn O ∧
    Third.k h∉O ∧ X h∈O ∧ torque h∈O) ∧
  Bound0y.diff m r=1 ∧ Bound0y.tag m r= -10 ∧ m.b*m.lam= -70/3 ∧
  CommonTD.H2 m r=154/3 ∧ m.b*StrongRead.torsion m r=17/3 ∧
  (∀ O : ValuationSubring K, ConstantsIn O → Third.k h∈O → mass h∈O)

def Weak175 (h : Ready u m) (r : Remaining) : Prop :=
  Bound0y.tag m r= -31/2 ∧ forceW0m m r≠0 ∧
  ∀ O : ValuationSubring K, ∀ co : ConstantsIn O, Third.k h∉O → CommonTC.Weak h r O co

def Unique175 (h : Ready u m) (r : Remaining) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → StrongEnd h O →
    2*CommonTD.H2 m r=3*(Bound0y.tag m r)^2-60*Bound0y.tag m r+200+
      8*m.b*StrongRead.torsion m r*(Bound0y.tag m r-12)

def Split175 (h : Ready u m) (r : Remaining) : Prop :=
  Weak175 h r ∨
  ((∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∉O ∧ W h∉O ∧ X h/Third.k h∈O) ∧
    forceW0m m r=0) ∨
  AllTangent173 h ∨ Mixed175 h r ∨ (TraceGa.AllStrong h ∧ TraceGa.Static h r ∧ Finite174 h)

structure Data175 (h : Ready u m) (p : Scalar) (r : Remaining) : Prop extends Data174 h p r where
  noSmall : ∀ O : ValuationSubring K, ConstantsIn O → Reduces O (Third.k h) 0 → mass h∈O
  extra : ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∈O → mass h∉O → Bound0y.tag m r=74/19
  strongh : Unique175 h r

theorem Data174.lift175 (d : Data174 h p r) : Data175 h p r := by
  obtain ⟨P,e⟩ := d.system.exists
  obtain ⟨g,gen⟩ := Time0t.generator h e.closed
  have sm {J : ValuationSubring K} (cs : ConstantsIn J) := Triple0ac.mass_integral gen d.rank.le r d.rows cs
  refine ⟨d,fun _ co => sm co,?_,fun _ co => Delay.hessian d.rows d.ends co⟩
  intro O co ik out
  obtain ⟨κ,rk⟩ := StationaryStrong.datum ik
  have nk : κ≠0 := fun z => out (sm co (z ▸ rk))
  have a := ShearGb.unit_clock gen d.rank.le r d.rows co out rk nk
  obtain ⟨i,ι,f⟩ := ShearGd.origin r d.rows a
  obtain ⟨_,_,_,_,b,_⟩ := ShearGd.endpoint r d.rows f
  exact b

theorem Data175.mixed (d : Data175 h p r) (q : Pair173 h r) : Mixed175 h r := by
  obtain ⟨S,O,cs,s,co,kout,ix,_,q⟩ := q
  have it := FastGh.bounded d.rows d.ends d.spec.1 co kout ix cs s
  obtain ⟨_,v,i,l⟩ := q.resolve_right (fun z => z.1 it)
  have y := (d.same S cs s).2
  have z := d.strongh S cs s
  have M : Label0z.M m r=130/3 := by
    rcases (d.locked O co kout ix it).2.2 with ⟨_,_,a⟩|⟨j,_⟩
    · linarith only [i,l,a]
    · linarith only [v,j]
  rw [i] at y z
  have H : CommonTD.H2 m r=154/3 := by linarith only [M,y]
  refine ⟨⟨S,O,cs,s,co,kout,ix,it⟩,v,i,l,H,by linarith only [H,z],?_⟩
  intro J cj kj
  by_contra out
  linarith only [i,d.extra J cj kj out]

theorem Data175.split (d : Data175 h p r) : Split175 h r := by
  rcases d.toData174.split with e|⟨O,co,kout,wout,ix⟩|t|q|a
  · exact .inl (CommonTE.allWeak r d.rows d.ends d.modes e)
  · exact .inr (.inl ⟨⟨O,co,kout,wout,ix⟩,(d.moving O co kout wout ix).1⟩)
  · exact .inr (.inr (.inl t))
  · exact .inr (.inr (.inr (.inl (d.mixed q))))
  exact .inr (.inr (.inr (.inr a)))

theorem witness175 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data175 h p r ∧ Split175 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,_⟩ := witness174 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d.lift175,d.lift175.split⟩
end QSR.Integration
