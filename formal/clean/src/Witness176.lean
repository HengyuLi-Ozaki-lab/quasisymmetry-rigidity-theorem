import Witness175
import Final0ag
import FinalJt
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

def Cone176 (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, ∀ co : ConstantsIn O, Reduces O (Third.k h) 0 →
    ∃ f y, Cone0ag.Flow h O f y ∧ (y^2+putConstant co (m.a:ℂ)^2=0 ∨
      (y-f)^2+putConstant co (m.a:ℂ)^2=0)

def Bad176 (h : Ready u m) (O : ValuationSubring K) :=
  Z₀ h∉O ∨ δ (StationaryStrong.point h)∉O

def Local176 (h : Ready u m) (r : Remaining) : Prop :=
  (∃ O : ValuationSubring K, ConstantsIn O ∧ Reduces O (Third.k h) 0 ∧
    δ (Third.k h^2)∈O ∧ mass h∈O ∧ Bad176 h O) ∨
  (∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∈O ∧ (Third.k h)⁻¹∈O ∧
    mass h∈O ∧ Bad176 h O) ∨
  (Bound0y.tag m r=74/19 ∧ ∃ O : ValuationSubring K, ConstantsIn O ∧
    Third.k h∈O ∧ (Third.k h)⁻¹∈O ∧ mass h∉O)

structure Data176 (h : Ready u m) (p : Scalar) (r : Remaining) : Prop extends Data175 h p r where
  cone : Cone176 h
  zeroSlope : ∀ O : ValuationSubring K, ConstantsIn O → Reduces O (Third.k h) 0 → δ (Third.k h^2)∈O
  localObstruction : TraceGa.AllStrong h → Local176 h r

theorem Data175.lift176 (d : Data175 h p r) : Data176 h p r := by
  obtain ⟨P,e⟩ := d.system.exists
  obtain ⟨g,gen⟩ := Time0t.generator h e.closed
  have z {O : ValuationSubring K} (co : ConstantsIn O) := Small0af.finite_zero gen d.rank.le r d.rows co
  refine ⟨d,fun _ co => Cone0ag.incoming gen d.rank.le r d.rows co,
    fun _ co sk => (z co sk).2,?_⟩
  intro a
  obtain ⟨O,co,i,b⟩ := StationaryStrong.obstruction d.rows d.ends d.tk a
  by_cases v : (Third.k h)⁻¹∈O
  · by_cases y : mass h∈O
    · exact .inr (.inl ⟨O,co,i,v,y,b⟩)
    exact .inr (.inr ⟨d.extra O co i y,O,co,i,v,y⟩)
  have nk : Third.k h≠0 := inc_ne (curvature_nonzero h)
  have sk := (small_iff nk).mpr v
  exact .inl ⟨O,co,sk,(z co sk).2,(z co sk).1,b⟩

theorem witness176 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data176 h p r ∧ Split175 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,q⟩ := witness175 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d.lift176,q⟩

end QSR.Integration
