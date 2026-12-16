import Witness173
import Final0ac
import WeakTC
import FinalTD
import EndSta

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

def Small174 (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → mass h∉O → Reduces O (Third.k h) 0 →
    ∃ ν i ι, Triple0ac.Weak h O (-(W h)⁻¹) i ν ι

def Same174 (h : Ready u m) (r : Remaining) : Prop :=
  ∀ O : ValuationSubring K, ∀ co : ConstantsIn O, StrongEnd h O →
    Reduces O (torque h) (putConstant co (StrongRead.torsion m r:ℂ)) ∧
    30*CommonTD.H2 m r=31*(Bound0y.tag m r)^2-988*Bound0y.tag m r+5200-384*Label0z.M m r

def Moving174 (h : Ready u m) (r : Remaining) : Prop :=
  ∀ O : ValuationSubring K, ∀ co : ConstantsIn O, Third.k h∉O → W h∉O → X h/Third.k h∈O →
    forceW0m m r=0 ∧ ∃ R Z T : ResidueField O,
      ClockW0j h O (X h)⁻¹ R ∧ Reduces O ((X h)⁻¹*W h) (-R) ∧
      Reduces O (X h/Third.k h) Z ∧ Reduces O ((Third.k h)⁻¹*torque h) T ∧
      CommonTD.Cases R Z T (putConstant co (Bound0y.tag m r:ℂ)) (putConstant co (CommonTD.H2 m r:ℂ))

def Finite174 (h : Ready u m) : Prop :=
  ∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∈O ∧
    (Z₀ h∉O ∨ δ (StationaryStrong.point h)∉O)

def Split174 (h : Ready u m) (r : Remaining) : Prop :=
  (∃ O, JointPoleW0l h O) ∨
  (∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∉O ∧ W h∉O ∧ X h/Third.k h∈O) ∨
  AllTangent173 h ∨ Pair173 h r ∨ (TraceGa.AllStrong h ∧ TraceGa.Static h r ∧ Finite174 h)

structure Data174 (h : Ready u m) (p : Scalar) (r : Remaining) : Prop extends Data173 h p r where
  sm : Small174 h
  same : Same174 h r
  moving : Moving174 h r
  test : CommonTC.Test h r

theorem Data173.lift174 (d : Data173 h p r) : Data174 h p r := by
  obtain ⟨P,e⟩ := d.system.exists
  obtain ⟨g,gen⟩ := Time0t.generator h e.closed
  exact ⟨d,fun _ co => Triple0ac.atWeak gen d.rank.le r d.rows co,
    fun _ co s => ⟨StrongRead.specialize d.rows d.ends co s, CommonTD.atStrong r d.rows d.ends co s⟩,
    fun _ co => CommonTD.actual r d.rows d.ends co,CommonTC.test r d.rows d.ends d.modes⟩

theorem Data174.split (d : Data174 h p r) : Split174 h r := by
  rcases d.toData173.split with ⟨O,co,kout,wout,_⟩|t|q|⟨a,s⟩
  · by_cases i : X h/Third.k h∈O
    · exact .inr (.inl ⟨O,co,kout,wout,i⟩)
    exact .inl ⟨O,co,kout,wout,i⟩
  · exact .inr (.inr (.inl t))
  · exact .inr (.inr (.inr (.inl q)))
  exact .inr (.inr (.inr (.inr ⟨a,s,StationaryStrong.obstruction d.rows d.ends d.tk a⟩)))

theorem witness174 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data174 h p r ∧ Split174 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,_⟩ := witness173 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d.lift174,d.lift174.split⟩

end QSR.Integration
