import Witness172
import Final0aa
import FinalTA
import FinalGf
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

def Collision173 (h : Ready u m) (r : Remaining) : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O), Third.k h∉O ∧ W h∉O ∧
    ∃ R, ClockW0j h O (X h)⁻¹ R ∧ Reduces O ((X h)⁻¹*W h) (-R) ∧
      CommonTA.Classification h O (X h)⁻¹ R (putConstant co (CommonTA.labelTA m r))

def AllTangent173 (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∈O

def Pair173 (h : Ready u m) (r : Remaining) : Prop :=
  ∃ (S O : ValuationSubring K), ConstantsIn S ∧ StrongEnd h S ∧ ConstantsIn O ∧
    Third.k h∉O ∧ X h∈O ∧
    (∀ J : ValuationSubring K, ConstantsIn J → mass h∉J → Third.k h∈J → Reduces J (Third.k h) 0) ∧
    ((torque h∈O ∧ Bound0y.diff m r=1 ∧ Bound0y.tag m r= -10 ∧ m.b*m.lam= -70/3) ∨
     (torque h∉O ∧ ∃ w x t, FastGf.Seven h r O w x t ∧ FastGf.Chosen m r ∧
       FastGe.short h O (X h-FastGe.c x) ∧ FastGe.short h O (torque h/Third.k h-FastGe.c t)))

def Split173 (h : Ready u m) (r : Remaining) : Prop :=
  Collision173 h r ∨ AllTangent173 h ∨ Pair173 h r ∨
    (TraceGa.AllStrong h ∧ TraceGa.Static h r)

structure Data173 (h : Ready u m) (p : Scalar) (r : Remaining) : Prop where
  domain : Domain Ω
  eq : Equilibrium Ω B p
  qs : StrongQS Ω B p ψ u
  sections : m.Sections u p r
  rows : FieldRows h r
  chosen : Selected80 h 0
  system : ∃! P, Seven h (Lead.system m.a m.b m.lam r) P
  rank : Algebra.trdeg ℂ (intrinsic h) = 1
  ends : EndsW0j h
  ty : Transcendental ℂ (mass h)
  barrier : Time0t.Barrier h r
  limits : Time0u.Limits h r
  modes : Fast0w.Modes h r
  spec : Spectrum0x.Spectrum h r
  bounded : Bound0y.Consequences h r
  locked : Static0z.Restriction h r
  strong : Strong0aa.Rule h r
  poles : PoleDataW0 h
  tk : Transcendental ℂ (Third.k h)
  tw : Transcendental ℂ (W h)
  bound : Bounded0i h
  gain : ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
    GainsN1s h O ∧ EndpointW0r h r O

theorem Data173.split (d : Data173 h p r) : Split173 h r := by
  by_cases coll : ∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∉O ∧ W h∉O
  · obtain ⟨O,co,out,bad⟩ := coll
    exact .inl ⟨O,co,out,bad,CommonTA.actual r d.rows d.ends co out bad⟩
  have iw (O : ValuationSubring K) (co : ConstantsIn O) (out : Third.k h∉O) : W h∈O :=
    Classical.byContradiction fun bad => coll ⟨O,co,out,bad⟩
  right
  by_cases atg : AllTangent173 h
  · exact .inl atg
  unfold AllTangent173 at atg
  push_neg at atg
  obtain ⟨S,cs,ks,xs⟩ := atg
  have se : StrongEnd h S := ⟨ks,xs,iw S cs ks⟩
  right
  by_cases yes : ∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∉O ∧ X h∈O
  · obtain ⟨O,co,out,ix⟩ := yes
    refine .inl ⟨S,O,cs,se,co,out,ix,?_,?_⟩
    · intro J cj yp ik
      obtain ⟨κ,rk⟩ : ∃ κ, Reduces J (Third.k h) κ := ⟨_,Reduces.self (⟨_,ik⟩:J)⟩
      have z : κ=0 := Classical.byContradiction
        (FastGe.unit_conflict d.rows d.ends d.spec.1 co out ix cs se cj yp rk)
      exact z ▸ rk
    · by_cases it : torque h∈O
      · exact .inl ⟨it,(d.strong S cs se).2 (d.locked O co out ix it)⟩
      exact .inr ⟨it,FastGf.last_branch d.rows d.ends d.spec.1 co out ix it cs se⟩
  have all : TraceGa.AllStrong h := fun O co out =>
    ⟨out,fun x => yes ⟨O,co,out,x⟩,iw O co out⟩
  obtain ⟨P,e⟩ := d.system.exists
  exact .inr ⟨all,ShearGd.static r d.rows d.ends e.closed d.rank.le d.tk d.ty all⟩

theorem witness173 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data173 h p r ∧ Split173 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,e⟩ := witness_strong0aa w
  obtain ⟨dom,mag,qs,sec,rows,sel,per,rank,ends,ty,b,l,ms,sp,bd,rs,sg,pl,tk,tw,ib,gn⟩ := e
  have d : Data173 h p r := ⟨dom,mag,qs,sec,rows,sel,per,rank,ends,ty,b,l,ms,sp,bd,rs,sg,pl,tk,tw,ib,gn⟩
  exact ⟨Ω,B,p,ψ,u,m,r,h,d,d.split⟩

end QSR.Integration
