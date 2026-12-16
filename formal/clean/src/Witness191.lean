import Witness190
import FinalFastTm
import LabelTf
import FinalTP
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
open FastGe Spectrum0x

open LinearTk

def Kind191 (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  StrongEnd h O ∨
  (X h∈O ∧ torque h∈O ∧ Static0z.Static m r ∧ Bound0y.diff m r=1) ∨
  (X h∈O ∧ torque h∉O ∧ FastTc.SevenLabels m r ∧ ∃ w x t, FastTc.Seven h r O w x t)

def Plain191 (m : Mark Ω B ψ) (r : Remaining) : Prop :=
  (Bound0y.tag m r=52/9 ∧ CommonTD.H2 m r= -320/27 ∧ ∃ t, CommonTP.GF0 m r t) ∨
  (Bound0y.tag m r= -7796/583 ∧ CommonTD.H2 m r= -3842240/339889 ∧ ∃ t, CommonTP.GF1 m r t)

def Bundle191 (h : Ready u m) (r : Remaining) : Prop :=
  Common178 h r ∧ CommonTK.Labels m r ∧
    ((Bound0y.tag m r= -169/2 ∧ CommonTD.H2 m r= -13850455/28952) ∨
      (Plain191 m r ∧ ∃ O : ValuationSubring K,
        ConstantsIn O ∧ Third.k h∉O ∧ W h∈O ∧ Kind191 h r O))

theorem Data179.kind191 (d : Data179 h p r) (l : CommonTK.Labels m r)
    {O : ValuationSubring K} (co : ConstantsIn O) (ik : Third.k h∉O) (iw : W h∈O) :
    Kind191 h r O := by
  by_cases ix : X h∈O
  · by_cases it : torque h∈O
    · have s := d.locked O co ik ix it
      exact .inr (.inl ⟨ix,it,s,(FastTf.slow l s).1⟩)
    obtain ⟨z,q⟩ := FastTc.actual d.rows d.spec.1 co ik ix it
    rcases q with ⟨s,_⟩|⟨s,_⟩|g
    · exact (FastTf.notOne l z s).elim
    · exact (FastTf.notTwo l z s).elim
    exact .inr (.inr ⟨ix,it,g⟩)
  exact .inl ⟨ik,ix,iw⟩

theorem Data179.bundle191 (d : Data179 h p r) (e : Common178 h r)
    (l : CommonTK.Labels m r) (o : Other190 h r) : Bundle191 h r := by
  obtain ⟨O,co,out,iw,ix⟩ := e.1
  refine ⟨e,l,?_⟩
  have decide : (Bound0y.tag m r= -169/2 ∧ CommonTD.H2 m r= -13850455/28952) ∨ Plain191 m r := by
    rcases l with ⟨a,b⟩|⟨a,b⟩|v
    · exact .inr (.inl ⟨a,b,CommonTP.read0 r d.rows d.ends co out iw ix a⟩)
    · exact .inr (.inr ⟨a,b,CommonTP.read1 r d.rows d.ends co out iw ix a⟩)
    exact .inl v
  rcases decide with z|g
  · exact .inl z
  rcases o with q|⟨P,cp,kp,wp⟩
  · rcases g with ⟨a,_⟩|⟨a,_⟩ <;> rw [a] at q <;> norm_num at q
  exact .inr ⟨g,P,cp,kp,wp,d.kind191 l cp kp wp⟩

theorem Data179.setup191 (d : Data179 h p r) (a : Unit186 h r) (f : First190 h r) :
    Setup h r := by
  obtain ⟨_,e⟩ := d.system.exists
  refine ⟨d.rows,e.closed,d.rank.le,div_ne_zero (sub_ne_zero.mpr a.1.1.1) (by norm_num),f,?_⟩
  intro O co ik
  exact ⟨(d.additional O co ik).1,(d.additional O co ik).2,d.every O co ik⟩

def Rate191 (h : Ready u m) (r : Remaining) : Prop :=
  Setup h r ∧ ¬Pair188 h r ∧ ∃ θ, MassLaw h r θ ∧
    ((eta m r=3/2 ∧ ∃ d, pred h=realInclusion d) ∨ ∃ b, Speed m r b ∧
      (∀ O : ValuationSubring K, ConstantsIn O → Third.k h∈O → δ (P h)∈O) ∧
      ∃ μ C : ℝ, defect h b=realInclusion μ ∧ energy h r=realInclusion C)

theorem rate191 (s : Setup h r) (n : ¬Pair188 h r) : Rate191 h r := by
  obtain ⟨θ,g⟩ := s.mass_law
  refine ⟨s,n,θ,g,?_⟩
  by_cases q : 2+gain m r=0
  · refine .inl ⟨?_,s.slow q⟩
    unfold eta
    linear_combination -q/2
  have v : Speed m r (2*(m.a*m.b)/(2+gain m r)) := div_mul_cancel₀ _ q
  exact .inr ⟨_,v,s.whole v g⟩

def Split191 (h : Ready u m) (r : Remaining) := Bundle191 h r ∨ Rate191 h r

theorem witness191 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Split191 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,a⟩ := witness190 w
  refine ⟨Ω,B,p,ψ,u,m,r,h,d,z,?_⟩
  rcases a with ⟨c,l,o⟩|⟨_,b,f,n⟩
  · exact .inl (d.bundle191 c l o)
  exact .inr (rate191 (d.setup191 b f) n)
end QSR.Integration
