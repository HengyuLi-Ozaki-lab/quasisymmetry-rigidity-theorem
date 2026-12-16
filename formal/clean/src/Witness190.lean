import Witness189
import FinalFastTk
import FinalTO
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

def First190 (h : Ready u m) (r : Remaining) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O →
    ∃ w t S U V₀, LinearTk.First h r O w t S U V₀

def Other190 (h : Ready u m) (r : Remaining) : Prop :=
  Bound0y.tag m r= -169/2 ∨ ∃ O : ValuationSubring K,
    ConstantsIn O ∧ Third.k h∉O ∧ W h∈O

theorem Data179.first190 (d : Data179 h p r) (z : r.p₂ 1=0)
    (g : Unit186 h r) (ord : Order189 h) : First190 h r := by
  intro O co out
  obtain ⟨w,t,s⟩ := g.2 O co out
  exact ⟨w,t,LinearTk.initial s d.rows z (ord O co out)⟩

theorem Data179.other190 (d : Data179 h p r)
    (c : Common178 h r) (labels : CommonTK.Labels m r) : Other190 h r := by
  obtain ⟨O,co,out,_,_⟩ := c.1
  obtain ⟨_,a⟩ := d.system.exists
  by_cases p : ∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∉O ∧ W h∈O
  · exact .inr p
  have all (R : ValuationSubring K) (u : ConstantsIn R) (e : Third.k h∉R) : W h∉R :=
    fun f => p ⟨R,u,e,f⟩
  have bad (χ : ℂ) (q : CommonTM.Label χ (Bound0y.tag m r:ℂ)) : False :=
    CommonTO.no_common r d.rows d.ends d.modes a.closed d.rank.le q all co out
  rcases labels with ⟨v,_⟩|⟨v,_⟩|⟨v,_⟩
  · exact (bad (-9) (.inl ⟨rfl,by rw [v];norm_num⟩)).elim
  · exact (bad (583/5) (.inr ⟨rfl,by rw [v];norm_num⟩)).elim
  exact .inl v

def Split190 (h : Ready u m) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r ∧ Other190 h r) ∨
  (Rapid183 h r ∧ Unit186 h r ∧ First190 h r ∧ ¬Pair188 h r)

theorem witness190 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Split190 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,a⟩ := witness189 w
  refine ⟨Ω,B,p,ψ,u,m,r,h,d,z,?_⟩
  rcases a with ⟨c,l⟩|⟨q,g,ord,n⟩
  · exact .inl ⟨c,l,d.other190 c l⟩
  exact .inr ⟨q,g,d.first190 z g ord,n⟩

end QSR.Integration
