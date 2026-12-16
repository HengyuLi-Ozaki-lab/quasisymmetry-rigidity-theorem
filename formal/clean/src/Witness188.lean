import Witness187
import FinalGw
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

def Pair188 (h : Ready u m) (r : Remaining) : Prop :=
  ∃ β η γ θ : ℝ, P h ^2-realInclusion (16*tcE m r*m.a^2)*U₀ h-realInclusion β*P h=realInclusion γ ∧
    δ (mass h)= -2*realInclusion 1*q68 h*U₀ h+realInclusion η*P h+realInclusion θ

theorem Data179.noPair (d : Data179 h p r) (z : r.p₂ 1=0) (c : centerTb m r) : ¬Pair188 h r := by
  rintro ⟨β,η,γ,θ,g,v⟩
  have nk : 16*tcE m r≠0 := mul_ne_zero (by norm_num)
    (div_ne_zero (sub_ne_zero.mpr c.1) (by norm_num))
  have po (O : ValuationSubring K) (co : ConstantsIn O) (_ik : Third.k h∉O) :
      PairTe h O 1 (16*tcE m r*m.a^2) β η := by
    constructor
    · rw [g]; exact co _
    · have q : δ (mass h)+2*realInclusion 1*q68 h*U₀ h-realInclusion η*P h=realInclusion θ :=
        by rw [v]; ring
      rw [q]; exact co _
  obtain ⟨T,J,x,s,o⟩ := d.motion one_ne_zero nk po
  exact HarmonicGw.excludeOne d.rows z o c

def Split188 (h : Ready u m) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r) ∨ (Rapid183 h r ∧ Unit186 h r ∧ ¬Pair188 h r)

theorem witness188 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ r.p₂ 1=0 ∧ Split188 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,z,a⟩ := witness187 w
  refine ⟨Ω,B,p,ψ,u,m,r,h,d,z,?_⟩
  rcases a with c|⟨q,g⟩
  · exact .inl c
  exact .inr ⟨q,g,d.noPair z g.1.1⟩

end QSR.Integration
