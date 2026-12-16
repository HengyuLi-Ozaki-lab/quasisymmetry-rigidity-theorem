import Witness180
import Final0ak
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

theorem Data179.atAllZeros (d : Data179 h p r) {O : ValuationSubring K} (co : ConstantsIn O)
    (ik : Reduces O (Third.k h) 0) : Z₀ h∈O := by
  obtain ⟨P,e⟩ := d.system.exists
  obtain ⟨_,gen⟩ := generator h e.closed
  exact Four0ak.finite_regular gen d.rank.le r d.rows co ik

theorem Data179.noDouble (d : Data179 h p r) : ¬Double177 h := by
  rintro ⟨O,co,ik,z,_⟩
  exact z (d.atAllZeros co ik)

theorem Data179.regular (d : Data179 h p r) {O : ValuationSubring K} (co : ConstantsIn O)
    (ik : Third.k h∈O) : Z₀ h∈O ∧ Spectrum0x.P h∈O ∧ mass h∈O ∧ δ (U₀ h)∈O := by
  have iz := (d.mild d.noExtra d.noDouble O co ik).1
  exact ⟨iz,(d.spec.2.2.1 O co ik).mpr iz,d.every O co ik⟩

theorem Data179.notAllStrong (d : Data179 h p r) : ¬TraceGa.AllStrong h :=
  fun a => d.noDouble (d.allStrong a)

def Split181 (h : Ready u m) (r : Remaining) : Prop :=
  (Common178 h r ∧ CommonTK.Labels m r) ∨ AllTangent173 h

theorem witness181 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ Split181 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,q⟩ := witness180 w
  refine ⟨Ω,B,p,ψ,u,m,r,h,d,?_⟩
  rcases q with c|c|⟨c,_⟩
  · exact .inl c
  · exact .inr c
  exact (d.notAllStrong c).elim

end QSR.Integration
