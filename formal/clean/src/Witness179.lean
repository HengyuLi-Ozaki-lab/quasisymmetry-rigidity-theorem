import Witness178
import FinalSv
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

structure Data179 (h : Ready u m) (p : Scalar) (r : Remaining) : Prop extends Data177 h p r where
  every : ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∈O → mass h∈O ∧ δ (U₀ h)∈O
  unit : ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∈O → (Third.k h)⁻¹∈O →
    X h∈O ∧ torque h∈O ∧ Z₀ h∈O

theorem Data177.lift179 (d : Data177 h p r) : Data179 h p r := by
  obtain ⟨P,e⟩ := d.system.exists
  have nk : Third.k h≠0 := inc_ne (curvature_nonzero h)
  have ok (O : ValuationSubring K) (co : ConstantsIn O) (ik : Third.k h∈O)
      (iu : (Third.k h)⁻¹∈O) : mass h∈O := by
    obtain ⟨κ,rk⟩ := StationaryStrong.datum ik
    have nz : κ≠0 := fun z => (small_iff nk).mp (z ▸ rk) iu
    exact SieveSv.unit_mass r d.rows e.closed d.rank.le co rk nz
  refine ⟨d,?_,?_⟩
  · intro O co ik
    by_cases iu : (Third.k h)⁻¹∈O
    · have im := ok O co ik iu
      exact ⟨im,(d.units O co ik iu im).2.2.1⟩
    have sk := (small_iff nk).mpr iu
    exact ⟨d.noSmall O co sk,d.zeroSlope O co sk⟩
  intro O co ik iu
  obtain ⟨ix,it,_,iz⟩ := d.units O co ik iu (ok O co ik iu)
  exact ⟨ix,it,iz⟩

theorem Data179.noExtra (d : Data179 h p r) : ¬Extra177 h := by
  rintro ⟨O,co,ik,out⟩
  exact out (d.every O co ik).1

theorem Data179.allStrong (d : Data179 h p r) (a : TraceGa.AllStrong h) : Double177 h :=
  (d.allStrongObstruction a).resolve_left (fun e => d.noExtra e.1)

def Split179 (h : Ready u m) (r : Remaining) : Prop :=
  (Weak175 h r ∧ WeakLaw177 h r) ∨ Common178 h r ∨ AllTangent173 h ∨
    (TraceGa.AllStrong h ∧ TraceGa.Static h r ∧ Double177 h)

theorem witness179 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data179 h p r ∧ Split179 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,q⟩ := witness178 w
  have b := d.lift179
  refine ⟨Ω,B,p,ψ,u,m,r,h,b,?_⟩
  rcases q with c|c|c|⟨a,s,_⟩
  · exact .inl c
  · exact .inr (.inl c)
  · exact .inr (.inr (.inl c))
  exact .inr (.inr (.inr ⟨a,s,b.allStrong a⟩))

end QSR.Integration
