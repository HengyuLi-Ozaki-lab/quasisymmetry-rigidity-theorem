import ExactW1e
import NonzeroW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B Ψ}
variable (h : Ready u₀ mark) {O : ValuationSubring K}

def CircleLawW1e : Prop :=
  ∃ α β : ℝ, α ≠ 0 ∧
    (j h-realInclusion β)^2+((k h)⁻¹^2-(realInclusion α)⁻¹)^2=2*((realInclusion α)⁻¹)^2 ∧
    (let H := (realInclusion α)⁻¹
     let B := realInclusion β
     let a := realInclusion mark.a
     let b := realInclusion mark.b
     let V := k h^2*(j h-B)
     (b+a*(B^2+H^2))*(H*k h^2+1)+2*a*B*H*V ≠ 0)

theorem circle_lawW1e (r : Remaining) (rows : FieldRows h r) (curve : CurveFastW1b h)
    (clock : ClockW1c h) (fast : FastTwo h (k h) (X h))
    (mov : δ (k h^3*(δ (j h)/δ (k h))) ≠ 0)
    (rf : ∀ O : ValuationSubring K, (∀ z ∈ Positions h, z ∈ O) → X h ∉ O → ReflectedW1c h O) :
    ExactW1e h ∧ CircleLawW1e h := by
  obtain ⟨O,inc,out,-⟩ := fast.2.2.1
  have dk : δ (k h) ≠ 0 := by
    intro e
    apply out
    rw [X,e,zero_div]
    exact O.zero_mem
  have ex := exactW1e h r rows curve clock inc out (rf O inc out) mov
  refine ⟨ex,?_⟩
  obtain ⟨U,C,nu,nc,np,ru,rc,dj,eq,du,dc⟩ := ex
  obtain ⟨α,β,ha,law⟩ := circleW1e h dk nu nc np ru rc dj eq du dc
  exact ⟨α,β,ha,law,nonzeroW1e h dk ha law⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000

theorem witness_circleW1e (bad : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧ FieldRows h r ∧
      Selected80 h 1 ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧
      (CurvatureTwo h ∨ (IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧
        FastTwo h (Third.k h) (X h) ∧ δ (Third.j h) ≠ 0 ∧ CurveFastW1b h ∧ ClockW1c h ∧
        δ (Third.k h^3*(δ (Third.j h)/δ (Third.k h))) ≠ 0 ∧ ExactW1e h ∧ CircleLawW1e h ∧
        ∀ O : ValuationSubring K, (∀ z ∈ Positions h, z ∈ O) → X h ∉ O → ReflectedW1c h O)) := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,arms⟩ := witness_movingW1d bad
  refine ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,?_⟩
  rcases arms with c|⟨q,f,dj,cur,clk,mov,rf⟩
  · exact Or.inl c
  · obtain ⟨ex,law⟩ := circle_lawW1e h r rows cur clk f mov rf
    exact Or.inr ⟨q,f,dj,cur,clk,mov,ex,law,rf⟩

end QSR.Integration
