import LawW1d
import SpectrumW1d
import MotionW1d
import PositiveW1d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem movingW1d (rows : FieldRows h r) (curve : CurveFastW1b h)
    (fast : FastTwo h (k h) (X h)) (clock : ClockW1c h) :
    δ (k h^3*(δ (j h)/δ (k h))) ≠ 0 := by
  intro du
  obtain ⟨O,inc,out,_⟩ := fast.2.2.1
  have co : ConstantsIn O := fun z => inc _ ((Positions h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨y,z,v,κ,σ,ry,rz,rv,rk,rj,zz,eq⟩ := lawW1d h r rows curve clock inc out du co
  have dk : δ (k h) ≠ 0 := by
    intro e
    apply out
    rw [X,e,zero_div]
    exact O.zero_mem
  have nn := nNonW1d h dk inc curve co rk rj rv
  obtain ⟨pa,pu,pj,pn,pA,pB⟩ := motionW1d h dk co du ry rz rv rk rj zz
  have bd (z : K) (mz : z ∈ intrinsic h) :
      k h*(δ (k h))⁻¹ * δ z / z ∈ O := by
    rw [mul_assoc,mul_div_assoc]
    exact O.toSubring.mul_mem (as_member rk) ((clock O inc out).1 _ mz)
  exact specW1d co bd pa pu pj pn pA pB (by ring) nn eq

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

theorem witness_movingW1d (bad : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧ FieldRows h r ∧
      Selected80 h 1 ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧
      (CurvatureTwo h ∨ (IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧
        FastTwo h (Third.k h) (X h) ∧ δ (Third.j h) ≠ 0 ∧ CurveFastW1b h ∧ ClockW1c h ∧
        δ (Third.k h^3*(δ (Third.j h)/δ (Third.k h))) ≠ 0 ∧
        ∀ O : ValuationSubring K, (∀ z ∈ Positions h, z ∈ O) → X h ∉ O → ReflectedW1c h O)) := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,arms⟩ := witness_clockW1c bad
  refine ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,?_⟩
  rcases arms with c|⟨q,f,dj,cur,clk⟩
  · exact Or.inl c
  · exact Or.inr ⟨q,f,dj,cur,clk,movingW1d h r rows cur f clk,fun O inc out =>
      reflectW1c h cur inc out (finiteW1c h r rows cur clk inc out)⟩

end QSR.Integration

