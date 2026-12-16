import FitW1e
import FieldW1e
import LiftW1e
import PairsW1e
import SharedLogW1e
import TangentW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B Ψ}
variable (h : Ready u₀ mark) {O : ValuationSubring K}

theorem exactW1e (r : Remaining) (rows : FieldRows h r) (curve : CurveFastW1b h)
    (clock : ClockW1c h) (inc : ∀ z ∈ Positions h, z ∈ O)
    (out : X h ∉ O) (refl : ReflectedW1c h O)
    (mov : δ (k h^3*(δ (j h)/δ (k h))) ≠ 0) :
    ExactW1e h := by
  have co : ConstantsIn O := fun z => inc _ ((Positions h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨u,d,f,m,y,z,ru,rd,rf,rm,ry,rz,nu,nq,face,test,-⟩ := refl
  have dk : δ (k h) ≠ 0 := by
    intro e
    apply out
    rw [X,e,zero_div]
    exact O.zero_mem
  have mem : ((δ (k h))⁻¹)^4*(k h^3*δ^[4] (k h)) ∈ O := by
    rw [mul_left_comm]
    exact O.toSubring.mul_mem (O.toSubring.pow_mem (inc _ (positions_mem h).1) _)
      (((clock O inc out).2 4).1)
  obtain ⟨t,rt⟩ : ∃ t, Reduces O (((δ (k h))⁻¹)^4*(k h^3*δ^[4] (k h))) t :=
    ⟨_,Reduces.self (⟨_,mem⟩ : O)⟩
  obtain ⟨rr,gg⟩ := fieldW1e h r rows curve clock inc out co ru rd rf rm ry rz rt
  obtain ⟨rad,rate,ang,root⟩ := coordinatesW1e nu face rr gg
  obtain ⟨du,dp,dc,dq,-⟩ := pairsW1e h dk co ru rd rf rm ry rz rt nu
  have mv : y-1+3+d/u ≠ y-1 := by
    intro eq
    apply mov
    apply test.mp
    have w : d+3*u=0 := by
      linear_combination u*eq - (div_mul_cancel₀ d nu)
    rw [w,mul_zero,zero_mul]
  have lg := tangentLogW1e h clock inc out
  obtain ⟨sh,eq,-⟩ := sharedLogW1e co lg (div_ne_zero nu two_ne_zero) mv
    du dp dc dq rad rate ang root
  exact liftW1e h curve inc dk co ru rd nu nq rfl mv sh eq

end QSR.Integration.Ord.AxisField.Lower
