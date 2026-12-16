import RealAV
import FromAU
import FromAZ
import ActualBC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.EulerAV
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 140000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

theorem noTwo {ξ : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w)
    (readξ : Reduces O (Ratio h s/(X h)⁻¹) ξ)
    (readings : JointAR.Readings h r O co s n t w ξ)
    (hn₂ : n=2) (eq : 4*n^2*ξ=2*t-8*w-32*(putConstant co s/t^2)) (nw : w≠0) :
    False := by
  subst n
  letI : CharZero (ResidueField O) := co.characteristic
  have ns : putConstant co s ≠ 0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  obtain ⟨_,_,_,_,dw,dt⟩ := First2x.coordinates r st g hw hu face dq data pole hp hq hn
  have copies := readings
  obtain ⟨daa,dbb,dmd,dqq⟩ := copies
  obtain ⟨hP,hH,hG⟩ := RawAU.from_rows r rows st g hw hu face dq data pole hp hq hn ord
    readξ daa dbb dmd dqq
  obtain ⟨dM,pd,_,qr,br⟩ := ThirdAZ.from_rows r rows st g hw hu face dq data pole hp hq hn ord
    readξ readings hP hH hG
  have pinned := PivotBC.actual r rows st g hw hu face dq data pole hp hq hn ord readξ
    readings hP qr br rfl eq nw
  exact incomingFalse (dM:=dM) co r s g face.nt nw dt dw ns data.sq eq pd pinned

end QSR.Integration.Ord.AxisField.Lower.EulerAV
