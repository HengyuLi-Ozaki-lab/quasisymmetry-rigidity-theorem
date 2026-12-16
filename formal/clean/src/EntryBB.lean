import ConnectBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {s : ℂ} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O}


theorem localCone (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n=0) :
    Constraints h O s ∧ TangentCone h O s := by
  letI : CharZero (ResidueField O) := co.characteristic
  have org := OriginAG.localConstraints r rows st g hw hu face dq data pole hp hq hn
  have a := org.chart
  obtain ⟨σ,d⟩ := dataOf r rows st g hw hu face dq data a
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have hs : putConstant co s≠0 := by
    rw [data.sign];exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  exact ⟨localBounds r rows st g hw hu face dq data pole hp hq hn,
    physicalCone d rows st g a hw hu face mz data.nonzero hs⟩

end QSR.Integration.Ord.AxisField.Lower.OriginAS
