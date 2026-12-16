import CorrectAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP


noncomputable def Readings (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (s : ℂ) (n t w ξ : ResidueField O) : Prop :=
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
    let E := S*T*(z2g h s)⁻¹
    let N := centre h s
    let V := η*δ (P h)

    let α := putConstant co (m.a:ℂ)
    let β := putConstant co (m.b:ℂ)
    let σ := putConstant co s
    let l := σ/t^2
    let j := α*(putConstant co (r.K₀:ℂ)-4*putConstant co (m.lam:ℂ))/σ
    let i := α*putConstant co (m.lam:ℂ)/σ
    let C := constC α β (putConstant co (m.lam:ℂ)) (putConstant co (r.p₂ 0:ℂ))
      (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) w
    let D := constD α β σ (putConstant co (m.lam:ℂ)) (putConstant co (r.p₂ 0:ℂ))
      (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) w
    let R := Ratio h s/η
    let X₀ := leadX N T (W h) R (S/T^2) (a*(K₀-4*lam)/S)
    let Y₀ := leadY N T (W h) R (S/T^2) (a*(K₀-4*lam)/S)
    let A := α*β
    Reduces O ((P h+2-η*X₀)/η^2) (alpha n t w ξ l j i A C D) ∧
    Reduces O ((V-η*Y₀)/η^2) (beta n t w ξ l j i A C D+4*alpha n t w ξ l j i A C D) ∧
    Reduces O ((md (P h) N E V (η*δ N) (η*δ (η*δ N))/η-dm N T (W h) (S/T^2))/η)
      (flowM n t w l (leadX n t w ξ l j) (corrZ n t w ξ l) (corrW t w l A)
        (resP n t w ξ l j i A C D) (dotP n t w ξ l j i A C D)) ∧
    Reduces O ((eqQ2g (P h) N E V (η*δ V)/η-qu N T)/η) (obsQ n t w ξ l j i A C D)

end QSR.Integration.Ord.AxisField.Lower.JointAR
