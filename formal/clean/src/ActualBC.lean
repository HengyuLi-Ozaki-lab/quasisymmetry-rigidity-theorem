import PhysicalBC
import ActualBD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PivotBC
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M ξ : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV
open ChainAW

theorem actual {ξ uu q₃ b₃ : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w)
    (readξ : Reduces O (Ratio h s/(X h)⁻¹) ξ)

    (readings : JointAR.Readings h r O co s n t w ξ)
    (hU :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
    let E := S*T*(z2g h s)⁻¹
    let N := centre h s

    let b₀ := realInclusion m.b
    let c₀ := constC a b₀ lam (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    let d₀ := constD a b₀ S lam (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    Reduces O ((eqM2g (P h) N E (η*δ N)/η-mu N T (W h) (S/T^2)-
      η*RawAP.resP N T (W h) (Ratio h s/η) (S/T^2) (a*(K₀-4*lam)/S) (a*lam/S) (a*b₀) c₀ d₀)/η^2) uu)
    (hq₃ :
  let η := (X h)⁻¹
  let T := η*k h^2
  let S := algebraMap ℂ K s
  let a := realInclusion m.a
  let lam := realInclusion m.lam
  let K₀ := realInclusion r.K₀
  let N := centre h s

  let R := Ratio h s/η
  let L₀ := S/T^2
  let J₀ := a*(K₀-4*lam)/S
  let H₀ := a*lam/S
  let A₀ := a*realInclusion m.b
  let C₀ := constC a (realInclusion m.b) lam (realInclusion (r.p₂ 0))
    (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
  let D₀ := constD a (realInclusion m.b) S lam (realInclusion (r.p₂ 0))
    (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
  let E := S*T*(z2g h s)⁻¹
  let V := η*δ (P h)
  Reduces O ((eqQ2g (P h) N E V (η*δ V)/η-qu N T
    -η*obsQ N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀)/η^2) q₃)
    (hb₃ :
  let η := (X h)⁻¹
  let T := η*k h^2
  let S := algebraMap ℂ K s
  let a := realInclusion m.a
  let lam := realInclusion m.lam
  let K₀ := realInclusion r.K₀
  let N := centre h s

  let R := Ratio h s/η
  let L₀ := S/T^2
  let J₀ := a*(K₀-4*lam)/S
  let H₀ := a*lam/S
  let A₀ := a*realInclusion m.b
  let C₀ := constC a (realInclusion m.b) lam (realInclusion (r.p₂ 0))
    (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
  let D₀ := constD a (realInclusion m.b) S lam (realInclusion (r.p₂ 0))
    (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
  let E := S*T*(z2g h s)⁻¹
  let V := η*δ (P h)
  Reduces O ((eqB2g (P h) N E V/η-bu N T (W h) L₀ J₀
    -η*obsB N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀)/η^2) b₃)
    (hn₂ : n=2) (eq : 4*n^2*ξ=2*t-8*w-32*(putConstant co s/t^2)) (nw : w≠0) :
    let η := (X h)⁻¹
    let N := centre h s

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
    let A := α*β
    let lam₀ := putConstant co (m.lam:ℂ)
    let r₆ := putConstant co (r.p₂ 0:ℂ)
    let r₇ := putConstant co (r.p₂ 1:ℂ)
    let r₈ := putConstant co (r.p₂ 2:ℂ)
    let zn := corrZ n t w ξ l
    let tn := -leadX n t w ξ l j*t
    let wn := corrW t w l A
    let ξn := moveR n ξ zn (resP n t w ξ l j i A C D)
    let ln := 2*leadX n t w ξ l j*l
    let cn := (2*(β*lam₀-4*r₆+2*β*r₈/α)*w-6*β*r₇)*wn
    let dn := (6*σ*r₇/α-2*lam₀^2)*wn
    let X₀ := leadX n t w ξ l j
    let Y₀ := leadY n t w ξ l j
    let aa := alpha n t w ξ l j i A C D
    let bb := beta n t w ξ l j i A C D
    let zz := resP n t w ξ l j i A C D/4+n^2*ξ*X₀
    let ww := σ/(4*n)-σ*w/t
    let x₂ := slopeX n t w ξ zz (-aa*t) ww (moveR n ξ zz uu) (2*aa*l)
    let g₂ := dGap n t w (4*n^2*ξ) l aa zz ww uu
    let rQ := ExtraBD.rQ n ξ X₀ Y₀ aa (bb+4*aa)
    let rB := ExtraBD.rB n ξ X₀ Y₀ aa (bb+4*aa)
    Pinned h O η N zn ((b₃-rB)/16)
      (3*X₀*aa-x₂-dirAlpha n t w ξ l j i A C D zn tn wn ξn ln cn dn)
      (q₃/4+2*X₀*bb-g₂+aa*(Y₀-4*X₀)-rQ/4-dirBeta n t w ξ l j i A C D zn tn wn ξn ln cn dn)
      (dirK n t w ξ l j i A C D zn tn wn ξn ln cn dn) (3*t*w/16) := by
  have bd := ExtraBD.actual r rows st g hw hu face dq data pole hp hq hn ord readξ readings hb₃
  exact physical r rows st g hw hu face dq data pole hp hq hn ord readξ readings hU hq₃ bd.2 hn₂ eq nw

end QSR.Integration.Ord.AxisField.Lower.PivotBC
