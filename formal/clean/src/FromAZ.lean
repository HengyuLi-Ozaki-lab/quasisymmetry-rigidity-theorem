import DerivativeAZ
import QBAZ
import FromAX
import ActualAY
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ThirdAZ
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
open TestAL JointAR RawAP StationAV


open ChainAW

theorem from_rows {ξ uu vv gg : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w)
    (readξ : Reduces O (Ratio h s/(X h)⁻¹) ξ)

    (readings : JointAR.Readings h r O co s n t w ξ)
    (hP :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
    let E := S*T*(z2g h s)⁻¹
    let N := centre h s
    let V := η*δ (P h)

    let b₀ := realInclusion m.b
    let c₀ := constC a b₀ lam (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    let d₀ := constD a b₀ S lam (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    Reduces O ((eqM2g (P h) N E (η*δ N)/η-mu N T (W h) (S/T^2)-
      η*RawAP.resP N T (W h) (Ratio h s/η) (S/T^2) (a*(K₀-4*lam)/S) (a*lam/S) (a*b₀) c₀ d₀)/η^2) uu)
    (hH :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
    let E := S*T*(z2g h s)⁻¹
    let N := centre h s
    let V := η*δ (P h)

    let b₀ := realInclusion m.b
    let c₀ := constC a b₀ lam (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    let d₀ := constD a b₀ S lam (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    Reduces O ((MixedAK.rawH (P h) N E V (η*δ V) (η*δ N) (η*δ (η*δ N))/η-MixedAK.h0 N T (W h) (S/T^2)-
      η*RawAP.resH N T (W h) (Ratio h s/η) (S/T^2) (a*(K₀-4*lam)/S) (a*lam/S) (a*b₀) c₀ d₀)/η^2) vv)
    (hG :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
    let E := S*T*(z2g h s)⁻¹
    let N := centre h s
    let V := η*δ (P h)

    let b₀ := realInclusion m.b
    let c₀ := constC a b₀ lam (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    let d₀ := constD a b₀ S lam (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    Reduces O ((MixedAK.rawG (P h) N E V (η*δ V) (η*δ N) (η*δ (η*δ N))/η-MixedAK.b0 N T (W h) (S/T^2) (a*(K₀-4*lam)/S)-
      η*RawAP.resG N T (W h) (Ratio h s/η) (S/T^2) (a*(K₀-4*lam)/S) (a*lam/S) (a*b₀) c₀ d₀)/η^2) gg) :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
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
    let R := Ratio h s/η
    let L₀ := S/T^2
    let J₀ := a*(K₀-4*lam)/S
    let H₀ := a*lam/S
    let A₀ := a*realInclusion m.b
    let C₀ := constC a (realInclusion m.b) lam (realInclusion (r.p₂ 0))
      (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    let D₀ := constD a (realInclusion m.b) S lam (realInclusion (r.p₂ 0))
      (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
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

    let E := S*T*(z2g h s)⁻¹
    let V := η*δ (P h)
    let x := leadX N T (W h) R L₀ J₀
    let p₁ := resP N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀
    let dp := dotP N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀
    let za := corrZ N T (W h) R L₀
    let wa := corrW T (W h) L₀ A₀
    let aa := JointAR.alpha n t w ξ l j i A C D
    let bb := JointAR.beta n t w ξ l j i A C D+4*aa
    let xx := leadX n t w ξ l j
    let yy := leadY n t w ξ l j
    let pm := resP n t w ξ l j i A C D
    let pf := resH n t w ξ l j i A C D
    let zz := pm/4+n^2*ξ*xx
    let ww := σ/(4*n)-σ*w/t
    let d₂ := dMu n t w l aa zz ww
    let d₁ := dirP n t w ξ l j i A C D zn tn wn ξn ln cn dn
    ∃ d, Pair74 h O η 1 uu d ∧
    let m₃ := md3 d₂ aa (mu n t w l) d₁ xx pm d uu
    let q₃ := q3 vv m₃ n uu
    Reduces O ((md (P h) N E V (η*δ N) (η*δ (η*δ N))/η-dm N T (W h) L₀-
      η*flowM N T (W h) L₀ x za wa p₁ dp)/η^2) m₃ ∧
    Reduces O ((eqQ2g (P h) N E V (η*δ V)/η-qu N T-
      η*obsQ N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀)/η^2) q₃ ∧
    Reduces O ((eqB2g (P h) N E V/η-bu N T (W h) L₀ J₀-
      η*obsB N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀)/η^2)
      (b3 gg bb aa xx (mu n t w l) yy pm uu (MixedAK.h0 n t w l) pf vv n q₃) := by
  intro η T S a lam K₀ N α β σ l j i C D R L₀ J₀ H₀ A₀ C₀ D₀ A lam₀ r₆ r₇ r₈
  intro zn tn wn ξn ln cn dn E V x p₁ dp za wa aa bb xx yy pm pf zz ww d₂ d₁
  obtain ⟨de,dE,_,_,_⟩ := DiffAX.clock s r g face
  obtain ⟨r1,_,_,_,mr,_⟩ := RealAY.actual r rows st g hw hu face dq data pole hp hq hn ord readξ
  obtain ⟨_,_,_,_,al,aj,_,_,_,_,_,mt,mw,_,ml,_⟩ :=
    RealAY.arguments r rows st g hw hu face dq data pole hp hq hn ord readξ
  have r2 := (DiffAX.from_rows r rows st g hw hu face dq data pole hp hq hn ord readξ readings hP).1
  obtain ⟨ra,rb,_,_⟩ := readings
  obtain ⟨wx,wy,_⟩ := RawAP.initial r rows st g hw hu face dq data pole hp hq hn ord readξ
  obtain ⟨rP,rH,_⟩ := RawAP.from_rows r rows st g hw hu face dq data pole hp hq hn ord readξ
  have rm := leading g.ne g.tiny rP hP
  have rf := leading g.ne g.tiny rH hH
  have rx := wx.slope
  have ry := wy.slope
  rw [sub_neg_eq_add] at rx
  rw [sub_zero] at ry
  have rμ := JointAR.muVal_read data.rate face.speed hw al.val
  have rh := (MixedAK.base data.rate face.speed hw al.val aj.val).1
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := low (first_coords h).2.2.2
  have mp : P h∈intrinsic h :=
    mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ mx)
  have mn : N∈intrinsic h :=
    add_mem mp (mul_mem (mul_mem (inv_mem mz) g.inside) (intrinsic_stable h _ mz))
  have me : E∈intrinsic h :=
    mul_mem (mul_mem ((intrinsic h).algebraMap_mem s) (mul_mem g.inside
      (pow_mem (intrinsic_jets h 0).1 2))) (inv_mem mz)

  have mF := ThirdAZ.inside g mp mn me mt mw ml mr
  obtain ⟨d,pd,d3⟩ := ThirdAZ.readM (x:=x) (H:=dp) g de dE rfl mF hP za wa wx.term rx ra rμ rm r1 r2
  have q := ThirdAZ.readQ co g.ne data.rate za wa dp hP hH d3
  have b := ThirdAZ.readB co g.ne g.tiny data.rate rx ry ra rb rμ rm rh rf hP hH hG q
  exact ⟨d,pd,d3,q,b⟩

end QSR.Integration.Ord.AxisField.Lower.ThirdAZ
