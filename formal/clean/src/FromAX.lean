import VelocityAX
import ClockAX
import PhysicalAU
import FromAP
import DataAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.DiffAX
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

theorem from_rows {ξ uu : ResidueField O} (r : Remaining) (rows : FieldRows h r)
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
      η*RawAP.resP N T (W h) (Ratio h s/η) (S/T^2) (a*(K₀-4*lam)/S) (a*lam/S) (a*b₀) c₀ d₀)/η^2) uu) :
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
    let L := S/T^2
    let J := a*(K₀-4*lam)/S
    let H := a*lam/S
    let x := leadX N T (W h) R L J
    let zn := corrZ N T (W h) R L
    let wn := corrW T (W h) L (a*b₀)
    let pm := RawAP.resP N T (W h) R L J H (a*b₀) c₀ d₀
    let aa := JointAR.alpha n t w ξ l j i (α*β) C D
    let zz := RawAP.resP n t w ξ l j i (α*β) C D/4+n^2*ξ*leadX n t w ξ l j
    let ww := σ/(4*n)-σ*w/t

    Reduces O ((η*δ (mu N T (W h) L)-(dm N T (W h) L-2*mu N T (W h) L)
      -η*dMu N T (W h) L x zn wn)/η^2) (dMu n t w l aa zz ww) ∧
    Reduces O ((η*δ x-(leadY N T (W h) R L J-2*x)
      -η*StationAV.dx N T (W h) R L J H (a*b₀) c₀ d₀)/η^2)
      (StationAV.slopeX n t w ξ zz (-aa*t) ww (StationAV.moveR n ξ zz uu) (2*aa*l)) ∧
    Reduces O ((η*δ (leadY N T (W h) R L J-4*x)- -6*T
      -η*dGap N T (W h) (4*N^2*R) L x zn wn pm)/η^2)
      (dGap n t w (4*n^2*ξ) l aa zz ww uu) := by
  intro η T S a lam K₀ E N b₀ c₀ d₀ α β σ l j i C D R L₀ J H x zn wn pm aa zz ww
  obtain ⟨de,dE,dt,dl,dj⟩ := clock s r g face
  obtain ⟨hα,_,_,_⟩ := readings
  have hr := (RawAP.from_rows r rows st g hw hu face dq data pole hp hq hn ord readξ).1
  obtain ⟨wx,wy,_⟩ := RawAP.initial r rows st g hw hu face dq data pole hp hq hn ord readξ
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  obtain ⟨Z,rz,_,ez,_⟩ := ShiftedAH.transfer g face data pole hp hq hn mz
  obtain ⟨w1,_⟩ := RawAU.physical_width r rows st g hw hu face dq data pole hp hq hn wx wy rz ez
  have ew := ww_of_wave co hn face.nt face.speed ez w1
  have rl := (co.specialize s).div (face.speed.pow 2) (pow_ne_zero 2 face.nt)
  have hp₁ := wx.slope
  rw [sub_neg_eq_add] at hp₁
  have rates := directions (x:=x) (r:=pm) co g.ne hn data.rate face.speed readξ rl
    de dE dt dl rfl hp₁ hα hr hU ew
  exact corrected co data.rate face.speed hw readξ rl hn dj rates

end QSR.Integration.Ord.AxisField.Lower.DiffAX
