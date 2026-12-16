import ArgumentsAY
import SpecialAY
import RatePAW
import RateBetaAW
import RateAlphaAW
import RateKAW
import InsideAW
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RealAY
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
open TestAL RawAP JointAR StationAV ChainAW

noncomputable def Observed (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (s : ℂ) (n t w ξ : ResidueField O) : Prop :=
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
  Reduces O ((η*δ (resP N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀)-(dotP N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀))/η) (dirP n t w ξ l j i A C D zn tn wn ξn ln cn dn) ∧
  Reduces O ((η*δ (beta N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀)-(dotBeta N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀))/η) (dirBeta n t w ξ l j i A C D zn tn wn ξn ln cn dn) ∧
  Reduces O ((η*δ (alpha N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀)-(beta N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀+(leadX N T (W h) R L₀ J₀)^2-dx N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀-(N-2)*force N T (W h) R L₀))/η) (dirAlpha n t w ξ l j i A C D zn tn wn ξn ln cn dn) ∧
  Reduces O ((η*δ (force N T (W h) R L₀)-(4*force N T (W h) R L₀+(N-2)*factorK N T (W h) R L₀))/η) (dirK n t w ξ l j i A C D zn tn wn ξn ln cn dn) ∧
  resP N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀∈intrinsic h ∧
  beta N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀∈intrinsic h ∧
  alpha N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀∈intrinsic h ∧
  force N T (W h) R L₀∈intrinsic h ∧
  Reduces O (force N T (W h) R L₀) (force n t w ξ l) ∧
  Reduces O (factorK N T (W h) R L₀) (factorK n t w ξ l)

theorem actual {ξ : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w)
    (readξ : Reduces O (Ratio h s/(X h)⁻¹) ξ) :
    Observed h r O co s n t w ξ := by
  obtain ⟨an,at',aw,ar,al,aj,ai,aa,ac,ad,mn,mt,mw,mr,ml,mj,mi,ma,mc,md⟩ :=
    arguments r rows st g hw hu face dq data pole hp hq hn ord readξ
  obtain ⟨f,k⟩ := factors co hn an.val at'.val aw.val ar.val al.val
  exact ⟨rateP co hn face.nt an at' aw ar al aj ai aa ac ad,
    rateBeta co hn face.nt an at' aw ar al aj ai aa ac ad,
    rateAlpha co hn face.nt an at' aw ar al aj ai aa ac ad,
    rateK co hn face.nt an at' aw ar al aj ai aa ac ad,
    inP mn mt mw mr ml mj mi ma mc md, inBeta mn mt mw mr ml mj mi ma mc md,
    inAlpha mn mt mw mr ml mj mi ma mc md, inK mn mt mw mr ml mj mi ma mc md,f,k⟩

theorem atTwo {ξ : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w)
    (readξ : Reduces O (Ratio h s/(X h)⁻¹) ξ)
    (hn₂ : n=2) (eq : 4*n^2*ξ=2*t-8*w-32*(putConstant co s/t^2)) :
    let η := (X h)⁻¹
    let T := η*k h^2
    let N := centre h s
    let R := Ratio h s/η
    let L₀ := algebraMap ℂ K s/T^2
    Reduces O (force N T (W h) R L₀) 0 ∧ Reduces O (factorK N T (W h) R L₀) (3*t*w/16) := by
  rw [hn₂] at eq
  norm_num at eq
  exact special co data.rate face.speed hw readξ
    ((co.specialize s).div (face.speed.pow 2) (pow_ne_zero _ face.nt)) hn₂ eq

end QSR.Integration.Ord.AxisField.Lower.RealAY
