import InsideBD
import LinkBD
import WavesBD
import ValueBD
import ActualAY
import DataAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ExtraBD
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


theorem actual {ξ b₃ : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w)
    (readξ : Reduces O (Ratio h s/(X h)⁻¹) ξ)
    (readings : JointAR.Readings h r O co s n t w ξ)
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
  Reduces O ((eqB2g (P h) N E V/η-bu N T (W h) L₀ J₀-
    η*obsB N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀)/η^2) b₃) :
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

  let x := (P h+2)/η
  let V := η*δ (P h)
  let y := V/η
  let x₀ := leadX N T (W h) R L₀ J₀
  let y₀ := leadY N T (W h) R L₀ J₀
  let U₀ := (x-x₀)/η-alpha N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀
  let Z₀ := (y-y₀)/η-4*((x-x₀)/η)-beta N T (W h) R L₀ J₀ H₀ A₀ C₀ D₀
  let K₁ := force N T (W h) R L₀
  let c₀ := balance η N U₀ Z₀
  let X₀ := leadX n t w ξ l j
  let Y₀ := leadY n t w ξ l j
  let aa := alpha n t w ξ l j i A C D
  let bb := beta n t w ξ l j i A C D+4*aa
  Reduces O ((BR η N R x y-BR 0 N R x₀ y₀)/η) (rB n ξ X₀ Y₀ aa bb) ∧
  Reduces O ((QR η N R x y-QR 0 N R x₀ y₀)/η) (rQ n ξ X₀ Y₀ aa bb) ∧
  U₀∈intrinsic h ∧ Z₀∈intrinsic h ∧ K₁∈intrinsic h ∧
  Reduces O U₀ 0 ∧ Reduces O Z₀ 0 ∧ c₀∈intrinsic h ∧
  Reduces O c₀ ((b₃-rB n ξ X₀ Y₀ aa bb)/16) ∧
  Bx N*U₀+By N*(Z₀+4*U₀)=16*η*c₀ := by
  intro η T S a lam K₀ N α β σ l j i C D R L₀ J₀ H₀ A₀ C₀ D₀ A
  intro x V y x₀ y₀ U₀ Z₀ K₁ c₀ X₀ Y₀ aa bb
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨an,at',aw,ar,al,aj,ai,aa',ac,ad,mn,mt,mw,mr,ml,mj,_⟩ :=
    RealAY.arguments r rows st g hw hu face dq data pole hp hq hn ord readξ
  obtain ⟨_,_,_,_,_,mb,ma,mk,_⟩ :=
    RealAY.actual r rows st g hw hu face dq data pole hp hq hn ord readξ
  obtain ⟨ra,rb⟩ := corrections co hn face.nt an.val at'.val aw.val ar.val al.val aj.val
    ai.val aa'.val ac.val ad.val
  obtain ⟨ru,rv,_,_⟩ := readings
  rw [scale g.ne] at ru rv
  have rx := leadX_read co hn an.val at'.val aw.val ar.val al.val aj.val
  have ry := leadY_read co hn an.val at'.val aw.val ar.val al.val aj.val
  have tx := Wave.make g.tiny g.ne rx ru
  have ty := Wave.make g.tiny g.ne ry rv
  have bR := restB g.ne g.tiny an.val ar.val tx ty
  have qR := restQ g.ne g.tiny an.val ar.val tx ty
  obtain ⟨rU,rZ⟩ := zeroUV ru rv ra rb
  obtain ⟨mx₀,my₀⟩ := inLead mn mt mw mr ml mj
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mp : P h∈intrinsic h :=
    mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ (low (first_coords h).2.2.2))
  have mx : x∈intrinsic h := div_mem (add_mem mp (ofNat_mem _ 2)) g.inside
  have my : y∈intrinsic h := div_mem (mul_mem g.inside (intrinsic_stable h _ mp)) g.inside
  have mα := div_mem (sub_mem mx mx₀) g.inside
  have mβ := div_mem (sub_mem my my₀) g.inside
  have mU : U₀∈intrinsic h := sub_mem mα ma
  have mZ : Z₀∈intrinsic h := sub_mem (sub_mem mβ (mul_mem (ofNat_mem _ 4) mα)) mb
  refine ⟨bR,qR,mU,mZ,mk,rU,rZ,inBalance g.inside mn mU mZ,?_,balance_eq g.ne⟩
  let E := S*T*(z2g h s)⁻¹
  have nz : N≠0 := data.rate.nonzero hn
  have nf : 4*N^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
  have hR : 4*N^2*Ratio h s=First2x.shift h s := mul_div_cancel₀ _ nf
  have eR : Ratio h s=η*R := (mul_div_cancel₀ _ g.ne).symm
  have he : E=4*N+4*N^2*(η*R) := by
    rw [←eR,hR]
    change E=4*N+(E-4*N);ring
  have ex : P h= -2+η*x := by
    unfold x
    rw [mul_div_cancel₀ _ g.ne]; ring
  have ey : V=η*y := (mul_div_cancel₀ _ g.ne).symm
  have eq := link (W:=W h) (L:=L₀) (J:=J₀) (H:=H₀) (A:=A₀) (C:=C₀) (D:=D₀)
    g.ne nz (face.speed.nonzero face.nt) he ex ey
  change c₀=_ at eq
  rw [eq]
  have c16 : Reduces O 16 16 := by simpa using num O 16
  exact (hb₃.sub bR).div c16 (by norm_num)

end QSR.Integration.Ord.AxisField.Lower.ExtraBD
