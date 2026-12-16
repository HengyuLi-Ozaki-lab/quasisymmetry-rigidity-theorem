import JetsAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAP
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK
theorem initial {ξ : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w)
    (readξ : Reduces O (Ratio h s/(X h)⁻¹) ξ) :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
    let E := S*T*(z2g h s)⁻¹
    let N := centre h s
    let V := η*δ (P h)

    let L := putConstant co s/t^2
    let J := putConstant co (m.a:ℂ)*(putConstant co (r.K₀:ℂ)-4*putConstant co (m.lam:ℂ))/putConstant co s
    let X := ax n t w L J-6*n*ξ
    let Y := ay n t w L J-12*n*ξ
    Wave O η (P h) (-2) (-2) X ∧
    Wave O η V 0 0 Y ∧
    Wave O η (η*δ V) 0 0 (qxAP n t X Y) ∧
    Wave O η (η*δ N) (N*(2-N)) (n*(2-n)) (mxAP n t w L ξ) ∧
    Wave O η (η*δ (η*δ N)) ((2-2*N)*(N*(2-N))) ((2-2*n)*(n*(2-n))) (uxAP n t w L ξ) := by
  intro η T S a lam K₀ E N₀ V L₀ J₀ X₀ Y₀
  let σ := putConstant co s
  letI : CharZero (ResidueField O) := co.characteristic
  let z := z2g h s
  let N := centre h s
  let d := shift h s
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
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P h := by
    dsimp only [η,P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have dE : η*δ E=(2-N)*E := Force2aa.dscale η z (P h) N s hx rfl de

  have four : Reduces O 4 4 := by simpa using num O 4

  obtain ⟨ξ',rh,sd,sx,sy,_⟩ := ord
  have ee := rh.unique readξ
  subst ξ'
  have two : Reduces O 2 2 := by simpa using num O 2
  have wx : Wave O η (P h) (-2) (-2) X₀ :=
    Wave.make g.tiny g.ne two.neg (by rw [sub_neg_eq_add];exact sx)
  have wy : Wave O η V 0 0 Y₀ :=
    Wave.make g.tiny g.ne (Reduces.zero O) (by rw [sub_zero];exact sy)
  have re : Wave O η E (4*N) (4*n) (4*n^2*ξ) :=
    Wave.make g.tiny g.ne (four.mul data.rate) sd
  obtain ⟨hm,hQ,_⟩ := forces r rows st g hw hu face dq data pole hp hq hn
  obtain ⟨_,_,_,_,dw,dt⟩ := First2x.coordinates r st g hw hu face dq data pole hp hq hn
  have dn := data.dn
  rw [(in_family g data hp hq).2.1] at dn
  have dμ := ShiftedAH.motion g.ne de g.inside wx.term dn dw dt (lrate dt face.nt s co)
  have rmd : Reduces O (md (P h) N E (η*δ (P h)) (η*δ N) (η*δ (η*δ N))/η) (dm n t w L₀) := by
    rw [←Force2aa.derivative η (P h) N E dE]
    apply ShiftedAH.dmu g _ dμ hm
    have mk : η*δ N∈intrinsic h := mul_mem g.inside (intrinsic_stable h _ mn)
    have four : (4:K)∈intrinsic h := natCast_mem _ 4
    have eight : (8:K)∈intrinsic h := natCast_mem _ 8
    exact sub_mem (add_mem (add_mem (sub_mem (mul_mem four mk) (mul_mem me mp))
      (mul_mem four (pow_mem mn 2))) (mul_mem (mul_mem four mn) mp)) (mul_mem eight mn)
  obtain ⟨wn,ddn,dy⟩ := RawAP.jets co g.ne g.tiny data.rate wx wy re hm hQ rmd
  exact ⟨wx,wy,dy,wn,ddn⟩

end QSR.Integration.Ord.AxisField.Lower.RawAP
