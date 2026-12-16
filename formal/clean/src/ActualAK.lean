import DataAK
import AssembleAK
import BaseAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH

theorem actual (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (nr : Ratio h s≠0) (sm : Reduces O ((X h)⁻¹/Ratio h s) 0) :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
    let σ := putConstant co s
    let α := putConstant co (m.a:ℂ)
    let β := putConstant co (m.lam:ℂ)
    let κ := putConstant co (r.K₀:ℂ)
    Data h O η (Ratio h s) (centre h s) (P h+2) (η*δ (P h)) T (W h) (S/T^2)
      (a*(K₀-4*lam)/S) n t w (σ/t^2) (α*(κ-4*β)/σ) (α*β/σ) := by
  intro η T S a lam K₀ σ α β κ
  letI : CharZero (ResidueField O) := co.characteristic
  let z := z2g h s
  let E := algebraMap ℂ K s*(η*k h^2)*z⁻¹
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
  have md : d∈intrinsic h := sub_mem me (mul_mem (ofNat_mem _ 4) mn)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have sx : Reduces O (P h+2) 0 := by
    simpa only [hp,neg_add_cancel] using face.curvature.add two
  have sy := replace2g g face.dp mp (by rw [one_mul];exact face.curvature)
  rw [one_mul,hq] at sy
  obtain ⟨_,_,sd,_,dw,dt⟩ := First2x.coordinates r st g hw hu face dq data pole hp hq hn
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P h := by
    dsimp only [η,P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have dE : η*δ E=(2-N)*E := Force2aa.dscale η z (P h) N s hx rfl de
  have he : d+4*N=E := sub_add_cancel _ _
  have dd : η*δ d=(2-N)*(d+4*N)-4*(η*δ N) := by
    rw [he]
    change η*δ (E-4*N)=_
    rw [map_sub,Derivation.leibniz δ (4:K) N,smul_eq_mul,smul_eq_mul,Fast.derivative_numeral δ 4]
    linear_combination dE

  obtain ⟨hm,hq',hb⟩ := forces r rows st g hw hu face dq data pole hp hq hn
  have est := CubicI.from_rows r rows st g hw hu face dq data pole hp hq hn
  have dn := data.dn
  rw [(in_family g data hp hq).2.1,mul_comm (2-n)] at dn
  have dj : Pair74 h O η 1 (putConstant co (m.a:ℂ)*(putConstant co (r.K₀:ℂ)-4*putConstant co (m.lam:ℂ))/putConstant co s) 0 := by
    simpa only [map_div₀,map_mul,map_sub,map_ofNat] using
      (Pair74.cst (h:=h) (η:=η) co ((m.a:ℂ)*((r.K₀:ℂ)-4*(m.lam:ℂ))/s))

  have di : Pair74 h O η 1 (α*β/σ) 0 := by
    simpa only [map_div₀,map_mul] using (Pair74.cst (h:=h) (η:=η) co ((m.a:ℂ)*(m.lam:ℂ)/s))
  have four : Reduces O 4 4 := by simpa using num O 4
  have den := four.mul (data.rate.pow 2)
  have nz : 4*n^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  let R := Ratio h s
  have dr : 4*N^2*R=d := mul_div_cancel₀ _ (den.nonzero nz)
  have rr : Reduces O R 0 := by simpa only [zero_div] using sd.div den nz
  have mr : R∈intrinsic h := div_mem md (mul_mem (ofNat_mem _ 4) (pow_mem mn _))
  have my := mul_mem g.inside (intrinsic_stable h _ mp)
  obtain ⟨ra,rb,_,_⟩ := ShiftedAH.leading r rows st g hw hu face dq data pole hp hq hn
  obtain ⟨wx,wy⟩ := MixedAK.trim nr rr g.ne sm data.rate ra rb
  obtain ⟨wn,wr⟩ := MixedAK.flow (x:=P h+2) (z:=N) (r:=R) (η:=η) co nr rr g.ne sm data.rate hn wx.term sx
    (by rw [dr];exact dd) (M:=mu n t w (σ/t^2)) (by rw [dr,he,add_sub_cancel_right];exact hm)
  rw [add_sub_cancel_right] at wx
  obtain ⟨dy,ddn⟩ := MixedAK.jets g nr rr data.rate mn mr my wy wn wr
  have sqS : S^2 = -4*a^2 := by
    unfold S
    rw [← map_pow,data.sq,map_mul,map_neg,map_ofNat,map_pow];rfl
  have ns : σ≠0 := by
    unfold σ
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have rs := co.specialize s
  have rl := rs.div (face.speed.pow 2) (pow_ne_zero 2 face.nt)
  have rj := ((co.specialize (m.a:ℂ)).mul ((co.specialize (r.K₀:ℂ)).sub
    (four.mul (co.specialize (m.lam:ℂ))))).div rs ns
  have ri := ((co.specialize (m.a:ℂ)).mul (co.specialize (m.lam:ℂ))).div rs ns
  have eid : S*T=z*E := by
    change S*T=z*(S*T*z⁻¹)
    rw [mul_left_comm z (S*T) z⁻¹,mul_inv_cancel₀ (show z≠0 from data.nonzero),mul_one]
  obtain ⟨Z,rz,nz',_⟩ := ShiftedAH.transfer g face data pole hp hq hn mz
  have zr := constZ (z:=N) (r:=R) (Z:=z) nr rr data.rate rz hn (S:=S) (T:=T) (by rw [dr,he];exact eid)
  obtain ⟨idw,σ₁,ce,C,e10,e11,e12,es,e15,e16,e17,e18⟩ :=
    prepare2k r co g hx (as_member hw) face.speed face.nt data.sq mz (as_member rz)
  obtain ⟨f,j,zz,gz,iz'⟩ := Force2aa.coordinates η (X h) z (P h) N data.nonzero rfl rfl de
  have me₀ : T∈intrinsic h := mul_mem g.inside (pow_mem (intrinsic_jets h 0).1 _)
  have mj : a*(K₀-4*lam)/S∈intrinsic h := by
    exact div_mem (mul_mem ((intrinsic h).algebraMap_mem (m.a:ℂ))
      (sub_mem ((intrinsic h).algebraMap_mem (r.K₀:ℂ))
        (mul_mem (ofNat_mem _ 4) ((intrinsic h).algebraMap_mem (m.lam:ℂ))))) ((intrinsic h).algebraMap_mem s)
  have dt' : η*δ T=(2-P h)*T := by
    have nk := inc_ne (curvature_nonzero h)
    have dk : η*δ (k h) = k h := by
      unfold X at hx
      rw [←mul_div_assoc] at hx
      exact (div_eq_one_iff_eq nk).mp hx
    unfold T
    simp only [sq,Derivation.leibniz,smul_eq_mul,de]
    linear_combination 2*η*k h*dk
  have nt := face.speed.nonzero face.nt
  have dl : η*δ (S/T^2)=2*(P h-2)*(S/T^2) := by
    have dS : δ S = 0 := Derivation.map_algebraMap δ _
    have dtt : η*δ (T^2)=2*(2-P h)*T^2 := by
      rw [sq,Derivation.leibniz,smul_eq_mul]
      linear_combination 2*T*dt'
    rw [deriv_div δ _ _ (pow_ne_zero _ nt),dS,zero_mul,zero_sub,←mul_div_assoc]
    rw [show η* -(S*δ (T^2))= -S*(η*δ (T^2)) by ring,dtt]
    have ne2 : T^2≠0 := pow_ne_zero 2 nt
    rw [div_eq_iff (pow_ne_zero _ ne2),sq (T^2)]
    rw [mul_assoc (2*(P h-2)),←mul_assoc (S/T^2),div_mul_cancel₀ _ ne2]
    ring
  have dj' : δ (a*(K₀-4*lam)/S)=0 := by
    unfold a K₀ lam S realInclusion
    simp only [RingHom.comp_apply,div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,map_sub,
      Fast.derivative_numeral δ 4,Derivation.leibniz_inv,Derivation.map_algebraMap,
      zero_mul,mul_zero,sub_zero,add_zero,zero_add]
  obtain ⟨rh,rg⟩ := MixedAK.base data.rate face.speed hw rl rj
  have res := assemble (E:=E) co rr nr g.ne sm data.rate hn wx wy dy wn ddn zr na face.nt ns nz'
    sqS eid (div_mul_cancel₀ _ (rs.nonzero ns)) (div_mul_cancel₀ _ (pow_ne_zero 2 nt))
    (div_mul_cancel₀ _ (rs.nonzero ns))
    (co.specialize (m.a:ℂ)) (co.specialize (m.b:ℂ)) (co.specialize (m.lam:ℂ)) hw face.speed
    (co.specialize (r.K₀:ℂ)) (co.specialize (r.p₂ 0:ℂ)) (co.specialize (r.p₂ 1:ℂ))
    (co.specialize (r.p₂ 2:ℂ)) rs rl rj ri rh rg
  have uP := strongP2k r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C ce
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18,f,j,zz,gz,iz'] at uP
  have uH := strongH2k r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C ce
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18,f,j,zz,gz,iz'] at uH
  have uG := strongG2k r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C ce
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18,f,j,zz,gz,iz'] at uG

  obtain ⟨wm,wh,wg⟩ := res uP uH uG
  refine ⟨rr,ra,rb,mn,mr,add_mem mp (ofNat_mem _ 2),my,me₀,low (first_coords h).2.1,
    div_mem ((intrinsic h).algebraMap_mem s) (pow_mem me₀ 2),mj,?_,wy,wn,wr,
    data.rate,face.speed,hw,rl,rj,idw,?_,?_,?_,?_,dj',?_,?_,?_,?_,dn,dt,dw,lrate dt face.nt s co,dj,di⟩
  · rw [add_sub_cancel_right];exact wx
  · rw [add_sub_cancel_right];exact de
  · rw [map_add,Fast.derivative_numeral δ 2,add_zero]
  · rw [add_sub_cancel_right];exact dt'
  · rw [add_sub_cancel_right];exact dl
  · rw [dr];exact dd
  · rw [dr,he,add_sub_cancel_right];exact wm
  · rw [dr,he,add_sub_cancel_right];exact wh
  · rw [dr,he,add_sub_cancel_right];exact wg
end QSR.Integration.Ord.AxisField.Lower.MixedAK
