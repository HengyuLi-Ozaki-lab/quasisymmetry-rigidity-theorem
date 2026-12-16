import PhysAO
import SolveAO
import InitAO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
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
theorem actual (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w) :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
    let E := S*T*(z2g h s)⁻¹
    let N := centre h s
    let V := η*δ (P h)
    Near O η (eqM2g (P h) N E (η*δ N)/η) (mu N T (W h) (S/T^2)) ∧
    Near O η (eqQ2g (P h) N E V (η*δ V)/η) (qu N T) ∧
    Near O η (eqB2g (P h) N E V/η) (bu N T (W h) (S/T^2) (a*(K₀-4*lam)/S)) := by
  intro η T S a lam K₀
  let σ := putConstant co s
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
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P h := by
    dsimp only [η,P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have dE : η*δ E=(2-N)*E := Force2aa.dscale η z (P h) N s hx rfl de

  have four : Reduces O 4 4 := by simpa using num O 4
  have my := mul_mem g.inside (intrinsic_stable h _ mp)
  obtain ⟨_,_,sd,sx,sy,_⟩ := ord
  have wx : Near O η (P h) (-2) := by
    apply Near.ofErr g (O.toSubring.neg_mem (show (2:K)∈O by simpa using (Near.nat O η 2).base))
    rw [sub_neg_eq_add]
    exact as_member sx
  have wy := Near.zeroOf g (as_member sy)
  obtain ⟨hm,_,_⟩ := forces r rows st g hw hu face dq data pole hp hq hn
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

  obtain ⟨wn,ddn,dy,zr⟩ := initial co g hn data.rate mn my wx wy (as_member sd) (as_member hm) eid (as_member rz)
  obtain ⟨idw,σ₁,ce,C,e10,e11,e12,es,e15,e16,e17,e18⟩ :=
    prepare2k r co g hx (as_member hw) face.speed face.nt data.sq mz (as_member rz)
  obtain ⟨f,j,zz,gz,iz'⟩ := Force2aa.coordinates η (X h) z (P h) N data.nonzero rfl rfl de
  have me₀ : T∈intrinsic h := mul_mem g.inside (pow_mem (intrinsic_jets h 0).1 _)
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
  obtain ⟨rh,rg⟩ := MixedAK.base data.rate face.speed hw rl rj
  have res := OrderAO.assemble (E:=E) co g data.rate hn wx wy dy wn ddn zr rz na face.nt ns nz'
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

  have ml := div_mem ((intrinsic h).algebraMap_mem s) (pow_mem me₀ 2)
  have hd := OrderAO.dmu g wx wn wm mp mn me me₀ (low (first_coords h).2.1) ml
    (as_member data.rate) (as_member face.speed) (as_member hw) (as_member rl) de dE rfl dt' dl idw
  exact ⟨wm,OrderAO.solve co (as_member data.rate) wx wy wm hd wh wg⟩

end QSR.Integration.Ord.AxisField.Lower.OrderAO
