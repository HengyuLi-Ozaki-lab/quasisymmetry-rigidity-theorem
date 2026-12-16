import InitialAP
import AssembleAP
import Balance2l
import Width2l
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
theorem from_rows {ξ : ResidueField O} (r : Remaining) (rows : FieldRows h r)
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
    Reduces O ((eqM2g (P h) N E (η*δ N)/η-mu N T (W h) (S/T^2))/η)
      (resP n t w ξ l j i (α*β) C D) ∧
    Reduces O ((rawH (P h) N E V (η*δ V) (η*δ N) (η*δ (η*δ N))/η-MixedAK.h0 N T (W h) (S/T^2))/η)
      (resH n t w ξ l j i (α*β) C D) ∧
    Reduces O ((rawG (P h) N E V (η*δ V) (η*δ N) (η*δ (η*δ N))/η-
      b0 N T (W h) (S/T^2) (a*(K₀-4*lam)/S))/η)
      (resG n t w ξ l j i (α*β) C D) := by
  intro η T S a lam K₀
  let σ := putConstant co s
  letI : CharZero (ResidueField O) := co.characteristic
  let z := z2g h s
  let E := algebraMap ℂ K s*(η*k h^2)*z⁻¹
  let N := centre h s
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P h := by
    dsimp only [η,P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have four : Reduces O 4 4 := by simpa using num O 4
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


  obtain ⟨wx,wy,dy,wn,ddn⟩ := RawAP.initial r rows st g hw hu face dq data pole hp hq hn ord readξ
  obtain ⟨ξ',rh',sd,_⟩ := ord
  have ee := rh'.unique readξ
  subst ξ'
  have zr := RawAP.z_wave co g.ne g.tiny data.rate hn rz sd eid
  obtain ⟨_,σ₁,e19,e20,e21,C,e10,e11,e12,es,e15,e16,e17,e18⟩ :=
    prepare2l r co g hx (as_member hw) face.speed face.nt data.sq mz (as_member rz)
  obtain ⟨f,j,zz,gz,iz'⟩ := Force2aa.coordinates η (X h) z (P h) N data.nonzero rfl rfl de
  have dp : Pair74 h O η 1 p (-p*(p+2)) := by
    have d := face.dp
    rw [hq] at d
    rw [show -p*(p+2)=0 by rw [hp];ring]
    exact d
  have dη : Reduces O (δ η) (-p) := by
    rw [de]
    exact face.curvature.neg
  obtain ⟨u1,u2,u3⟩ := width2l (s:=s) co g hx dη hw face.speed face.nt (as_member rz) dp face.dt
  rw [hp,show (-2:ResidueField O)-2= -4 by ring] at u2
  rw [hp,show (-2:ResidueField O)^2-8*(-2)+4=24 by ring] at u3
  have nt := face.speed.nonzero face.nt
  obtain ⟨rh,rg⟩ := MixedAK.base data.rate face.speed hw rl rj
  have res := RawAP.assemble (E:=E) co g.ne data.rate hn wx wy dy wn ddn zr na face.nt ns nz'
    sqS eid (div_mul_cancel₀ _ (rs.nonzero ns)) (div_mul_cancel₀ _ (pow_ne_zero 2 nt))
    (div_mul_cancel₀ _ (rs.nonzero ns))
    (co.specialize (m.a:ℂ)) (co.specialize (m.b:ℂ)) (co.specialize (m.lam:ℂ)) hw face.speed
    (co.specialize (r.K₀:ℂ)) (co.specialize (r.p₂ 0:ℂ)) (co.specialize (r.p₂ 1:ℂ))
    (co.specialize (r.p₂ 2:ℂ)) rs rl rj ri rh rg u1 u2 u3
  have uP := bridgeP2l r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18,f,j,zz,gz,iz',e19,e20,e21] at uP
  have uH := bridgeH2l r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18,f,j,zz,gz,iz',e19,e20,e21] at uH
  have uG := bridgeG2l r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18,f,j,zz,gz,iz',e19,e20,e21] at uG

  exact res uP uH uG

end QSR.Integration.Ord.AxisField.Lower.RawAP
