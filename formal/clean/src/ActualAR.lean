import DataAR
import ForceAR
import ConstantsAR
import FromAP
import FinalAQ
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

theorem actual {ξ : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w)
    (full : FourthAI h r O s) (nw : w≠0)
    (readξ : Reduces O (Ratio h s/(X h)⁻¹) ξ) :
    SingleAN.ScalarC h O co s n w t ∧ Readings h r O co s n t w ξ := by
  letI : CharZero (ResidueField O) := co.characteristic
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
  let z := z2g h s
  let R := Ratio h s/η
  let ζ := First2x.shift h s/η
  let J₀ := a*(K₀-4*lam)/S
  let L₀ := S/T^2
  let x := (P h+2)/η
  let y := V/η
  let x₀ := leadX N T (W h) R L₀ J₀
  let y₀ := leadY N T (W h) R L₀ J₀
  let U₁ := (x-x₀)/η
  let V₁ := (y-y₀)/η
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
  obtain ⟨Z,rz,nz',_⟩ := ShiftedAH.transfer g face data pole hp hq hn mz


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
  have dp : Pair74 h O η 1 p (-p*(p+2)) := by
    have d := face.dp
    rw [hq] at d
    rw [show -p*(p+2)=0 by rw [hp];ring]
    exact d
  have dη : Reduces O (δ η) (-p) := by
    rw [de]
    exact face.curvature.neg
  obtain ⟨u1,u2,u3⟩ := width2l (s:=s) co g hx dη hw face.speed face.nt (as_member rz) dp face.dt

  have my := mul_mem g.inside (intrinsic_stable h _ mp)
  have mw := low (first_coords h).2.1
  have ml := div_mem ((intrinsic h).algebraMap_mem s) (pow_mem me₀ 2)
  have mj : J₀∈intrinsic h := by
    have q := (intrinsic h).algebraMap_mem ((m.a:ℂ)*((r.K₀:ℂ)-4*(m.lam:ℂ))/s)
    simp only [map_div₀,map_mul,map_sub,map_ofNat] at q
    exact q
  have dj : δ J₀=0 := by
    have q := Derivation.map_algebraMap δ ((m.a:ℂ)*((r.K₀:ℂ)-4*(m.lam:ℂ))/s)
    simp only [map_div₀,map_mul,map_sub,map_ofNat] at q
    exact q
  have mζ : ζ∈intrinsic h := div_mem (sub_mem me (mul_mem (ofNat_mem _ 4) mn)) g.inside
  have mX : x∈intrinsic h := div_mem (add_mem mp (ofNat_mem _ 2)) g.inside
  have mY : y∈intrinsic h := div_mem my g.inside
  have hW : Reduces O (δ (W h)) (corrW t w l (α*β)) := by
    convert u1 using 1
    dsimp only [corrW,l,σ,α,β]
    rw [show putConstant co s/t^2*t=putConstant co s/t by
      rw [sq,←div_div,div_mul_cancel₀ _ face.nt]]
  have p₀ := face.curvature
  rw [hp] at p₀
  obtain ⟨rP,rH,rG⟩ := RawAP.from_rows r rows st g hw hu face dq data pole hp hq hn ord readξ
  have obs := FourthAQ.fourth r st g hw hu face dq data pole hp hq hn ord full
  obtain ⟨_,_,_,_,pw,pt⟩ := First2x.coordinates r st g hw hu face dq data pole hp hq hn
  obtain ⟨_,mn',_⟩ := First2x.in_family g data hp hq
  have pn := data.dn
  rw [mn'] at pn
  obtain ⟨ξ',rh,rd,rx,ry,rd'⟩ := ord
  have eq := rh.unique readξ
  subst ξ'
  have pζ : Pair74 h O η 1 (4*n^2*ξ) ((2-n)*(4*n^2*ξ)-mu n t w l) :=
    ⟨ζ,mζ,by rw [one_mul];exact rd,by rw [one_mul];exact rd'⟩
  have pr := slopeXi co hn pn pζ
  have pl := ShiftedAH.lrate pt face.nt s co
  obtain ⟨pj,pi,pa,pc,pd⟩ := constants co pw (m.a:ℂ) (m.b:ℂ) s (m.lam:ℂ) (r.K₀:ℂ)
    (r.p₂ 0:ℂ) (r.p₂ 1:ℂ) (r.p₂ 2:ℂ)
  have rpm := rateMoney co hn face.nt pn pt pw pr pl pj pi pa pc pd
  have rpb := rateSlope co hn face.nt pn pt pw pr pl pj pi pa pc pd
  have nz : N≠0 := data.rate.nonzero hn
  have ne : η≠0 := g.ne
  have nf : 4*N^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
  have hR : 4*N^2*Ratio h s=First2x.shift h s := mul_div_cancel₀ _ nf
  have eR : Ratio h s=η*R := (mul_div_cancel₀ _ g.ne).symm
  have eζ : ζ=4*N^2*R := by
    unfold ζ R
    rw [←mul_div_assoc,hR]
  have he : E=4*N+4*N^2*(η*R) := by
    rw [←eR,hR]
    change E=4*N+(E-4*N);ring
  have ex : P h= -2+η*x := by
    unfold x
    rw [mul_div_cancel₀ _ g.ne]; ring
  have ey : V=η*y := (mul_div_cancel₀ _ g.ne).symm
  have ex' : P h+2=η*x := (mul_div_cancel₀ _ g.ne).symm
  have eu : x=x₀+η*U₁ := centered g.ne rfl
  have ev : y=y₀+η*V₁ := centered g.ne rfl
  obtain ⟨ra,md₁,q₁,b₁⟩ := correct co g mp mn me me₀ mw ml p₀ data.rate face.speed hw rl rj
    readξ rx ry hW de dt' dl dE he ex ey rpm rP rH rG
  change Reduces O ((eqB2g (P h) N E V/η-bu N T (W h) L₀ J₀)/η) _ at b₁
  rw [he,ey,ex,cutB (z:=N) (e:=η) (T:=T) (ξ:=R) nz ne eu ev] at b₁
  change Reduces O (comb (P h+2) V N (Ratio h s) T (W h) L₀ J₀ (a*lam/S) η/η^2) _ at obs
  rw [ex',ey,eR,cutC (z:=N) (e:=η) (T:=T) (ξ:=R) nz ne eu ev] at obs
  obtain ⟨ru,rv⟩ := solveBC co hn face.nt g.tiny data.rate face.speed hw rl rj ri readξ rx ry b₁ obs
  have key := forceK co g hn face.nt nw mn me₀ mw ml mj mζ mX mY data.rate face.speed hw rl rj
    readξ rd rx ry hW de dt' dl dj dE he rfl eζ ex ey eu ev rpb rP ra ru rv q₁
  have obs₁ {x y : K} : (x-η*y)/η^2=(x/η-y)/η := by
    rw [sq,← div_div,sub_div, mul_div_cancel_left₀ _ g.ne]
  refine ⟨⟨_,rd,key⟩,?_,?_,md₁,q₁⟩
  · rw [obs₁]; exact ru
  · rw [obs₁]; exact rv

end QSR.Integration.Ord.AxisField.Lower.JointAR
