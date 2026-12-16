import BasicAY
import ConstsAY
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

noncomputable def Inputs (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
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
  arg O η N n ((2-N)*N) zn ∧
  arg O η T t (4*T) tn ∧
  arg O η (W h) w 0 wn ∧
  arg O η R ξ ((N-2)*R-mu N T (W h) L₀/(4*N^2)) ξn ∧
  arg O η L₀ l (-8*L₀) ln ∧
  arg O η J₀ j 0 0 ∧
  arg O η H₀ i 0 0 ∧
  arg O η A₀ A 0 0 ∧
  arg O η C₀ C 0 cn ∧
  arg O η D₀ D 0 dn ∧
  N∈intrinsic h ∧
  T∈intrinsic h ∧
  (W h)∈intrinsic h ∧
  R∈intrinsic h ∧
  L₀∈intrinsic h ∧
  J₀∈intrinsic h ∧
  H₀∈intrinsic h ∧
  A₀∈intrinsic h ∧
  C₀∈intrinsic h ∧
  D₀∈intrinsic h

theorem arguments {ξ : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w)
    (readξ : Reduces O (Ratio h s/(X h)⁻¹) ξ) :
    Inputs h r O co s n t w ξ := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  let T := η*k h^2
  let S := algebraMap ℂ K s
  let a := realInclusion m.a
  let lam := realInclusion m.lam
  let K₀ := realInclusion r.K₀
  let E := S*T*(z2g h s)⁻¹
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
  let z := z2g h s
  let R := Ratio h s/η
  let ζ := First2x.shift h s/η
  let J₀ := a*(K₀-4*lam)/S
  let L₀ := S/T^2
  let x := (P h+2)/η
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
  have ns : σ≠0 := by
    unfold σ
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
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
  have hW : Reduces O (δ (W h)) (corrW t w l (α*β)) := by
    convert u1 using 1
    dsimp only [corrW,l,σ,α,β]
    rw [show putConstant co s/t^2*t=putConstant co s/t by
      rw [sq,←div_div,div_mul_cancel₀ _ face.nt]]
  have p₀ := face.curvature
  rw [hp] at p₀
  obtain ⟨rP,_,_⟩ := RawAP.from_rows r rows st g hw hu face dq data pole hp hq hn ord readξ
  obtain ⟨ξ',rh,rd,rx,ry,rd'⟩ := ord
  have eq := rh.unique readξ
  subst ξ'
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
  let r₀ := (eqM2g (P h) N E (η*δ N)/η-mu N T (W h) L₀)/η
  let z₁ := (η*δ N-N*(2-N))/η
  have em : eqM2g (P h) N E (η*δ N)/η=mu N T (W h) L₀+η*r₀ := centered g.ne rfl
  have zn : Reduces O z₁ (corrZ n t w ξ l) := by
    dsimp only [z₁]
    rw [centerZ g.ne he em]
    convert (((data.rate.pow 2).mul readξ).mul p₀).add
      (((muVal_read data.rate face.speed hw rl).add (g.tiny.mul rP)).div four (by norm_num)) using 1
    unfold corrZ
    ring
  have sz : η*δ N=N*(2-N)+η*z₁ := centered g.ne rfl
  have dζ := JointAR.dzeta (ζ:=ζ) g.ne de dE rfl em
  have dR := ratio g.ne nz sz dζ eζ
  have qr := moveR_read hn data.rate readξ zn rP co
  change Reduces O (moveR N R z₁ r₀) _ at qr
  rw [←dR] at qr
  obtain ⟨arT,arL⟩ := timeL g.ne face.speed rl rx dt' dl ex
  have arW : arg O η (W h) w 0 (corrW t w l (α*β)) := by
    refine ⟨hw,?_⟩
    unfold Change
    rwa [sub_zero,mul_div_cancel_left₀ _ g.ne]
  obtain ⟨arC,arD,mc,md⟩ := cd co g.ne mw hw hW (m.a:ℂ) (m.b:ℂ) s (m.lam:ℂ)
    (r.p₂ 0:ℂ) (r.p₂ 1:ℂ) (r.p₂ 2:ℂ)
  have mR : R∈intrinsic h := div_mem
    (div_mem (sub_mem me (mul_mem (ofNat_mem _ 4) mn)) (mul_mem (ofNat_mem _ 4) (pow_mem mn 2)))
    g.inside
  have mH := (intrinsic h).algebraMap_mem ((m.a:ℂ)*(m.lam:ℂ)/s)
  have dH := Derivation.map_algebraMap δ ((m.a:ℂ)*(m.lam:ℂ)/s)
  have mA := (intrinsic h).algebraMap_mem ((m.a:ℂ)*(m.b:ℂ))
  have dA := Derivation.map_algebraMap δ ((m.a:ℂ)*(m.b:ℂ))
  have ra := co.specialize ((m.a:ℂ)*(m.b:ℂ))
  simp only [map_mul,map_div₀] at mH dH mA dA ra
  have an : arg O η N n ((2-N)*N) (corrZ n t w ξ l) :=
    ⟨data.rate,by rw [mul_comm (2-N) N];exact zn⟩
  exact ⟨an,arT,arW,⟨readξ,qr⟩,arL,zero rj dj,zero ri dH,zero ra dA,arC,arD,
    mn,me₀,mw,mR,ml,mj,mH,mA,mc,md⟩

end QSR.Integration.Ord.AxisField.Lower.RealAY
