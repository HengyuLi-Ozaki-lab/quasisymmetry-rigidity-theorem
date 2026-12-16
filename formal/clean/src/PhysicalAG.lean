import ArrangeAG
import ReadPAG
import ReadHAG
import ReadGAG
import PivotAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

theorem physical (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n=0) :
    let η := (X h)⁻¹
    let P := First2z.P h
    let N := First2x.centre h s
    let E := algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹
    let V := η*δ P
    Tiny134 O (η*z2g h s) (eqM2g P N E (η*δ N)) ∧
    Tiny134 O (η*z2g h s) (eqQ2g P N E V (η*δ V)) ∧
    Tiny134 O (η*z2g h s) (eqB2g P N E V) := by
  intro η P N E V
  letI : CharZero (ResidueField O) := co.characteristic
  let a := realInclusion m.a
  let S := algebraMap ℂ K s
  let T := η*k h^2
  let z := z2g h s
  have sq : S^2 = -4*a^2 := by
    unfold S
    rw [← map_pow,data.sq,map_mul,map_neg,map_ofNat,map_pow];rfl
  have ns : putConstant co s≠0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize (m.a:ℂ)
  have rs := co.specialize s
  have rt := face.speed
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have bn := (in_family g data hp hq).1
  have hb : b=0 := by rw [bn,hn,mul_zero]
  obtain ⟨i,r1,_,t0⟩ := pole_inverse (pole.mpr hb)
  have sz : Reduces O z⁻¹ 0 := ⟨i,eq_inv_of_mul_eq_one_left r1,t0⟩
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P := by
    dsimp only [η,P,First2z.P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := low (first_coords h).2.2.2
  have mp : P∈intrinsic h :=
    mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ mx)
  have mn : N∈intrinsic h :=
    add_mem mp (mul_mem (mul_mem (inv_mem mz) g.inside) (intrinsic_stable h _ mz))
  have me : E∈intrinsic h :=
    mul_mem (mul_mem ((intrinsic h).algebraMap_mem s) (mul_mem g.inside
      (pow_mem (intrinsic_jets h 0).1 2))) (inv_mem mz)
  have ip := as_member face.curvature
  have iq : V∈O := g.regular P mp ip
  have pp : Reduces O P (-2) := by rw [←hp];exact face.curvature
  have vv : Reduces O V 0 := by
    have u := replace2g g face.dp mp (by rw [one_mul];exact face.curvature)
    rw [one_mul,hq] at u
    exact u
  have nn : Reduces O N 0 := by rw [←hn];exact data.rate
  have vm : V∈intrinsic h := mul_mem g.inside (intrinsic_stable h _ mp)
  have nm : η*δ N∈intrinsic h := mul_mem g.inside (intrinsic_stable h _ mn)
  have step : ∀ (x : K), x ∈ intrinsic h → Reduces O x 0 → Reduces O (η*δ x) 0 := by
    intro x xm xr
    have rr := Rate73.small g xm (show Reduces O ((1:K)*x) 0 from by rw[one_mul];exact xr)
    rw [one_mul] at rr
    exact rr
  have vq := step V vm vv
  have nm0 := step N mn nn
  have nu0 := step _ nm nm0
  obtain ⟨_,σ,C,e10,e11,e12,es,e9,e13,e15,e16,e17,e18⟩ :=
    prepareAG r co g hx (as_member hw) face.speed face.nt data.sq mz data.nonzero data.small sz
  obtain ⟨f,j,zz,gz,iz'⟩ := Force2aa.coordinates η (X h) z P N data.nonzero rfl rfl de
  change σ 11=η^3*δ (δ (X h)) at e11
  change σ 12=η^4*δ (δ (δ (X h))) at e12
  change σ 16=z⁻¹*η*δ z at e16
  change σ 17=z⁻¹*η^2*δ (δ z) at e17
  change σ 18=z⁻¹*η^3*δ (δ (δ z)) at e18
  rw [f] at e11
  rw [j] at e12
  rw [mul_assoc,zz,inv_mul_cancel_left₀ (show z≠0 from data.nonzero)] at e16
  rw [mul_assoc,gz,inv_mul_cancel_left₀ (show z≠0 from data.nonzero)] at e17
  rw [mul_assoc,iz',inv_mul_cancel_left₀ (show z≠0 from data.nonzero)] at e18
  have r10 : Reduces O (σ 10) (-2) := by rw[e10];exact pp
  have r11 : Reduces O (σ 11) 8 := by
    rw [e11]
    convert vv.add ((CubicI.num O 2).mul (pp.pow 2)) using 1 <;> norm_num
  have r12 : Reduces O (σ 12) (-48) := by
    rw [e12]
    convert (vq.add (((CubicI.num O 7).mul pp).mul vv)).add ((CubicI.num O 6).mul (pp.pow 3)) using 1 <;> norm_num
  have r15 : Reduces O (σ 15) 1 := by rw[e15];exact Reduces.one O
  have r16 : Reduces O (σ 16) 2 := by rw [e16];convert nn.sub pp using 1 <;> norm_num
  have r17 : Reduces O (σ 17) 0 := by rw[e17];convert (nm0.sub vv).add (nn.mul (nn.sub pp)) using 1 <;> norm_num
  have r18 : Reduces O (σ 18) 0 := by
    rw[e18]
    convert (((nu0.sub vq).add (nm0.mul (nn.sub pp))).add (nn.mul (nm0.sub vv))).add ((pp.add nn).mul ((nm0.sub vv).add (nn.mul (nn.sub pp)))) using 1 <;> norm_num
  have s2 : Reduces O (σ 2) (putConstant co (m.a:ℂ)) := by rw[C.a];exact ra
  have s14 : Reduces O (σ 14) t := by rw[C.t];exact face.speed
  have rp := bridgeP r rows st g (as_member hw) (as_member hu) (as_member rt) C co e9 data.nonzero data.regular
    (readP s2 s14 r10 r11 r12 r15 r16 r17 r18)
  have rh := bridgeH r rows st g (as_member hw) (as_member hu) (as_member rt) C co e9 data.nonzero data.regular
    (readH s2 s14 r10 r11 r12 r15 r16 r17 r18)
  have rg := bridgeG r rows st g (as_member hw) (as_member hu) (as_member rt) C co e9 data.nonzero data.regular
    (readG s2 s14 r10 r11 r12 r15 r16 r17 r18)
  rw [C.a,C.t,e9,e10,e11,e12,es,e13,e15,e16,e17,e18] at rp rh rg
  refine OriginAG.eliminate co sq (show S*T*z⁻¹=E from rfl) (ra.nonzero na) (rs.nonzero ns) (rt.nonzero face.nt)
    (as_member (ra.inv na)) (as_member (rs.inv ns)) (as_member (rt.inv face.nt))
    ip iq (as_member data.rate) ?_ rp rh rg
  intro a0
  have dm : η*δ E=(2-N)*E := dscale η z P N s hx rfl de
  rw [←Force2aa.derivative η P N E dm]
  apply a0.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
  have mk : η*δ N∈intrinsic h := mul_mem g.inside (intrinsic_stable h _ mn)
  have four : (4:K)∈intrinsic h := natCast_mem _ 4
  have eight : (8:K)∈intrinsic h := natCast_mem _ 8
  exact sub_mem (add_mem (add_mem (sub_mem (mul_mem four mk) (mul_mem me mp))
    (mul_mem four (pow_mem mn 2))) (mul_mem (mul_mem four mn) mp)) (mul_mem eight mn)

end QSR.Integration.Ord.AxisField.Lower.OriginAG
