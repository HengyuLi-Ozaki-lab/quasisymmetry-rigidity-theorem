import AssembleAU
import PhysicalAU
import FromAP
import BridgePAT
import BridgeHAT
import BridgeGAT
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAU
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK RawAP

theorem from_rows {ξ aa bb md₂ q₂ : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w)
    (readξ : Reduces O (Ratio h s/(X h)⁻¹) ξ)

    (daa : Reduces O ((P h+2-(X h)⁻¹*(
      ax (centre h s) ((X h)⁻¹*k h^2) (W h) (algebraMap ℂ K s/((X h)⁻¹*k h^2)^2)
        (realInclusion m.a*(realInclusion r.K₀-4*realInclusion m.lam)/algebraMap ℂ K s)
       -6*centre h s*(Ratio h s/(X h)⁻¹)))/((X h)⁻¹)^2) aa)
    (dbb : Reduces O (((X h)⁻¹*δ (P h)-(X h)⁻¹*(
      ay (centre h s) ((X h)⁻¹*k h^2) (W h) (algebraMap ℂ K s/((X h)⁻¹*k h^2)^2)
        (realInclusion m.a*(realInclusion r.K₀-4*realInclusion m.lam)/algebraMap ℂ K s)
       -12*centre h s*(Ratio h s/(X h)⁻¹)))/((X h)⁻¹)^2) bb)
    (dmd :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let E := S*T*(z2g h s)⁻¹
    let N := centre h s
    let V := η*δ (P h)

    Reduces O ((md (P h) N E V (η*δ N) (η*δ (η*δ N))/η-dm N T (W h) (S/T^2))/η) md₂)
    (dqq :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let E := S*T*(z2g h s)⁻¹
    let N := centre h s
    let V := η*δ (P h)

    Reduces O ((eqQ2g (P h) N E V (η*δ V)/η-qu N T)/η) q₂) :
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
    let b₀ := realInclusion m.b
    let c₀ := constC a b₀ lam (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    let d₀ := constD a b₀ S lam (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (W h)
    Reduces O ((eqM2g (P h) N E (η*δ N)/η-mu N T (W h) (S/T^2)-
      η*RawAP.resP N T (W h) (Ratio h s/η) (S/T^2) (a*(K₀-4*lam)/S) (a*lam/S) (a*b₀) c₀ d₀)/η^2)
      (RawAU.resP α β (putConstant co (m.lam:ℂ)) w t (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) σ
        (putConstant co (r.m₂ 0:ℂ)) (putConstant co (r.m₂ 1:ℂ)) (putConstant co (r.m₂ 2:ℂ))
        (putConstant co (r.f₃ 0:ℂ)) (putConstant co (r.f₃ 1:ℂ)) (putConstant co (r.f₃ 2:ℂ)) (putConstant co (r.f₃ 3:ℂ)) (putConstant co (r.n₂:ℂ))
        n ξ l j i (α*β) C D aa bb md₂ q₂) ∧
    Reduces O ((MixedAK.rawH (P h) N E V (η*δ V) (η*δ N) (η*δ (η*δ N))/η-MixedAK.h0 N T (W h) (S/T^2)-
      η*RawAP.resH N T (W h) (Ratio h s/η) (S/T^2) (a*(K₀-4*lam)/S) (a*lam/S) (a*b₀) c₀ d₀)/η^2)
      (RawAU.resH α β (putConstant co (m.lam:ℂ)) w t (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) σ
        (putConstant co (r.m₂ 0:ℂ)) (putConstant co (r.m₂ 1:ℂ)) (putConstant co (r.m₂ 2:ℂ))
        (putConstant co (r.f₃ 0:ℂ)) (putConstant co (r.f₃ 1:ℂ)) (putConstant co (r.f₃ 2:ℂ)) (putConstant co (r.f₃ 3:ℂ)) (putConstant co (r.n₂:ℂ))
        n ξ l j i (α*β) C D aa bb md₂ q₂) ∧
    Reduces O ((MixedAK.rawG (P h) N E V (η*δ V) (η*δ N) (η*δ (η*δ N))/η-MixedAK.b0 N T (W h) (S/T^2) (a*(K₀-4*lam)/S)-
      η*RawAP.resG N T (W h) (Ratio h s/η) (S/T^2) (a*(K₀-4*lam)/S) (a*lam/S) (a*b₀) c₀ d₀)/η^2)
      (RawAU.resG α β (putConstant co (m.lam:ℂ)) w t (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) σ
        (putConstant co (r.m₂ 0:ℂ)) (putConstant co (r.m₂ 1:ℂ)) (putConstant co (r.m₂ 2:ℂ))
        (putConstant co (r.f₃ 0:ℂ)) (putConstant co (r.f₃ 1:ℂ)) (putConstant co (r.f₃ 2:ℂ)) (putConstant co (r.f₃ 3:ℂ)) (putConstant co (r.n₂:ℂ))
        n ξ l j i (α*β) C D aa bb md₂ q₂) := by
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
  obtain ⟨Z,rz,nz',ez,rf,rj₁,rz₁,rz₂,rz₃⟩ := ShiftedAH.transfer g face data pole hp hq hn mz


  obtain ⟨wx,wy,dy,wn,ddn⟩ := RawAP.initial r rows st g hw hu face dq data pole hp hq hn ord readξ
  have ord_copy := ord
  obtain ⟨ξ',rh',sd,_⟩ := ord
  have ee := rh'.unique readξ
  subst ξ'
  have zr := RawAP.z_wave co g.ne g.tiny data.rate hn rz sd eid
  obtain ⟨_,σ₁,e19,e20,e21,C,e10,e11,e12,es,e15,e16,e17,e18⟩ :=
    prepare2l r co g hx (as_member hw) face.speed face.nt data.sq mz (as_member rz)
  obtain ⟨f,j,zz,gz,iz'⟩ := Force2aa.coordinates η (X h) z (P h) N data.nonzero rfl rfl de

  obtain ⟨u1,u2,u3⟩ := RawAU.physical_width r rows st g hw hu face dq data pole hp hq hn wx wy rz ez
  have ratio : E=4*N+η*(4*N^2*(Ratio h s/η)) := by
    have nz : N≠0 := data.rate.nonzero hn
    have ne : η≠0 := g.ne
    change E=4*N+η*(4*N^2*((E-4*N)/(4*N^2)/η))
    field_simp
    ring
  obtain ⟨rrP,rrH,rrG⟩ := RawAP.from_rows r rows st g hw hu face dq data pole hp hq hn ord_copy readξ
  have nt := face.speed.nonzero face.nt
  obtain ⟨rh,rg⟩ := MixedAK.base data.rate face.speed hw rl rj
  have r_2 : Reduces O (σ₁ 2) (putConstant co (m.a:ℂ)) := by rw [C.a];exact co.specialize _
  have r_3 : Reduces O (σ₁ 3) (putConstant co (m.b:ℂ)) := by rw [C.b];exact co.specialize _
  have r_4 : Reduces O (σ₁ 4) (putConstant co (m.lam:ℂ)) := by rw [C.lam];exact co.specialize _
  have r_5 : Reduces O (σ₁ 5) (putConstant co (r.K₀:ℂ)) := by rw [C.c5];exact co.specialize _
  have r_6 : Reduces O (σ₁ 6) (putConstant co (r.p₂ 0:ℂ)) := by rw [C.c6];exact co.specialize _
  have r_7 : Reduces O (σ₁ 7) (putConstant co (r.p₂ 1:ℂ)) := by rw [C.c7];exact co.specialize _
  have r_8 : Reduces O (σ₁ 8) (putConstant co (r.p₂ 2:ℂ)) := by rw [C.c8];exact co.specialize _
  have r_1 : Reduces O (σ₁ 1) w := by rw [C.w];exact hw
  have r_14 : Reduces O (σ₁ 14) t := by rw [C.t];exact face.speed
  have r_10 : Reduces O (σ₁ 10) (-2) := by rw [e10];exact wx.term
  have r_11 : Reduces O (σ₁ 11) 8 := by rw [e11];exact rf
  have r_12 : Reduces O (σ₁ 12) (-48) := by rw [e12];exact rj₁
  have r_s : Reduces O (signForm2j.eval σ₁) σ := by rw [es];exact co.specialize _
  have r_15 : Reduces O (σ₁ 15) Z := by rw [e15];exact rz
  have r_16 : Reduces O (σ₁ 16) (Z*(n+2)) := by rw [e16];exact rz₁
  have r_17 : Reduces O (σ₁ 17) (4*n*Z) := by rw [e17];exact rz₂
  have r_18 : Reduces O (σ₁ 18) 0 := by rw [e18];exact rz₃
  have r_19 : Reduces O (σ₁ 19) (σ/t-w^2-(putConstant co (m.a:ℂ))*(putConstant co (m.b:ℂ))) := by rw [e19];exact u1.term
  have r_20 : Reduces O (σ₁ 20) (-4*σ/t) := by rw [e20];exact u2.term
  have r_21 : Reduces O (σ₁ 21) (24*σ/t) := by rw [e21];exact u3.term
  have uP := FourthAT.residueP r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
    r_2 r_3 r_4 r_1 r_14 r_5 r_6 r_7 r_8 r_10 r_11 r_12 r_s r_15 r_16 r_17 r_18 r_19 r_20 r_21 face.nt
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18,f,j,zz,gz,iz',e19,e20,e21] at uP
  have uH := FourthAT.residueH r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
    r_2 r_3 r_4 r_1 r_14 r_5 r_6 r_7 r_8 r_10 r_11 r_12 r_s r_15 r_16 r_17 r_18 r_19 r_20 r_21 face.nt
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18,f,j,zz,gz,iz',e19,e20,e21] at uH
  have uG := FourthAT.residueG r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
    r_2 r_3 r_4 r_1 r_14 r_5 r_6 r_7 r_8 r_10 r_11 r_12 r_s r_15 r_16 r_17 r_18 r_19 r_20 r_21 face.nt
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18,f,j,zz,gz,iz',e19,e20,e21] at uG
  exact RawAU.assemble (E:=E) co g.ne data.rate hn g.tiny readξ ratio wx wy dy wn ddn zr
    daa dbb dmd dqq na face.nt ns nz'
    sqS eid (div_mul_cancel₀ _ (rs.nonzero ns)) (div_mul_cancel₀ _ (pow_ne_zero 2 nt))
    (div_mul_cancel₀ _ (rs.nonzero ns))
    (co.specialize (m.a:ℂ)) (co.specialize (m.b:ℂ)) (co.specialize (m.lam:ℂ)) hw face.speed
    (co.specialize (r.K₀:ℂ)) (co.specialize (r.p₂ 0:ℂ)) (co.specialize (r.p₂ 1:ℂ))
    (co.specialize (r.p₂ 2:ℂ)) rs rl rj ri rh rg u1 u2 u3 rrP rrH rrG uP uH uG

end QSR.Integration.Ord.AxisField.Lower.RawAU
