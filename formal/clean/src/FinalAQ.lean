import PhysicalAQ
import ChangeAQ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAQ
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]


theorem fourth (r : Remaining)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w) (four : FourthAI h r O s) :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
    let α := putConstant co (m.a:ℂ)
    let β := putConstant co (m.b:ℂ)
    let l := putConstant co (m.lam:ℂ)
    let κ := putConstant co (r.K₀:ℂ)
    let p₆ := putConstant co (r.p₂ 0:ℂ)
    let p₇ := putConstant co (r.p₂ 1:ℂ)
    let p₈ := putConstant co (r.p₂ 2:ℂ)
    let s₀ := putConstant co s
    Reduces O (TestAL.comb (P h+2) (η*δ (P h)) (centre h s) (Ratio h s)
      T (W h) (S/T^2) (a*(K₀-4*lam)/S) (a*lam/S) η/η^2)
      (f n t w (s₀/t^2) (α*(κ-4*l)/s₀) (α*l/s₀) (α*β)
        (constC α β l p₆ p₇ p₈ w) (constD α β s₀ l p₆ p₇ p₈ w)) := by
  intro η T S a lam K₀ α β l κ p₆ p₇ p₈ s₀
  letI : CharZero (ResidueField O) := co.characteristic
  let z := centre h s
  let Z := z2g h s
  let V := 4*z+4*z^2*Ratio h s
  let σ := table (nuAI h r s)
  have nz : z≠0 := data.rate.nonzero hn
  obtain ⟨bn,_,_⟩ := First2x.in_family g data hp hq
  have iz : z2g h s ∈ O :=
    Classical.byContradiction (fun bad => mul_ne_zero (by norm_num) hn (bn.symm.trans (pole.mp bad)))
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have ve := actualAI r g hw face data iz mz
  have ev : Env O σ := env ve
  have ev0 : V=S*T*Z⁻¹ := by
    change 4*z+4*z^2*((S*T*Z⁻¹-4*z)/(4*z^2))=S*T*Z⁻¹
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ nz)),add_sub_cancel]
  have eq : 2*σ 2*σ 0 = V*σ 4 := by
    rw [ev0]
    change 2*(S/2)*T = S*T*Z⁻¹*Z
    rw [mul_assoc _ Z⁻¹ Z,inv_mul_cancel₀ (show Z ≠ 0 from ve.nz)]
    ring
  have yy : σ 5-(σ 11-2)*σ 11 = η*δ (P h) := by
    change η*δ (P h)-(-(P h)*(P h+2))-(P h+2-2)*(P h+2)=_
    ring
  have zz : σ 6 + σ 11 = z := by
    change z-(P h+2)+(P h+2)=z
    ring
  have ll : 2*σ 2= S := by change 2*(S/2)=S;ring
  have jj : σ 1*(σ 14-4*σ 13)/2=a*(K₀-4*lam)/S := by
    change a/(S/2)*(K₀-4*lam)/2=_
    ring
  have ii : σ 1*σ 13/2=a*lam/S := by
    change a/(S/2)*lam/2=_
    ring
  have aa : σ 1*σ 2=a := div_mul_cancel₀ _ ve.na

  obtain ⟨_,_,_,rx,ry,_⟩ := ord
  have get {x : K} {b : ResidueField O} (a : Reduces O (x/η) b) : Reduces O x 0 := by
    have v := a.mul g.tiny
    rwa [div_mul_cancel₀ _ g.ne,mul_zero] at v
  have z11 : Reduces O (σ 11) 0 := get rx
  have z5 : Reduces O (σ 5) 0 := by
    have d := smulW1f z11 (O.toSubring.sub_mem (ev.integral 11) (ofNat_mem O.toSubring 2))
    rw [mul_comm] at d
    have j := (get ry).add d
    rwa [←yy,sub_add_cancel,zero_add] at j
  have z6 : Reduces O (σ 6) n := by
    have j : Reduces O (z-σ 11) (n-0) := data.rate.sub z11
    rwa [←zz,add_sub_cancel_right,sub_zero] at j
  have zV : Reduces O V (4*n) := by rw [ev0,←bn]; exact data.factor
  have base : Reduces O (4*σ 6*σ 4 - 2*σ 2*σ 0) 0 := by
    have j := ((show Reduces O 4 4 by simpa using num O 4).mul z6).sub zV
    rw [sub_self] at j
    rw [eq,←sub_mul]
    exact smulW1f j (ev.integral _)
  obtain ⟨a',b',c',_,_,_,ca,cb,cc,ip⟩ := four
  have mm := extract ev g.ne g.tiny eq ve.nz ve.iz ca cb cc z5 z11 base ip
  dsimp only at mm
  rw [actual_spec ev aa ll,yy,zz,ll,jj,ii] at mm

  have ns : putConstant co s ≠ 0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have rl := (co.specialize s).div (face.speed.pow 2) (pow_ne_zero _ face.nt)
  have rj := co.specialize ((m.a:ℂ)*((r.K₀:ℂ)-4*(m.lam:ℂ))/s)
  have ri := co.specialize ((m.a:ℂ)*(m.lam:ℂ)/s)
  simp only [map_div₀,map_mul,map_sub,map_ofNat] at rj ri
  have ra := co.specialize (m.a:ℂ)
  have rb := co.specialize (m.b:ℂ)
  have rm := co.specialize (m.lam:ℂ)
  have r6 := co.specialize (r.p₂ 0:ℂ)
  have r7 := co.specialize (r.p₂ 1:ℂ)
  have r8 := co.specialize (r.p₂ 2:ℂ)
  have rc := constCRead ra rb rm r6 r7 r8 hw na
  have rd := constDRead ra rb (co.specialize s) rm r6 r7 r8 hw na
  have ff := fRead z6 face.speed hw rl rj ri (ra.mul rb) rc rd face.nt
  have finish {x y : K} {c : ResidueField O}
      (d : Reduces O (x-y) 0) (e : Reduces O y c) : Reduces O x c := by
    have last := d.add e
    rwa [sub_add_cancel,zero_add] at last
  exact finish mm ff

end QSR.Integration.Ord.AxisField.Lower.FourthAQ
