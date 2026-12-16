import ActualAO
import LiftAO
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

def Second (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let η := (X h)⁻¹
  let z := centre h s
  let R := Ratio h s
  let T := η*k h^2
  let S := algebraMap ℂ K s
  let J := realInclusion m.a*(realInclusion r.K₀-4*realInclusion m.lam)/S
  let V := η*δ (P h)
  let E := S*T*(z2g h s)⁻¹
  let L := S/T^2
  (eqM2g (P h) z E (η*δ z)/η-mu z T (W h) L)/η∈O ∧
  (eqQ2g (P h) z E V (η*δ V)/η-qu z T)/η∈O ∧
  (eqB2g (P h) z E V/η-bu z T (W h) L J)/η∈O ∧
  (P h+2-px z R-η*ax z T (W h) L J)/η^2∈O ∧
  (V-py z R-η*ay z T (W h) L J)/η^2∈O

theorem second (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (ord : TestAL.FirstOrder h O co s r n t w) (four : FourthAI h r O s) :
    Second h r O s := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  let z := centre h s
  let R := Ratio h s
  let T := η*k h^2
  let S := algebraMap ℂ K s
  let J := realInclusion m.a*(realInclusion r.K₀-4*realInclusion m.lam)/S
  let V := η*δ (P h)
  let E := S*T*(z2g h s)⁻¹
  obtain ⟨hm,hu',hb⟩ := OrderAO.actual r rows st g hw hu face dq data pole hp hq hn ord
  refine ⟨hm.err,hu'.err,hb.err,?_⟩
  obtain ⟨ξ,rr,rd,rx,ry,_⟩ := ord
  have get {x : K} {b : ResidueField O} (a : Reduces O (x/η) b) : Reduces O x 0 := by
    have v := a.mul g.tiny
    rwa [div_mul_cancel₀ _ g.ne,mul_zero] at v
  have nz := data.rate.nonzero hn
  have iz : z2g h s ∈ O := by
    obtain ⟨bn,_,_⟩ := First2x.in_family g data hp hq
    exact Classical.byContradiction (fun bad => mul_ne_zero (by norm_num) hn (bn.symm.trans (pole.mp bad)))
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have val := TestAL.assemble r g (actualAI r g hw face data iz mz) nz four
  have ns : putConstant co s ≠ 0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have rl := (co.specialize s).div (face.speed.pow 2) (pow_ne_zero _ face.nt)
  have rj := co.specialize ((m.a:ℂ)*((r.K₀:ℂ)-4*(m.lam:ℂ))/s)
  have ri := co.specialize ((m.a:ℂ)*(m.lam:ℂ)/s)
  simp only [map_div₀,map_mul,map_sub,map_ofNat] at rj ri
  have e : 4*z^2*R+4*z=E := by
    have nf : 4*z^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
    have dr : 4*z^2*R=First2x.shift h s := mul_div_cancel₀ _ nf
    rw [dr]
    exact sub_add_cancel E (4*z)
  exact OrderAO.lift co g (get rx) (get ry) data.rate (get rr) face.speed hw rl rj ri hn
    (as_member rx) (as_member ry) (as_member rr) (by rw [e];exact hb) val

end QSR.Integration.Ord.AxisField.Lower.OrderAO
