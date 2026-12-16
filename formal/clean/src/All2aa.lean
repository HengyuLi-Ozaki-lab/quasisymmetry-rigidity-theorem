import Extract2aa
import Eliminate2aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Force2aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

theorem three (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0) :
    let η := (X h)⁻¹
    let P := First2z.P h
    let N := First2x.centre h s
    let E := algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹
    let V := η*δ P
    eqM2g P N E (η*δ N)/η ∈ O ∧ eqQ2g P N E V (η*δ V)/η ∈ O ∧
      eqB2g P N E V/η ∈ O := by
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
  have nb : b≠0 := by rw [bn];exact mul_ne_zero (by norm_num) hn
  have iz : z∈O := Classical.byContradiction (fun bad => nb (pole.mp bad))
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P := by
    dsimp only [η,P,First2z.P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have eid : S*T=z*E := by
    change S*T=z*(S*T*z⁻¹)
    rw [mul_left_comm z (S*T) z⁻¹,mul_inv_cancel₀ (show z≠0 from data.nonzero),mul_one]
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
  obtain ⟨rp,rh,rg⟩ := extract r rows co st g hw hu face data mz iz
  refine eliminate co sq eid (ra.nonzero na) (rs.nonzero ns) (rt.nonzero face.nt)
    data.nonzero (as_member (ra.inv na)) (as_member (rs.inv ns))
    (as_member (rt.inv face.nt)) data.regular ip iq (as_member data.rate) ?_ rp rh rg
  intro a0
  have dm : η*δ E=(2-N)*E := dscale η z P N s hx rfl de
  rw [←derivative η P N E dm]
  apply Weak.diff g _ a0
  have mk : η*δ N∈intrinsic h := mul_mem g.inside (intrinsic_stable h _ mn)
  have four : (4:K)∈intrinsic h := natCast_mem _ 4
  have eight : (8:K)∈intrinsic h := natCast_mem _ 8
  exact sub_mem (add_mem (add_mem (sub_mem (mul_mem four mk) (mul_mem me mp))
    (mul_mem four (pow_mem mn 2))) (mul_mem (mul_mem four mn) mp)) (mul_mem eight mn)

end QSR.Integration.Ord.AxisField.Lower.Force2aa
