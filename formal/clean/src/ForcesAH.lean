import TraceAH
import SolveAH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem forces (r : Remaining) (rows : FieldRows h r)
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

    let L := putConstant co s/t^2
    let J := putConstant co (m.a:ℂ)*(putConstant co (r.K₀:ℂ)-4*putConstant co (m.lam:ℂ))/putConstant co s
    Reduces O (eqM2g P N E (η*δ N)/η) (mu n t w L) ∧
    Reduces O (eqQ2g P N E V (η*δ V)/η) (qu n t) ∧
    Reduces O (eqB2g P N E V/η) (bu n t w L J) := by
  intro η P N E V L₀ J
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

  obtain ⟨Z,rz,nz,_⟩ := ShiftedAH.transfer g face data pole hp hq hn mz
  obtain ⟨rp,rh,rg⟩ := readTerms r rows st g hw hu face data mz pole hp hq hn rz
  rw [termP_eq _ _ _ _ _ _ _ _ _ _ _ sq eid] at rp
  rw [termH_eq _ _ _ _ _ _ _ _ _ _ _ eid] at rh
  rw [termG_eq _ _ _ _ _ _ _ _ _ _ _ sq eid] at rg
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have six : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have rm := unscale ((rt.mul rs).mul rz) (mul_ne_zero (mul_ne_zero face.nt ns) nz) rp
  have r1 := unscale (((six.mul (ra.pow 2)).mul rt).mul rz)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) face.nt) nz) rh
  have r2 := unscale ((((two.mul rt).mul (ra.pow 2)).mul rs).mul rz)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) face.nt)
      (pow_ne_zero _ na)) ns) nz) rg
  obtain ⟨_,_,_,_,dw,dt⟩ := First2x.coordinates r st g hw hu face dq data pole hp hq hn
  have dn := data.dn
  rw [(in_family g data hp hq).2.1] at dn
  have p0 := face.curvature
  rw [hp] at p0
  have q0 := replace2g g face.dp mp (by rw [one_mul];exact face.curvature)
  rw [one_mul,hq] at q0
  have dμ := motion g.ne de g.inside p0 dn dw dt (lrate dt face.nt s co)
  have rmd : Reduces O (md P N E V (η*δ N) (η*δ (η*δ N))/η) (dm n t w L₀) := by
    have dE : η*δ E=(2-N)*E := dscale η z P N s hx rfl de
    change Reduces O (md P N E (η*δ P) (η*δ N) (η*δ (η*δ N))/η) _
    rw [←derivative η P N E dE]
    apply dmu g _ dμ rm
    have mk : η*δ N∈intrinsic h := mul_mem g.inside (intrinsic_stable h _ mn)
    have four : (4:K)∈intrinsic h := natCast_mem _ 4
    have eight : (8:K)∈intrinsic h := natCast_mem _ 8
    exact sub_mem (add_mem (add_mem (sub_mem (mul_mem four mk) (mul_mem me mp))
      (mul_mem four (pow_mem mn 2))) (mul_mem (mul_mem four mn) mp)) (mul_mem eight mn)
  refine ⟨rm,solve co rm rmd data.rate p0 q0 r1 ?_⟩
  convert r2 using 1
end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
