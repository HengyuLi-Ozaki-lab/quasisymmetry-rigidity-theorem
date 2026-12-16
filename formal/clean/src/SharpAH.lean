import ForcesAH
import CutAH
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


def Sharp (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O) (s : ℂ)
    (r : Remaining) (n t w : ResidueField O) : Prop :=
  let L := putConstant co s/t^2
  let J := putConstant co (m.a:ℂ)*(putConstant co (r.K₀:ℂ)-4*putConstant co (m.lam:ℂ))/putConstant co s
  Lift O (X h)⁻¹ (centre h s) (First2x.shift h s) (P h+2) ((X h)⁻¹*δ (P h)) n t w L J

theorem leading (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0) : Sharp h O co s r n t w := by
  let η := (X h)⁻¹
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
  have md : d∈intrinsic h := sub_mem me (mul_mem (ofNat_mem _ 4) mn)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have sx : Reduces O (P h+2) 0 := by
    simpa only [hp,neg_add_cancel] using face.curvature.add two
  have sy := replace2g g face.dp mp (by rw [one_mul];exact face.curvature)
  rw [one_mul,hq] at sy
  obtain ⟨_,_,sd,_,dw,dt⟩ := First2x.coordinates r st g hw hu face dq data pole hp hq hn
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P h := by
    dsimp only [η,P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have dE : η*δ E=(2-N)*E := Force2aa.dscale η z (P h) N s hx rfl de
  have he : d+4*N=E := sub_add_cancel _ _
  have dd : η*δ d=(2-N)*(d+4*N)-4*(η*δ N) := by
    rw [he]
    change η*δ (E-4*N)=_
    rw [map_sub,Derivation.leibniz δ (4:K) N,smul_eq_mul,smul_eq_mul,Fast.derivative_numeral δ 4]
    linear_combination dE

  obtain ⟨hm,hq',hb⟩ := forces r rows st g hw hu face dq data pole hp hq hn
  have est := CubicI.from_rows r rows st g hw hu face dq data pole hp hq hn
  have dn := data.dn
  rw [(in_family g data hp hq).2.1,mul_comm (2-n)] at dn
  have dj : Pair74 h O η 1 (putConstant co (m.a:ℂ)*(putConstant co (r.K₀:ℂ)-4*putConstant co (m.lam:ℂ))/putConstant co s) 0 := by
    simpa only [map_div₀,map_mul,map_sub,map_ofNat] using
      (Pair74.cst (h:=h) (η:=η) co ((m.a:ℂ)*((r.K₀:ℂ)-4*(m.lam:ℂ))/s))
  have pe : Pair74 h O η (η⁻¹) 1 2 := by
    refine ⟨η,g.inside,by rw [inv_mul_cancel₀ g.ne];exact Reduces.one O,?_⟩
    rw [inv_mul_cancel₀ g.ne,one_mul,de]
    simpa only [hp,neg_neg] using face.curvature.neg
  refine cut (x:=P h+2) (y:=η*δ (P h)) (d:=d) (z:=N) co g (add_mem mp (ofNat_mem _ 2))
    (mul_mem g.inside (intrinsic_stable h _ mp)) md mn sx sy sd data.rate hn dn ?_ dd dt dw
      (lrate dt face.nt s co) dj pe ?_ ?_ ?_ est
  · rw [map_add,Fast.derivative_numeral δ 2,add_zero]
  · rw [add_sub_cancel_right,he]; exact hm
  · rw [add_sub_cancel_right,he]; exact hq'
  · rw [add_sub_cancel_right,he]; exact hb
end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
