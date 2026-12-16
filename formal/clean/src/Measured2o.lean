import Solve2o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

noncomputable def Measured2o (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (s : ℂ) (p t w : ResidueField O) : Prop :=
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2)
  let A := putConstant co s/t^2
  let C := t*p/(p+2)^2
  ∃ d : ResidueField O, Reduces O (η⁻¹*(β-4*y)) (t+4*A*(p^2-4)-10*w+d*(p+2)) ∧
    Pair74 h O η 1 d 0 ∧ Pair74 h O η 1 C 0 ∧ Block2n m r O co s p t w d ∧ Test2o h r O co s η p t w d

theorem measured2o (r : Remaining)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (bn : b=4*n) (np : p≠ -2) (hn : n=p+2) (hq : q= -p*(p+2))
    (int : Obstruction2n h r O co s p t w) (inp : Response2o h r O co s p t w) : Measured2o h r O co s p t w := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let η := (X h)⁻¹
  let A := putConstant co s/t^2
  have n2 : p+2≠0 := fun q => np (eq_neg_of_add_eq_zero_left q)
  have de : Reduces O (δ η) (-p) := by
    convert face.curvature.neg using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have dp : Pair74 h O η 1 p (-p*(p+2)) := by rw [←hq];exact face.dp
  have dw : Pair74 h O η 1 w 0 := by
    have hx : η*X h=1 := inv_mul_cancel₀ (fun h0=>g.ne (by rw [h0,inv_zero]))
    have nb : b≠0 := by rw [bn,hn];exact mul_ne_zero (by norm_num) n2
    have iz : z2g h s∈O := Classical.byContradiction (fun bad => nb (pole.mp bad))
    have ms := (jet2g g st hw hu face dq s data.sign).zmem
    have u := (prepare2j r co g hx (as_member hw) face.speed face.nt data.sq ms iz).1
    have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    exact ⟨_,lo (first_coords h).2.1,by rw [one_mul];exact hw,
      by rw [one_mul];exact smulW1f g.tiny u⟩
  obtain ⟨X₀,Y₀,B₀,rx,ry,rb,good,force⟩ := inp
  obtain ⟨d,rH,hd,hC,block⟩ := int
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have hH : B₀-4*Y₀=t+4*A*(p^2-4)-10*w+d*(p+2) := by
    refine (rH.unique ?_).symm
    convert rb.sub (four.mul ry) using 1
    ring
  have ns : putConstant co s≠0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  exact ⟨d,rH,hd,hC,block,solve2o co r s g de n2 dp dw hd face.dt face.nt ns data.sq hH good force⟩

end QSR.Integration.Ord.AxisField.Lower
