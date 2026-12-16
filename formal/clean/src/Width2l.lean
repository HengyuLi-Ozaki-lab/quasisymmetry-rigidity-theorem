import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 960000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
    {s : ℂ} {t p w : ResidueField O}

theorem width2l (co : ConstantsIn O) (g : Tangent69 h O η)
    (hx : η*X h=1) (de : Reduces O (δ η) (-p))
    (hw : Reduces O (W h) w) (ht : Reduces O (η*k h^2) t) (nt : t≠0)
    (iz : z2g h s∈O)
    (dp : Pair74 h O η 1 p (-p*(p+2))) (dt : Pair74 h O η 1 t (t*(2-p))) :
    let S := putConstant co s
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    Reduces O (δ (W h)) (S/t-w^2-a*b) ∧
    Reduces O (η*δ (δ (W h))) ((p-2)*S/t) ∧
    Reduces O (η^2*δ (δ (δ (W h)))) ((p^2-8*p+4)*S/t) := by
  intro S a b
  letI : CharZero (ResidueField O) := co.characteristic
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw := lo (first_coords h).2.1
  have m1 := intrinsic_stable h _ mw
  have rs : Reduces O (η*y2g h) S := by
    have z := smulW1f g.tiny iz
    have w1 := smulW1f g.tiny (as_member hw)
    have r := z.add ((co.specialize s).mul ((Reduces.one O).sub w1))
    rw [sub_zero,mul_one,zero_add] at r
    convert r using 1
    unfold z2g x2g
    linear_combination (algebraMap ℂ K s)*hx
  have r1 : Reduces O (δ (W h)) (S/t-w^2-a*b) := by
    have u := ((rs.div ht nt).sub (hw.pow 2)).sub ((co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ)))
    convert u using 1
    have kn : k h≠0 := inc_ne (curvature_nonzero h)
    have ne := g.ne
    unfold y2g S74 q68
    field_simp
    <;> ring
  have dw : Pair74 h O η 1 w 0 :=
    ⟨_,mw,by rw [one_mul];exact hw,by rw [one_mul];exact smulW1f g.tiny (as_member r1)⟩
  have ds : Pair74 h O η 1 (S/t) ((p-2)*S/t) := by
    convert divW1e (Pair74.cst (h:=h) co s) dt nt using 1
    unfold S
    field_simp
    <;> ring
  have u1 := subW1e (subW1e ds (dw.fixed dw)) ((Pair74.cst co (m.a:ℂ)).fixed (Pair74.cst co (m.b:ℂ)))
  rw [sub_zero,sub_zero,←pow_two] at u1
  have r2 := replace2g g u1 m1 (by rw [one_mul];exact r1)
  rw [one_mul] at r2
  have u2 := (subW1e dp (num2g (h:=h) (η:=η) co 2)).times ds
  simp only [Nat.cast_ofNat,sub_zero] at u2
  rw [←mul_div_assoc] at u2
  have r3 := replace2g g u2 (mul_mem g.inside (intrinsic_stable h _ m1))
    (by rw [one_mul];exact r2)
  refine ⟨r1,r2,?_⟩
  convert r3.sub (de.mul r2) using 1
  · rw [one_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  · ring

end QSR.Integration.Ord.AxisField.Lower
