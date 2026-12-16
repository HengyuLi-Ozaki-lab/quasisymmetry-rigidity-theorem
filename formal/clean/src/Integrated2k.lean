import Constants2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 210000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

noncomputable def Integrated2k (h : Ready u m) (O : ValuationSubring K)
    (co : ConstantsIn O) (s : ℂ) (p t w : ResidueField O) : Prop :=
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2)
  let A := putConstant co s/t^2
  let C := t*p/(p+2)^2
  ∃ H d : ResidueField O, Reduces O (η⁻¹*(β-4*y)) H ∧
    Pair74 h O η 1 H (-p*H+4*A*(p^3-8*p^2-12*p+16)-10*p*w+2*t) ∧
    H=t+4*A*(p^2-4)-10*w+d*(p+2) ∧
    Pair74 h O η 1 d 0 ∧ Pair74 h O η 1 C 0 ∧
    ((p=0 ∧ C=0) ∨ (p≠0 ∧ C≠0 ∧ Transcendental ℂ p ∧ t=C*(p+2)^2/p))

theorem integrated2k (r : Remaining)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (bn : b=4*n) (np : p≠ -2) (hn : n=p+2) (hq : q= -p*(p+2))
    (sharp : Sharp2k h r O co s p t w) : Integrated2k h O co s p t w := by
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
  obtain ⟨X₀,Y₀,B₀,_,ry,rb,good⟩ := sharp
  let H := B₀-4*Y₀
  have dh : Pair74 h O η 1 H (-p*H+4*A*(p^3-8*p^2-12*p+16)-10*p*w+2*t) := by
    unfold H A
    convert restore2k g de good.d using 1
    ring
  have da := (ratesAJ2k (s:=s) co r face.nt face.dt).1
  obtain ⟨hd,hC⟩ := integrate2k co np dp face.dt dw da dh
  refine ⟨H,(H-t-4*A*(p^2-4)+10*w)/(p+2),?_,dh,?_,hd,hC,?_⟩
  · have u : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
    unfold H
    convert rb.sub (u.mul ry) using 1
    ring
  · rw [div_mul_cancel₀ _ n2]
    unfold A
    ring
  · by_cases z : p=0
    · exact .inl ⟨z,by rw [z,mul_zero,zero_div]⟩
    refine .inr ⟨z,div_ne_zero (mul_ne_zero face.nt z) (pow_ne_zero 2 n2),
      transcendentalW2c co g dp (mul_ne_zero (neg_ne_zero.mpr z) n2),?_⟩
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 n2),mul_div_cancel_right₀ _ z]

end QSR.Integration.Ord.AxisField.Lower
