import SixRowsAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 4200000000
set_option maxRecDepth 195000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
    {s : ℂ} {t p w : ResidueField O}

theorem widthAS (co : ConstantsIn O) (g : Tangent69 h O η)
    (hx : η*X h=1) (de : Reduces O (δ η) (-p))
    (hw : Reduces O (W h) w) (ht : Reduces O (η*k h^2) t) (nt : t≠0)
    (iz : Reduces O (η*z2g h s) 0)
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
    have z := iz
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


variable {σ : ℕ → K} {r : Remaining}
theorem shearCoeffs (a : Physical h s O r σ)
    (g : Tangent69 h O (X h)⁻¹) (nz : z2g h s≠0) :
    let τ := liftJet h s σ
    let η := (X h)⁻¹
    τ 19=δ (W h) ∧ τ 20=η*δ (δ (W h)) ∧ τ 21=η^2*δ (δ (δ (W h))) := by
  intro τ η
  have de : δ η= -P h := by
    dsimp only [η,P];rw [Derivation.leibniz_inv,smul_eq_mul];ring
  obtain ⟨f,j,_⟩ := Force2aa.coordinates η (X h) (z2g h s) (P h)
    (centre h s) nz rfl rfl de
  have eq : σ 11=η^3*δ (δ (X h)) := a.law.ext.qq.trans f.symm
  have eq' : σ 12=η^4*δ (δ (δ (X h))) := a.law.ext.rr.trans j.symm
  have p1 := a.old.x1
  have p2 := a.old.x2
  have p3 := a.old.x3
  rw [x1AG_eval,a.old.at9,a.law.ext.pp,x2g,map_sub] at p1
  rw [x2AG_eval,a.old.at9,eq,x2g,map_sub,map_sub] at p2
  rw [x3AG_eval,a.old.at9,eq',x2g,map_sub,map_sub,map_sub] at p3
  have pt : σ 10=η^2*δ (X h) := a.law.ext.pp
  have ni : η^2≠0 := pow_ne_zero 2 g.ne
  refine ⟨?_,?_,?_⟩
  · change σ 19=δ (W h)
    apply mul_left_cancel₀ ni
    change η^2*δ (X h)-η^2*σ 19=η^2*(δ (X h)-δ (W h)) at p1
    linear_combination -p1
  · change σ 20=η*δ (δ (W h))
    apply mul_left_cancel₀ ni
    change η^3*δ (δ (X h))-η^2*σ 20=η^3*(δ (δ (X h))-δ (δ (W h))) at p2
    linear_combination -p2
  · change σ 21=η^2*δ (δ (δ (W h)))
    apply mul_left_cancel₀ ni
    change η^4*δ (δ (δ (X h)))-η^2*σ 21=η^4*(δ (δ (δ (X h)))-δ (δ (δ (W h)))) at p3
    linear_combination -p3

theorem shearMotion (a : Physical h s O r σ) (g : Tangent69 h O (X h)⁻¹)
    (mz : z2g h s ∈ intrinsic h) :
    let τ := liftJet h s σ
    ∀ j, j<15 → (X h)⁻¹*δ (τ j)=(speed j).eval τ := by
  intro τ j hj
  by_cases eq : j=1
  · subst j
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    have l := a.law
    have A : S*T*τ 9=originA h s := mul_div_cancel₀ _ (mul_ne_zero l.ns l.nt)
    have sid : 2*τ 2*τ 0=S := l.ext.sign
    have pid : τ 1=W h := a.old.w
    have tid : τ 14=T := l.ext.temp
    have obj : η=4*τ 9*τ 13*(S*T) := by
      calc
        _ = originA h s * (z2g h s)⁻¹ := l.az.symm
        _ = _ := by rw [←A];change S*T*τ 9*(z2g h s)⁻¹=4*τ 9*((z2g h s)⁻¹/4)*(S*T);ring
    have s0 : T*δ (τ 1)=S*(1-η*τ 1)+S*T*τ 9-T*(τ 1^2+τ 2*τ 3) := by
      have e : τ 2 * τ 3=q68 h := congrArg₂ (· * ·) a.old.a a.old.b
      have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
      rw [e,A,pid]
      unfold originA z2g x2g y2g S74
      change T*δ (W h)=S*(1-η*W h)+η*(k h^2*(_)-S*(X h-W h))-T*(W h^2+q68 h)
      unfold T
      linear_combination S*hx
    have s1 : η*δ (τ 1) =
        4*S*τ 9*τ 13*(S-τ 14*(τ 2*τ 3+τ 1^2)+S*τ 14*τ 9-
          4*S*(S*τ 14*τ 9)*τ 13*τ 1) := by
      rw [tid,obj]
      rw [obj] at s0
      linear_combination 4*S*τ 9*τ 13*s0
    change η*δ (τ 1)=_
    rw [s1,←sid]
    simp only [speed,if_true,mul_evalHW1j,add_evalHW1j,atom_evalHW1j,powHW1j_eval,lit_evalHW1j,Int.cast_ofNat,Int.cast_neg]
    ring
  · rw [speed,if_neg eq]
    exact (a.motion g mz).drive j hj

end QSR.Integration.Ord.AxisField.Lower.OriginAS
