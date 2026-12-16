import WidthAU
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

theorem physical_width {X₀ Y₀ Zr : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (wx : Wave O (X h)⁻¹ (P h) (-2) (-2) X₀)
    (wy : Wave O (X h)⁻¹ ((X h)⁻¹*δ (P h)) 0 0 Y₀)
    (rz : Reduces O (z2g h s) Zr)
    (ez : putConstant co s*t=4*n*Zr) :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let W := W h
    let σ := putConstant co s
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    Wave O η (δ W) (S/T-W^2-realInclusion m.a*realInclusion m.b) (σ/t-w^2-a*b) ((Zr-σ*w)/t) ∧
    Wave O η (η*δ (δ W)) (-4*S/T) (-4*σ/t) (X₀*σ/t+σ/4+2*w*(w^2+a*b)) ∧
    Wave O η (η^2*δ (δ (δ W))) (24*S/T) (24*σ/t) ((Y₀-14*X₀)*σ/t) := by
  intro η T S
  let z := z2g h s
  let N := centre h s
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := low (first_coords h).2.2.2
  have mp : P h∈intrinsic h :=
    mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ mx)
  have mn : N∈intrinsic h :=
    add_mem mp (mul_mem (mul_mem (inv_mem mz) g.inside) (intrinsic_stable h _ mz))
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P h := by
    dsimp only [η,P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have me₀ : T∈intrinsic h := mul_mem g.inside (pow_mem (intrinsic_jets h 0).1 _)
  have dt' : η*δ T=(2-P h)*T := by
    have nk := inc_ne (curvature_nonzero h)
    have dk : η*δ (k h) = k h := by
      unfold X at hx
      rw [←mul_div_assoc] at hx
      exact (div_eq_one_iff_eq nk).mp hx
    unfold T
    simp only [sq,Derivation.leibniz,smul_eq_mul,de]
    linear_combination 2*η*k h*dk

  obtain ⟨_,_,zz,_⟩ := Force2aa.coordinates η (X h) z (P h) N data.nonzero rfl rfl de
  have ew : T*(δ (W h)+W h^2+q68 h)=S+η*(z-S*W h) := by
    dsimp only [T,z,z2g,y2g,x2g,S74,S]
    linear_combination (algebraMap ℂ K s)*hx
  have ds : δ (q68 h)=0 := by
    unfold q68
    rw [Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap,smul_zero,smul_zero,zero_add]
  obtain ⟨_,_,_,_,dw,_⟩ := First2x.coordinates r st g hw hu face dq data pole hp hq hn
  exact width (s:=s) co g de dt' zz ds ew wx wy
    ((co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))) hw rz data.rate face.speed face.nt ez
    mp (low (first_coords h).2.1) me₀ mz mn dw ((Pair74.cst co _).fixed (Pair74.cst co _))

end QSR.Integration.Ord.AxisField.Lower.RawAU
