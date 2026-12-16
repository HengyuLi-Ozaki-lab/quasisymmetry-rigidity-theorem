import Jets2uI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

noncomputable def ChartAI (h : Ready u m) (s : ℂ) : Prop :=
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let S := algebraMap ℂ K s
  let I := x
  let J := y
  let dI := η*δ x
  let dJ := η*δ y
  let ddJ := η*δ (η*δ y)
  let z := z2g h s
  let a := realInclusion m.a
  let b := realInclusion m.b
  let l := realInclusion m.lam
  let w := W h
  let τ := inc (torsion h)
  let f := f2k P I
  let j := j2k P I dI
  let z₁ := z*d2k P J
  let z₂ := z*g2k P I J dJ
  let z₃ := z*i2k P I J dI dJ ddJ
  let A := S*(1-η*w)+η*z
  let w₁ := A/T-w^2-a*b
  let B := S*(P-η^2*w₁)+η*z₁
  let w₂ := (B-2*A)/T-2*η*w*w₁
  let C := S*(f-η^2*w₂)+η*z₂
  let w₃ := (C-4*B+(4-2*P)*A)/T-2*η^2*w₁^2-2*η*w*w₂
  let E := S*(j-η^2*w₃)+η*z₃
  η*X h=1 ∧ η^2*δ (X h)=P ∧ η^3*δ (δ (X h))=f ∧ η^4*δ (δ (δ (X h)))=j ∧
  2*a*(η*τ)=a*l*η-a^2*η^2/T-A ∧
  2*a*(η^2*δ τ)=2*a^2*η^2/T-B ∧
  2*a*(η^3*δ (δ τ))= -a^2*η^2*(4-2*P)/T-C ∧
  2*a*(η^4*δ (δ (δ τ)))= -a^2*η^2*(-8+12*P-2*f)/T-E

theorem chartAI (g : Tangent69 h O (X h)⁻¹) (nz : z2g h s ≠ 0) :
    ChartAI h s := by
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P := by
    unfold P η
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have ex : x=η*δ P-v2k P := rfl
  have ey : y=P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2) := rfl
  obtain ⟨f,j⟩ := actualX2k (u:=X h) rfl de ex
  obtain ⟨z₁,z₂,z₃⟩ := actualZ2k nz de ex ey
  obtain ⟨A,B,C,E⟩ := scalesJ2q h s hx
  obtain ⟨u₁,u₂,u₃,t₀,t₁,t₂,t₃⟩ := scale2q h hx
  rw [A] at u₁ t₀
  rw [z₁,u₁] at B
  conv_rhs at u₂ => rw [B,A,u₁]
  rw [B] at t₁
  rw [z₂,f,u₂] at C
  conv_rhs at u₃ => rw [C,B,A,u₂,u₁]
  rw [C] at t₂
  rw [z₃,j,u₃] at E
  rw [E,f] at t₃
  unfold ChartAI
  dsimp only
  exact ⟨hx,rfl,f,j,t₀,t₁,t₂,t₃⟩

end QSR.Integration.Ord.AxisField.Lower
