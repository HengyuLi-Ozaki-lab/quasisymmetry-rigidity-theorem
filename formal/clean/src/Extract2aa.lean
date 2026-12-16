import Weak2aa
import Motion2aa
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

theorem extract (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e)
    (data : Null2g h O co s v t p q Q n b M)
    (mz : z2g h s∈intrinsic h) (iz : z2g h s∈O) :
    let η := (X h)⁻¹
    let a := realInclusion m.a
    let S := algebraMap ℂ K s
    let T := η*k h^2
    let z := z2g h s
    let P := First2z.P h
    let N := First2x.centre h s
    let V := η*δ P
    let U := η*δ N
    Weak O η (termP a T P S z V (η*δ V) N U (η*δ U)) ∧
    Weak O η (termH a T P S z V (η*δ V) N U (η*δ U)) ∧
    Weak O η (termG a T P S z V (η*δ V) N U (η*δ U)) := by
  intro η a S T z P N V U
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P := by
    dsimp only [η,P,First2z.P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  obtain ⟨dw,σ,C,e10,e11,e12,es,e15,e16,e17,e18⟩ :=
    prepare2j r co g hx (as_member hw) face.speed face.nt data.sq mz iz
  obtain ⟨f,j,zz,gz,iz'⟩ := coordinates η (X h) z P N data.nonzero rfl rfl de
  refine ⟨?_,?_,?_⟩
  · have u := bridgeP2j r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
    rw [←forceFormP2j_eval] at u
    have a := Weak.force g.ne C.side u
    rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18] at a
    change Weak O η (firstP2j (realInclusion m.a) 0 0 0 T 0 0 0 0 P (η^3*δ (δ (X h)))
      (η^4*δ (δ (δ (X h)))) S z (η*δ z) (η^2*δ (δ z)) (η^3*δ (δ (δ z)))) at a
    rw [f,j,zz,gz,iz'] at a
    exact a
  · have u := bridgeH2j r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
    rw [←forceFormH2j_eval] at u
    have a := Weak.force g.ne C.side u
    rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18] at a
    change Weak O η (firstH2j (realInclusion m.a) 0 0 0 T 0 0 0 0 P (η^3*δ (δ (X h)))
      (η^4*δ (δ (δ (X h)))) S z (η*δ z) (η^2*δ (δ z)) (η^3*δ (δ (δ z)))) at a
    rw [f,j,zz,gz,iz'] at a
    exact a
  · have u := bridgeG2j r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
    rw [←forceFormG2j_eval] at u
    have a := Weak.force g.ne C.side u
    rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18] at a
    change Weak O η (firstG2j (realInclusion m.a) 0 0 0 T 0 0 0 0 P (η^3*δ (δ (X h)))
      (η^4*δ (δ (δ (X h)))) S z (η*δ z) (η^2*δ (δ z)) (η^3*δ (δ (δ z)))) at a
    rw [f,j,zz,gz,iz'] at a
    exact a
end QSR.Integration.Ord.AxisField.Lower.Force2aa
