import Pull2aa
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


theorem row (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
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
    Reduces O (4*T*z^2*forcing h s +
      coefficientP2j a 0 0 (W h) T 0 0 0 0 (P h) (η^3*δ (δ (X h))) 0 S z
        (η*δ z) (η^2*δ (δ z)) 0) 0 := by
  intro η a S T z
  letI : CharZero (ResidueField O) := co.characteristic
  have sq : S^2 = -4*a^2 := by
    unfold S
    rw [← map_pow,data.sq,map_mul,map_neg,map_ofNat,map_pow];rfl
  have ns : putConstant co s≠0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  obtain ⟨dw,σ,C,e10,e11,e12,es,e15,e16,e17,e18⟩ :=
    prepare2j r co g hx (as_member hw) face.speed face.nt data.sq mz iz
  have u := bridgeP2j r rows co st g (as_member hw) (as_member hu) (as_member face.speed) C
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,e11,e12,es,e15,e16,e17,e18] at u
  unfold Tiny134 at u
  rw [add_div,mul_div_cancel_left₀ _ g.ne] at u
  change Reduces O (firstP2j a 0 0 0 T 0 0 0 0 (P h) (η^3*δ (δ (X h))) 0 S z
        (η*δ z) (η^2*δ (δ z)) 0 / η +
      coefficientP2j a 0 0 (W h) T 0 0 0 0 (P h) (η^3*δ (δ (X h))) 0 S z
        (η*δ z) (η^2*δ (δ z)) 0) 0 at u
  have pull : firstP2j a 0 0 0 T 0 0 0 0 (P h) (η^3*δ (δ (X h))) 0 S z
        (η*δ z) (η^2*δ (δ z)) 0 / η = 4*T*z^2*forcing h s := by
    rw [calculate a S T (P h) _ z _ _ η sq data.nonzero g.ne ((co.specialize s).nonzero ns)]
    unfold forcing
    rw [center_change]
    simp only [First2x.shift,First2x.centre,First2x.amp, P,T,S,z,η,mul_assoc]
  rw [pull] at u
  exact u

end QSR.Integration.Ord.AxisField.Lower.Force2aa
