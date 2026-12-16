import Assembly77
/-! Use the actual lifts 2a k⁻³ δk and 2a k⁻³ η δ²k. The common
coefficient contributes only a multiple of ηX, hence has zero effect
on the two derivatives after reduction. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem krates79 (h : Ready u m) {O : ValuationSubring K} {η : K}
    (co : ConstantsIn O) (g : Tangent69 h O η) (sm : Reduces O (η*X h) 0) (nx : X h ≠ 0)
    {b d f l : ResidueField O} (nb : b ≠ 0) (hb : Reduces O ((X h)⁻¹/(k h)⁻¹^2) b)
    (hd : Reduces O ((X h)⁻¹*η*((k h)⁻¹*δ^[2] (k h))) d)
    (hf : Reduces O ((X h)⁻¹*η^2*((k h)⁻¹*δ^[3] (k h))) f)
    (hl : Reduces O (δ η) l) :
    let x := 2*putConstant co (m.a:ℂ)/b
    Pair74 h O η 1 x (x*d) ∧ Pair74 h O η 1 (x*d) (x*f+l*(x*d)) := by
  intro x
  let a := algebraMap ℂ K (2*(m.a:ℂ))
  let v := a*(k h)⁻¹^3
  have mv : v ∈ intrinsic h := mul_mem ((intrinsic h).algebraMap_mem _)
    (pow_mem (inv_mem (show k h ∈ intrinsic h from (intrinsic_jets h 0).1)) 3)
  have ra : Reduces O a (2*putConstant co (m.a:ℂ)) := by
    have q := co.specialize (2*(m.a:ℂ))
    rw [map_mul (putConstant co),map_ofNat] at q
    exact q
  have rx : Reduces O (a*((k h)⁻¹)^2*X h) x := by
    have q := ra.mul (hb.inv nb)
    rw [inv_div,div_inv_eq_mul,← mul_assoc,← div_eq_mul_inv] at q
    exact q
  have p : Reduces O (v*δ (k h)) x := by
    convert rx using 1
    rw [X,div_eq_mul_inv]
    unfold v
    ring
  have q : Reduces O (v*η*δ^[2] (k h)) (x*d) := by
    have r := rx.mul hd
    rw [mul_assoc _ (X h),← mul_assoc (X h),← mul_assoc (X h),mul_inv_cancel₀ nx,one_mul] at r
    convert r using 1
    unfold v
    ring
  have r : Reduces O (v*η^2*δ^[3] (k h)) (x*f) := by
    have r := rx.mul hf
    rw [mul_assoc _ (X h),← mul_assoc (X h),← mul_assoc (X h),mul_inv_cancel₀ nx,one_mul] at r
    convert r using 1
    unfold v
    ring
  have dv : δ v = -3*X h*v := by
    unfold v a X
    rw [Derivation.leibniz,Derivation.map_algebraMap,Derivation.leibniz_pow,Derivation.leibniz_inv]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 3-1=2 from rfl,div_eq_mul_inv]
    ring
  have three : Reduces O (-3) (-3) := by
    simpa only [map_neg,map_ofNat] using co.specialize (-3:ℂ)
  have bad := three.mul sm
  rw [mul_zero] at bad
  constructor
  · refine ⟨_,mul_mem mv (seeds δ (k h) (j h) 1).1,by rw [one_mul];exact p,?_⟩
    rw [one_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dv]
    have sum := q.add (bad.mul p)
    rw [zero_mul,add_zero] at sum
    convert sum using 1
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    ring
  · refine ⟨_,mul_mem (mul_mem mv g.inside) (seeds δ (k h) (j h) 2).1,by rw [one_mul];exact q,?_⟩
    rw [one_mul,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,dv]
    have sum := (r.add (hl.mul q)).add (bad.mul q)
    rw [zero_mul,add_zero] at sum
    convert sum using 1
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    ring

end QSR.Integration.Ord.AxisField.Lower
