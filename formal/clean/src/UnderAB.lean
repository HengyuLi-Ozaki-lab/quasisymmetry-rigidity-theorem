import SweepAB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAB
open FaceZ


theorem vanish (r : Remaining) (rows : FieldRows h r)
    (g : TangentT1 h O) (co : ConstantsIn O) (mw : W h ∈ O)
    (sk : Reduces O (k h)⁻¹ 0) (sm : Reduces O (torque h/k h) 0) :
    Reduces O (label h r) 0 ∧ Reduces O ((k h)⁻¹^2 * readW0q h r topAB) 0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have box : ∃ s t : K, Box O s t 0 (symbolW0q h r) ∧ s*t*k h=1 := by
    by_cases mt : torque h ∈ O
    · have z : (k h)⁻¹*1*k h=1 := by rw [mul_one,inv_mul_cancel₀ nk]
      exact ⟨_,_,physical r g co mw sk O.one_mem z (by rw [pow_zero,one_mul,one_mul];exact mt),z⟩
    have nt : torque h≠0 := by intro e;rw [e] at mt;exact mt O.zero_mem
    have z : torque h/k h*(torque h)⁻¹*k h=1 := by field_simp;ring
    have iv := (O.mem_or_inv_mem (torque h)).resolve_left mt
    exact ⟨_,_,physical r g co mw sm iv z
      (by rw [pow_zero,one_mul,inv_mul_cancel₀ nt];exact O.one_mem),z⟩
  obtain ⟨s,t,b,u⟩ := box
  have v := (runCode_spec h r topAB).plus (sweep_correct r rows).neg
  have q := (runCode_spec h r downR).plus (correctLower r rows).neg
  rw [neg_zero, add_zero] at v q
  have rad := b.transfer q testRad
  have top := b.transfer v testSweep
  rw [downRRead,←mul_pow,eq_inv_of_mul_eq_one_left u,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at rad
  rw [←mul_pow,eq_inv_of_mul_eq_one_left u] at top
  exact ⟨rad,top⟩

end SmallAB
end QSR.Integration.Ord.AxisField.Lower
