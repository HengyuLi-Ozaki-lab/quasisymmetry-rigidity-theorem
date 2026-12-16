import PolyI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ScaleI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

variable {x y d z r : K}

theorem lin_der (dx : η*δ x=y) :
    η*δ (lin z x y d) =
      (-16*z-96)*(η*δ z)*x+f z*y+(8*z+24)*(η*δ z)*y+j z*(η*δ y)-72*(η*δ d) := by
  unfold lin f j
  simp only [sq, map_sub, map_add, map_neg, Derivation.leibniz,smul_eq_mul,
    Fast.derivative_numeral δ 8,Fast.derivative_numeral δ 96,
    Fast.derivative_numeral δ 72,Fast.derivative_numeral δ 4,Fast.derivative_numeral δ 24,
    Fast.derivative_numeral δ 48]
  linear_combination (-8*z*z-96*z+96) * dx

theorem mem_lin (mx : x∈intrinsic h) (my : y∈intrinsic h)
    (md : d∈intrinsic h) (mz : z∈intrinsic h) : lin z x y d ∈ intrinsic h := by
  unfold lin f j
  exact sub_mem (add_mem
    (mul_mem (add_mem (sub_mem (mul_mem (neg_mem (ofNat_mem _ 8)) (pow_mem mz 2))
      (mul_mem (ofNat_mem _ 96) mz)) (ofNat_mem _ 96)) mx)
    (mul_mem (sub_mem (add_mem (mul_mem (ofNat_mem _ 4) (pow_mem mz 2))
      (mul_mem (ofNat_mem _ 24) mz)) (ofNat_mem _ 48)) my))
    (mul_mem (ofNat_mem _ 72) md)

end QSR.Integration.Ord.AxisField.Lower.ScaleI
