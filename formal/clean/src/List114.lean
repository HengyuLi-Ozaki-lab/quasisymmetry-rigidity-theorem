import Slow114
import CheckP114
import CheckH114
import CheckG114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem slow_list114 (co : ConstantsIn O)
    (sW : Slow114 h O (read55 h r W74)) (sA : Slow114 h O (((k h)^2)⁻¹)) :
    Slow114 h O (read55 h r xP114) ∧
    Slow114 h O (read55 h r yP114) ∧
    Slow114 h O (read55 h r cP114) ∧
    Slow114 h O (read55 h r xH114) ∧
    Slow114 h O (read55 h r yH114) ∧
    Slow114 h O (read55 h r xG114) ∧
    Slow114 h O (read55 h r yG114) := by
  have s2 : Slow114 h O (read55 h r (.atom 2)) := slow_constant114 h co (m.a:ℂ)
  have s3 : Slow114 h O (read55 h r (.atom 3)) := slow_constant114 h co (m.b:ℂ)
  have s4 : Slow114 h O (read55 h r (.atom 4)) := slow_constant114 h co (m.lam:ℂ)
  have s5 : Slow114 h O (read55 h r (.atom 5)) := slow_constant114 h co (r.K₀:ℂ)
  have s6 : Slow114 h O (read55 h r (.atom 6)) := slow_constant114 h co (r.p₂ 0:ℂ)
  have s7 : Slow114 h O (read55 h r (.atom 7)) := slow_constant114 h co (r.p₂ 1:ℂ)
  have s8 : Slow114 h O (read55 h r (.atom 8)) := slow_constant114 h co (r.p₂ 2:ℂ)
  exact ⟨(Slow114.add (Slow114.mul (slow_nat114 h co 3) (Slow114.mul s2 sW)) (Slow114.add (Slow114.mul (Slow114.mul (Slow114.neg (slow_nat114 h co 3)) s7) (Slow114.mul (Slow114.pow sA 2) (Slow114.pow s2 2))) (Slow114.mul (Slow114.mul (slow_negfrac114 h co 1 2) s2) (Slow114.mul sW (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s4 2)))))),
    (Slow114.add (Slow114.add (Slow114.mul (slow_nat114 h co 6) (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 2))) (Slow114.add (Slow114.mul (Slow114.mul (Slow114.neg (slow_nat114 h co 4)) s6) (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 2))) (Slow114.mul (Slow114.mul (slow_negfrac114 h co 1 2) (Slow114.pow sA 2)) (Slow114.mul (Slow114.pow s2 2) (Slow114.pow s4 2))))) (Slow114.add (Slow114.mul (Slow114.mul s3 s4) (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 2))) (Slow114.add (Slow114.mul (Slow114.mul (slow_nat114 h co 2) s2) (Slow114.mul s3 (Slow114.mul s8 (Slow114.pow sA 1)))) (Slow114.mul (Slow114.mul (slow_nat114 h co 3) s2) (Slow114.mul s7 (Slow114.mul sW (Slow114.pow sA 1))))))),
    (Slow114.add (Slow114.add (Slow114.add (Slow114.add (Slow114.mul (Slow114.neg (slow_nat114 h co 4)) (Slow114.mul s3 (Slow114.pow s2 3))) (Slow114.mul (slow_nat114 h co 2) (Slow114.mul (Slow114.pow sA 2) (Slow114.pow s2 4)))) (Slow114.add (Slow114.mul (slow_nat114 h co 2) (Slow114.mul (Slow114.pow s2 2) (Slow114.pow sW 2))) (Slow114.mul s3 (Slow114.mul s6 (Slow114.pow s2 3))))) (Slow114.add (Slow114.add (Slow114.mul (Slow114.mul (slow_frac114 h co 1 2) s4) (Slow114.mul (Slow114.pow s2 3) (Slow114.pow s3 2))) (Slow114.mul (Slow114.mul (Slow114.neg (slow_nat114 h co 1)) s5) (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 3)))) (Slow114.add (Slow114.mul (Slow114.mul (Slow114.neg (slow_nat114 h co 2)) s6) (Slow114.mul (Slow114.pow sA 2) (Slow114.pow s2 4))) (Slow114.mul (Slow114.mul (Slow114.neg (slow_nat114 h co 2)) s6) (Slow114.mul (Slow114.pow s2 2) (Slow114.pow sW 2)))))) (Slow114.add (Slow114.add (Slow114.add (Slow114.mul (Slow114.mul (Slow114.neg (slow_nat114 h co 2)) s8) (Slow114.mul (Slow114.pow s2 2) (Slow114.pow s3 2))) (Slow114.mul (Slow114.mul (slow_nat114 h co 3) s4) (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 3)))) (Slow114.add (Slow114.mul (Slow114.mul s2 s3) (Slow114.mul s8 (Slow114.pow sW 2))) (Slow114.mul (Slow114.mul s3 s8) (Slow114.mul (Slow114.pow sA 2) (Slow114.pow s2 3))))) (Slow114.add (Slow114.add (Slow114.mul (Slow114.mul (slow_frac114 h co 1 2) s3) (Slow114.mul s4 (Slow114.mul (Slow114.pow sA 2) (Slow114.pow s2 4)))) (Slow114.mul (Slow114.mul (slow_frac114 h co 1 2) s3) (Slow114.mul s4 (Slow114.mul (Slow114.pow s2 2) (Slow114.pow sW 2))))) (Slow114.add (Slow114.mul (Slow114.mul (Slow114.neg (slow_nat114 h co 3)) s3) (Slow114.mul s7 (Slow114.mul sW (Slow114.pow s2 2)))) (Slow114.mul (Slow114.mul (slow_negfrac114 h co 1 2) s3) (Slow114.mul (Slow114.pow sA 1) (Slow114.mul (Slow114.pow s2 3) (Slow114.pow s4 2)))))))),
    (Slow114.add (Slow114.add (Slow114.add (Slow114.mul (Slow114.neg (slow_nat114 h co 1)) s8) (Slow114.mul (slow_negfrac114 h co 1 2) (Slow114.mul s2 s4))) (Slow114.add (Slow114.mul (slow_frac114 h co 35 3) (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 2))) (Slow114.mul (Slow114.mul (Slow114.neg (slow_nat114 h co 12)) s6) (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 2))))) (Slow114.add (Slow114.add (Slow114.mul (Slow114.mul (slow_negfrac114 h co 3 2) (Slow114.pow sA 2)) (Slow114.mul (Slow114.pow s2 2) (Slow114.pow s4 2))) (Slow114.mul (Slow114.mul (slow_nat114 h co 3) s3) (Slow114.mul s4 (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 2))))) (Slow114.add (Slow114.mul (Slow114.mul (slow_nat114 h co 6) s2) (Slow114.mul s3 (Slow114.mul s8 (Slow114.pow sA 1)))) (Slow114.mul (Slow114.mul (slow_nat114 h co 9) s2) (Slow114.mul s7 (Slow114.mul sW (Slow114.pow sA 1))))))),
    (Slow114.add (Slow114.mul s2 sW) (Slow114.add (Slow114.mul (Slow114.mul (slow_nat114 h co 9) s7) (Slow114.mul (Slow114.pow sA 2) (Slow114.pow s2 2))) (Slow114.mul (Slow114.mul (slow_frac114 h co 3 2) s2) (Slow114.mul sW (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s4 2)))))),
    (Slow114.add (Slow114.mul (slow_frac114 h co 17 3) (Slow114.mul s2 sW)) (Slow114.add (Slow114.mul (Slow114.mul (Slow114.neg (slow_nat114 h co 3)) s7) (Slow114.mul (Slow114.pow sA 2) (Slow114.pow s2 2))) (Slow114.mul (Slow114.mul (slow_negfrac114 h co 1 2) s2) (Slow114.mul sW (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s4 2)))))),
    (Slow114.add (Slow114.add (Slow114.add (Slow114.mul s2 s5) (Slow114.mul (slow_nat114 h co 9) (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 2)))) (Slow114.add (Slow114.mul (slow_negfrac114 h co 7 2) (Slow114.mul s2 s4)) (Slow114.mul (Slow114.mul (Slow114.neg (slow_nat114 h co 4)) s6) (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 2))))) (Slow114.add (Slow114.add (Slow114.mul (Slow114.mul (slow_negfrac114 h co 1 2) (Slow114.pow sA 2)) (Slow114.mul (Slow114.pow s2 2) (Slow114.pow s4 2))) (Slow114.mul (Slow114.mul s3 s4) (Slow114.mul (Slow114.pow sA 1) (Slow114.pow s2 2)))) (Slow114.add (Slow114.mul (Slow114.mul (slow_nat114 h co 2) s2) (Slow114.mul s3 (Slow114.mul s8 (Slow114.pow sA 1)))) (Slow114.mul (Slow114.mul (slow_nat114 h co 3) s2) (Slow114.mul s7 (Slow114.mul sW (Slow114.pow sA 1)))))))⟩

end QSR.Integration.Ord.AxisField.Lower
