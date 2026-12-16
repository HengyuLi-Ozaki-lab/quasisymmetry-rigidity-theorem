import Pair97
import Low97
import Check97H
import Check97G
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

set_option maxHeartbeats 56000000

theorem heads97 (rows : FieldRows h r) {w v b d : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η / (k h)⁻¹^2) 0)
    (size : Size94 h r O η) {i : ℂ} (chart : Chart95 h r O co v η i b d) :
    Light97 h r O η 3 face97H ∧ Light97 h r O η 4 face97G := by
  have ctxt := chart
  obtain ⟨_,_,nb,_,_,hb,_⟩ := ctxt
  have slots := slots81 h r co st g hw hu nx hb nb
  have small (n : ℕ) (x : Term55) (c : check81 0 n (runCode x) = true) :
      Reduces O (η^n*read55 h r x) 0 := by
    have z := low81 h r co st sm slots 0 n x c
    rwa [pow_zero,one_mul] at z
  obtain ⟨_,zeroH,zeroG⟩ := rows84 h r rows
  have lh := low81 h r co st sm slots 4 2 (.sub (.sub H81 face97H) rest97H) test97H
  have lg := low81 h r co st sm slots 4 3 (.sub (.sub G81 face97G) rest97G) test97G
  constructor
  · apply light_top97 h r 2 H81 face97H rest97H size lh zeroH
    exact (light_add97 h r
        (light_add97 h r
        (light_mul97 h r 3 0 0 false part97H0 (by decide) (small _ _ test97H0) (pairs97 h r chart _ _ _))
        (light_mul97 h r 3 0 1 false part97H1 (by decide) (small _ _ test97H1) (pairs97 h r chart _ _ _)))
        (light_add97 h r
        (light_mul97 h r 3 0 2 false part97H2 (by decide) (small _ _ test97H2) (pairs97 h r chart _ _ _))
        (light_add97 h r
        (light_mul97 h r 3 1 1 false part97H3 (by decide) (small _ _ test97H3) (pairs97 h r chart _ _ _))
        (light_mul97 h r 3 0 2 true part97H4 (by decide) (small _ _ test97H4) (pairs97 h r chart _ _ _)))))
  · apply light_top97 h r 3 G81 face97G rest97G size lg zeroG
    exact (light_add97 h r
        (light_add97 h r
        (light_add97 h r
        (light_mul97 h r 4 0 0 false part97G0 (by decide) (small _ _ test97G0) (pairs97 h r chart _ _ _))
        (light_mul97 h r 4 0 1 false part97G1 (by decide) (small _ _ test97G1) (pairs97 h r chart _ _ _)))
        (light_add97 h r
        (light_mul97 h r 4 0 2 false part97G2 (by decide) (small _ _ test97G2) (pairs97 h r chart _ _ _))
        (light_add97 h r
        (light_mul97 h r 4 0 3 false part97G3 (by decide) (small _ _ test97G3) (pairs97 h r chart _ _ _))
        (light_mul97 h r 4 1 1 false part97G4 (by decide) (small _ _ test97G4) (pairs97 h r chart _ _ _)))))
        (light_add97 h r
        (light_add97 h r
        (light_mul97 h r 4 1 2 false part97G5 (by decide) (small _ _ test97G5) (pairs97 h r chart _ _ _))
        (light_mul97 h r 4 0 1 true part97G6 (by decide) (small _ _ test97G6) (pairs97 h r chart _ _ _)))
        (light_add97 h r
        (light_mul97 h r 4 0 2 true part97G7 (by decide) (small _ _ test97G7) (pairs97 h r chart _ _ _))
        (light_add97 h r
        (light_mul97 h r 4 0 3 true part97G8 (by decide) (small _ _ test97G8) (pairs97 h r chart _ _ _))
        (light_mul97 h r 4 1 2 true part97G9 (by decide) (small _ _ test97G9) (pairs97 h r chart _ _ _))))))

end QSR.Integration.Ord.AxisField.Lower
