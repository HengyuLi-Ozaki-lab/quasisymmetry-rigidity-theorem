import RowP132
import RowH132
import RowG132
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem vanish132 (h : Ready u m) (r : Remaining) (rows : FieldRows h r) :
    jetP132.eval (actual132 h r) = 0 ∧
    jetH132.eval (actual132 h r) = 0 ∧
    jetG132.eval (actual132 h r) = 0 := by
  have p : read55 h r originalP59 = 0 := rowP_zero h r rows
  have q : read55 h r originalH59 = 0 := hstar_read h r rows
  have g : read55 h r combo72 = 0 := vanish72 h r rows
  have mul (x y : Term55) : read55 h r (.mul x y) = read55 h r x * read55 h r y := rfl
  rw [matching132 h r _ _ eqP132,matching132 h r _ _ eqH132,matching132 h r _ _ eqG132]
  simp only [rhsP132,rhsH132,rhsG132,P81,H81,G81,mul,p,q,g,mul_zero,and_self]

end QSR.Integration.Ord.AxisField.Lower

