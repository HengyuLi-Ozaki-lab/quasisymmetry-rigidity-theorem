import Data81
/-! The identity uses the exact rows before scaling or truncation.
Differentiation takes place in the original differential field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem vanish81 (h : Ready u m) (r : Remaining) (rows : FieldRows h r) :
    read55 h r syn81 = 0 := by
  have p : read55 h r originalP59 = 0 := rowP_zero h r rows
  have q : read55 h r originalH59 = 0 := hstar_read h r rows
  have g : read55 h r combo72 = 0 := vanish72 h r rows
  have add (x y : Term55) : read55 h r (.add x y) = read55 h r x + read55 h r y := rfl
  have sub (x y : Term55) : read55 h r (.sub x y) = read55 h r x - read55 h r y := rfl
  have mul (x y : Term55) : read55 h r (.mul x y) = read55 h r x * read55 h r y := rfl
  have der (x : Term55) : read55 h r (.der x) = δ (read55 h r x) := rfl
  have pv : read55 h r P81 = 0 := by simp only [P81,mul,p,mul_zero,zero_mul]
  have hv : read55 h r H81 = 0 := by simp only [H81,mul,q,mul_zero,zero_mul]
  have gv : read55 h r G81 = 0 := by simp only [G81,mul,g,mul_zero,zero_mul]
  simp only [syn81,add,sub,mul,der,pv,hv,gv,map_zero,mul_zero,zero_mul,add_zero,
    sub_zero]

end QSR.Integration.Ord.AxisField.Lower
