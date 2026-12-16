import Subst68
import FaceDataH68
import ValueP68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
open Fast Pack

set_option maxHeartbeats 1400000000
set_option maxRecDepth 90000

noncomputable def endH68 : Expr68 :=
  (.mul (.mul (.neg (.lit 4)) (.pow (.atom 2) 2)) (.add (.mul (.add (.add (.mul (.neg (.lit 5)) (.atom 0)) (.mul (.lit 12) (.atom 2))) (.neg (.mul (.lit 5) (.pow (.atom 1) 2)))) (.add (.add (.add (.add (.add (.add (.add (.neg (.atom 0)) (.neg (.mul (.lit 4) (.atom 6)))) (.mul (.lit 6) (.atom 2))) (.mul (.lit 2) (.pow (.atom 1) 2))) (.neg (.mul (.mul (.lit 2) (.atom 1)) (.atom 3)))) (.neg (.mul (.mul (.lit 10) (.atom 1)) (.atom 4)))) (.mul (.mul (.lit 8) (.atom 3)) (.atom 4))) (.neg (.mul (.lit 8) (.pow (.atom 4) 2))))) (.mul (.mul (.lit 6) (.atom 2)) (.add (.add (.add (.atom 0) (.mul (.lit 10) (.atom 2))) (.mul (.lit 5) (.pow (.atom 1) 2))) (.neg (.mul (.mul (.lit 13) (.atom 1)) (.atom 4)))))))

theorem matchH68 : equal68 subst68 faceH68 endH68 = true := by
  decide +kernel

theorem valueH68 {F : Type} [Field F] [CharZero F] (c w u x y dx dy ddx ddy : F) :
    faceH68.read (expanded68 c w u x y dx dy ddx ddy) = -4*u^2*((-5*c+12*u-5*w^2)*(R68 c w u x y dx dy ddy)+6*u*(A68 c w u x y dx dy ddy)) := by
  have eq := expr_equal68 (at68 c w u x y dx dy ddx ddy) _ _ _ matchH68
  rw [expanded_eq68] at eq
  refine eq.trans ?_
  simp only [R68,A68,G68,sub_eq_add_neg]
  rfl

end QSR.Integration.Ord.AxisField.Lower
