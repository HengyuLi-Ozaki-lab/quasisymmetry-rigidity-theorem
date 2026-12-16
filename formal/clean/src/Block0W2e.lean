import Section0W2e
import FormW2e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]


noncomputable def coeff0W2e (r : F) : List (F × MonW2e) :=
  [ (8*r^4+8*r^3-8*r^2-8*r, 4, 0, 0, 0),
    (-2*r^4+2*r^3-6*r^2-10*r, 3, 1, 0, 0),
    (-12*r^4-40*r^3-28*r^2, 3, 0, 1, 0),
    (36*r^3+88*r^2+64*r+4, 2, 2, 0, 0),
    (18*r^3+40*r^2+6*r, 2, 1, 1, 0),
    (16*r^4+40*r^3+16*r^2, 2, 0, 2, 0),
    (16*r^3+32*r^2+16*r, 2, 0, 0, 1),
    (-17*r^2-25*r-12, 1, 3, 0, 0),
    (-14*r^3-15*r^2-17*r, 1, 2, 1, 0),
    (3*r^3-21*r^2-4*r, 1, 1, 2, 0),
    (-8*r^2-12*r-4, 1, 1, 0, 1),
    (-11*r^3-3*r^2, 1, 0, 3, 0),
    (-7*r^3-10*r^2-3*r, 1, 0, 1, 1),
    (4*r^2+4*r+9, 0, 4, 0, 0),
    (-8*r^2+12*r, 0, 3, 1, 0),
    (16*r^2+6*r, 0, 2, 2, 0),
    (4*r^2+6*r+6, 0, 2, 0, 1),
    (4*r^2, 0, 1, 3, 0),
    (-4*r^2+4*r, 0, 1, 1, 1),
    (4*r^3+r^2, 0, 0, 4, 0),
    (6*r^2+2*r, 0, 0, 2, 1),
    (r^2+2*r+1, 0, 0, 0, 2) ]

theorem exact0W2e (r s p c q : F) :
    formW2e 0 (vectorW2e s p c q) (coeff0W2e r) = hom0W2e r s p c q := by
  simp only [coeff0W2e,fConsW2e,fNilW2e,zero_add,vectorW2e,hom0W2e]
  ring

end QSR.Integration.Ord.AxisField.Lower
