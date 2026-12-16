import Section1W2e
import FormW2e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]


noncomputable def coeff1W2e (r : F) : List (F × MonW2e) :=
  [ (-40*r^3-40*r^2+40*r+40, 4, 0, 0, 0),
    (-6*r^3-50*r^2+30*r+74, 3, 1, 0, 0),
    (4*r^3+120*r^2+116*r, 3, 0, 1, 0),
    (4*r^3-120*r^2-448*r-268, 2, 2, 0, 0),
    (32*r^3-142*r^2-16*r+46, 2, 1, 1, 0),
    (-48*r^3+16*r^2+8*r, 2, 0, 2, 0),
    (2*r^3-62*r^2-130*r-66, 2, 0, 0, 1),
    (-48*r^2-217*r-277, 1, 3, 0, 0),
    (-158*r^2-451*r-37, 1, 2, 1, 0),
    (-221*r^2-33*r, 1, 1, 2, 0),
    (-24*r^2-88*r-64, 1, 1, 0, 1),
    (-96*r^3-79*r^2-23*r, 1, 0, 3, 0),
    (-63*r^2-86*r-23, 1, 0, 1, 1),
    (16*r+95, 0, 4, 0, 0),
    (120*r-48, 0, 3, 1, 0),
    (64*r^2-26*r, 0, 2, 2, 0),
    (8*r+48, 0, 2, 0, 1),
    (-8*r^2-16*r, 0, 1, 3, 0),
    (64*r-16, 0, 1, 1, 1),
    (-9*r^2, 0, 0, 4, 0),
    (32*r^2-8*r, 0, 0, 2, 1) ]

theorem exact1W2e (r s p c q : F) :
    formW2e 0 (vectorW2e s p c q) (coeff1W2e r) = hom1W2e r s p c q := by
  simp only [coeff1W2e,fConsW2e,fNilW2e,zero_add,vectorW2e,hom1W2e]
  ring

end QSR.Integration.Ord.AxisField.Lower
