import Section2W2e
import FormW2e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]


noncomputable def coeff2W2e (r : F) : List (F × MonW2e) :=
  [ (192*r^5+200*r^4-368*r^3-384*r^2+176*r
    +184, 5, 0, 0, 0),
    (-48*r^5+158*r^4+72*r^3-460*r^2-264*r
    +62, 4, 1, 0, 0),
    (-288*r^5-1188*r^4-1084*r^3+244*r^2+428*r, 4, 0, 1, 0),
    (920*r^4+2804*r^3+1120*r^2-2740*r-1976, 3, 2, 0, 0),
    (636*r^4-42*r^3-2290*r^2-1414*r+198, 3, 1, 1, 0),
    (384*r^5+784*r^4+176*r^3-216*r^2+8*r, 3, 0, 2, 0),
    (374*r^4+844*r^3+288*r^2-460*r-278, 3, 0, 0, 1),
    (-36*r^4-138*r^3+1075*r^2+768*r-89, 2, 3, 0, 0),
    (-540*r^4-284*r^3-3533*r^2-3126*r-297, 2, 2, 1, 0),
    (326*r^4-2849*r^3-2096*r^2+119*r, 2, 1, 2, 0),
    (-18*r^4-16*r^3+108*r^2+192*r+86, 2, 1, 0, 1),
    (-930*r^4-655*r^3-144*r^2-99*r, 2, 0, 3, 0),
    (-126*r^4-429*r^3-579*r^2-375*r-99, 2, 0, 1, 1),
    (432*r^3+2312*r^2+4701*r+2981, 1, 4, 0, 0),
    (1056*r^3+5168*r^2+4456*r-456, 1, 3, 1, 0),
    (2424*r^3+3266*r^2-598*r, 1, 2, 2, 0),
    (216*r^3+964*r^2+1560*r+812, 1, 2, 0, 1),
    (864*r^4+1824*r^3-184*r^2-24*r, 1, 1, 3, 0),
    (384*r^3+1328*r^2+944*r, 1, 1, 1, 1),
    (96*r^4-331*r^3-107*r^2, 1, 0, 4, 0),
    (212*r^3+144*r^2-68*r, 1, 0, 2, 1),
    (-144*r^2-928*r-1144, 0, 5, 0, 0),
    (-984*r^2-1460*r+684, 0, 4, 1, 0),
    (-576*r^3-1032*r^2+744*r, 0, 3, 2, 0),
    (-72*r^2-468*r-556, 0, 3, 0, 1),
    (-8*r^3+496*r^2+264*r, 0, 2, 3, 0),
    (-528*r^2-780*r+228, 0, 2, 1, 1),
    (-8*r^3+272*r^2, 0, 1, 4, 0),
    (-288*r^3-516*r^2+252*r, 0, 1, 2, 1),
    (132*r^3+12*r^2, 0, 0, 5, 0),
    (-40*r^3+132*r^2+12*r, 0, 0, 3, 1) ]

theorem exact2W2e (r s p c q : F) :
    formW2e 0 (vectorW2e s p c q) (coeff2W2e r) = hom2W2e r s p c q := by
  simp only [coeff2W2e,fConsW2e,fNilW2e,zero_add,vectorW2e,hom2W2e]
  ring

end QSR.Integration.Ord.AxisField.Lower
