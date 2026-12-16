import FinalW2d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]


noncomputable def hom2W2e (r s p c q : F) :=
    132*c^5*r^3+12*c^5*r^2-8*c^4*p*r^3+272*c^4*p*r^2+96*c^4*r^4*s
    -331*c^4*r^3*s-107*c^4*r^2*s-8*c^3*p^2*r^3+496*c^3*p^2*r^2+264*c^3*p^2*r
    +864*c^3*p*r^4*s+1824*c^3*p*r^3*s-184*c^3*p*r^2*s-24*c^3*p*r*s-40*c^3*q*r^3
    +132*c^3*q*r^2+12*c^3*q*r-930*c^3*r^4*s^2-655*c^3*r^3*s^2-144*c^3*r^2*s^2
    -99*c^3*r*s^2-576*c^2*p^3*r^3-1032*c^2*p^3*r^2+744*c^2*p^3*r+2424*c^2*p^2*r^3*s
    +3266*c^2*p^2*r^2*s-598*c^2*p^2*r*s-288*c^2*p*q*r^3-516*c^2*p*q*r^2+252*c^2*p*q*r
    +326*c^2*p*r^4*s^2-2849*c^2*p*r^3*s^2-2096*c^2*p*r^2*s^2+119*c^2*p*r*s^2+212*c^2*q*r^3*s
    +144*c^2*q*r^2*s-68*c^2*q*r*s+384*c^2*r^5*s^3+784*c^2*r^4*s^3+176*c^2*r^3*s^3
    -216*c^2*r^2*s^3+8*c^2*r*s^3-984*c*p^4*r^2-1460*c*p^4*r+684*c*p^4
    +1056*c*p^3*r^3*s+5168*c*p^3*r^2*s+4456*c*p^3*r*s-456*c*p^3*s-528*c*p^2*q*r^2
    -780*c*p^2*q*r+228*c*p^2*q-540*c*p^2*r^4*s^2-284*c*p^2*r^3*s^2-3533*c*p^2*r^2*s^2
    -3126*c*p^2*r*s^2-297*c*p^2*s^2+384*c*p*q*r^3*s+1328*c*p*q*r^2*s+944*c*p*q*r*s
    +636*c*p*r^4*s^3-42*c*p*r^3*s^3-2290*c*p*r^2*s^3-1414*c*p*r*s^3+198*c*p*s^3
    -126*c*q*r^4*s^2-429*c*q*r^3*s^2-579*c*q*r^2*s^2-375*c*q*r*s^2-99*c*q*s^2
    -288*c*r^5*s^4-1188*c*r^4*s^4-1084*c*r^3*s^4+244*c*r^2*s^4+428*c*r*s^4
    -144*p^5*r^2-928*p^5*r-1144*p^5+432*p^4*r^3*s+2312*p^4*r^2*s
    +4701*p^4*r*s+2981*p^4*s-72*p^3*q*r^2-468*p^3*q*r-556*p^3*q
    -36*p^3*r^4*s^2-138*p^3*r^3*s^2+1075*p^3*r^2*s^2+768*p^3*r*s^2-89*p^3*s^2
    +216*p^2*q*r^3*s+964*p^2*q*r^2*s+1560*p^2*q*r*s+812*p^2*q*s+920*p^2*r^4*s^3
    +2804*p^2*r^3*s^3+1120*p^2*r^2*s^3-2740*p^2*r*s^3-1976*p^2*s^3-18*p*q*r^4*s^2
    -16*p*q*r^3*s^2+108*p*q*r^2*s^2+192*p*q*r*s^2+86*p*q*s^2-48*p*r^5*s^4
    +158*p*r^4*s^4+72*p*r^3*s^4-460*p*r^2*s^4-264*p*r*s^4+62*p*s^4
    +374*q*r^4*s^3+844*q*r^3*s^3+288*q*r^2*s^3-460*q*r*s^3-278*q*s^3
    +192*r^5*s^5+200*r^4*s^5-368*r^3*s^5-384*r^2*s^5+176*r*s^5
    +184*s^5

theorem finite2W2e (r c : F) (h : r*(c^2+4*c+2)=2) :
    hom2W2e r 1 (-r*c) c (r*c*(2-c-2*r*c)) = 0 := by
  have e : hom2W2e r 1 (-r*c) c (r*c*(2-c-2*r*c)) =
      (r*(c^2+4*c+2)-2)*(-8*c^3*r^5-24*c^3*r^4-24*c^3*r^3-8*c^3*r^2+56*c^2*r^5
    +177*c^2*r^4+195*c^2*r^3+83*c^2*r^2+9*c^2*r+24*c*r^5
    -17*c*r^4-195*c*r^3-243*c*r^2-89*c*r+96*r^4
    +196*r^3+12*r^2-180*r-92) := by
    unfold hom2W2e
    ring
  rw [e,h,sub_self,zero_mul]

theorem inf2W2e (r c : F) (h : r*c^2+1=0) :
    hom2W2e r 0 1 c (-2) = 0 := by
  have e : hom2W2e r 0 1 c (-2) =
      (r*c^2+1)*(132*c^3*r^2+12*c^3*r-8*c^2*r^2+272*c^2*r+72*c*r^2
    +100*c*r+228*c+8*r-32) := by
    unfold hom2W2e
    ring
  rw [e,h,zero_mul]

theorem orig2W2e (r p c q : F) :
    hom2W2e r 1 p c q = row2W2d r p c q := by
  unfold hom2W2e row2W2d
  ring

theorem transfer2W2e {L : Type} [Field L] (φ : F →+* L) (r p c q : F) :
    hom2W2e (φ r) 1 (φ p) (φ c) (φ q) = φ (row2W2d r p c q) := by
  rw [orig2W2e]
  simp only [row2W2d,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one]

end QSR.Integration.Ord.AxisField.Lower
