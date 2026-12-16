import FinalW2d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]


noncomputable def hom1W2e (r s p c q : F) :=
    -9*c^4*r^2-8*c^3*p*r^2-16*c^3*p*r-96*c^3*r^3*s-79*c^3*r^2*s
    -23*c^3*r*s+64*c^2*p^2*r^2-26*c^2*p^2*r-221*c^2*p*r^2*s-33*c^2*p*r*s
    +32*c^2*q*r^2-8*c^2*q*r-48*c^2*r^3*s^2+16*c^2*r^2*s^2+8*c^2*r*s^2
    +120*c*p^3*r-48*c*p^3-158*c*p^2*r^2*s-451*c*p^2*r*s-37*c*p^2*s
    +64*c*p*q*r-16*c*p*q+32*c*p*r^3*s^2-142*c*p*r^2*s^2-16*c*p*r*s^2
    +46*c*p*s^2-63*c*q*r^2*s-86*c*q*r*s-23*c*q*s+4*c*r^3*s^3
    +120*c*r^2*s^3+116*c*r*s^3+16*p^4*r+95*p^4-48*p^3*r^2*s
    -217*p^3*r*s-277*p^3*s+8*p^2*q*r+48*p^2*q+4*p^2*r^3*s^2
    -120*p^2*r^2*s^2-448*p^2*r*s^2-268*p^2*s^2-24*p*q*r^2*s-88*p*q*r*s
    -64*p*q*s-6*p*r^3*s^3-50*p*r^2*s^3+30*p*r*s^3+74*p*s^3
    +2*q*r^3*s^2-62*q*r^2*s^2-130*q*r*s^2-66*q*s^2-40*r^3*s^4
    -40*r^2*s^4+40*r*s^4+40*s^4

theorem finite1W2e (r c : F) (h : r*(c^2+4*c+2)=2) :
    hom1W2e r 1 (-r*c) c (r*c*(2-c-2*r*c)) = 0 := by
  have e : hom1W2e r 1 (-r*c) c (r*c*(2-c-2*r*c)) =
      (r*(c^2+4*c+2)-2)*(-c^2*r^3-2*c^2*r^2-c^2*r+5*c*r^3+10*c*r^2
    +5*c*r-20*r^2-40*r-20) := by
    unfold hom1W2e
    ring
  rw [e,h,sub_self,zero_mul]

theorem inf1W2e (r c : F) (h : r*c^2+1=0) :
    hom1W2e r 0 1 c (-2) = 0 := by
  have e : hom1W2e r 0 1 c (-2) =
      (r*c^2+1)*(-9*c^2*r-8*c*r-16*c-1) := by
    unfold hom1W2e
    ring
  rw [e,h,zero_mul]

theorem orig1W2e (r p c q : F) :
    hom1W2e r 1 p c q = row1W2d r p c q := by
  unfold hom1W2e row1W2d
  ring

theorem transfer1W2e {L : Type} [Field L] (φ : F →+* L) (r p c q : F) :
    hom1W2e (φ r) 1 (φ p) (φ c) (φ q) = φ (row1W2d r p c q) := by
  rw [orig1W2e]
  simp only [row1W2d,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one]

end QSR.Integration.Ord.AxisField.Lower
