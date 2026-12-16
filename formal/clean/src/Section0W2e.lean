import FinalW2d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]


noncomputable def hom0W2e (r s p c q : F) :=
    4*c^4*r^3+c^4*r^2+4*c^3*p*r^2-11*c^3*r^3*s-3*c^3*r^2*s
    +16*c^2*p^2*r^2+6*c^2*p^2*r+3*c^2*p*r^3*s-21*c^2*p*r^2*s-4*c^2*p*r*s
    +6*c^2*q*r^2+2*c^2*q*r+16*c^2*r^4*s^2+40*c^2*r^3*s^2+16*c^2*r^2*s^2
    -8*c*p^3*r^2+12*c*p^3*r-14*c*p^2*r^3*s-15*c*p^2*r^2*s-17*c*p^2*r*s
    -4*c*p*q*r^2+4*c*p*q*r+18*c*p*r^3*s^2+40*c*p*r^2*s^2+6*c*p*r*s^2
    -7*c*q*r^3*s-10*c*q*r^2*s-3*c*q*r*s-12*c*r^4*s^3-40*c*r^3*s^3
    -28*c*r^2*s^3+4*p^4*r^2+4*p^4*r+9*p^4-17*p^3*r^2*s
    -25*p^3*r*s-12*p^3*s+4*p^2*q*r^2+6*p^2*q*r+6*p^2*q
    +36*p^2*r^3*s^2+88*p^2*r^2*s^2+64*p^2*r*s^2+4*p^2*s^2-8*p*q*r^2*s
    -12*p*q*r*s-4*p*q*s-2*p*r^4*s^3+2*p*r^3*s^3-6*p*r^2*s^3
    -10*p*r*s^3+q^2*r^2+2*q^2*r+q^2+16*q*r^3*s^2
    +32*q*r^2*s^2+16*q*r*s^2+8*r^4*s^4+8*r^3*s^4-8*r^2*s^4
    -8*r*s^4

theorem finite0W2e (r c : F) (h : r*(c^2+4*c+2)=2) :
    hom0W2e r 1 (-r*c) c (r*c*(2-c-2*r*c)) = 0 := by
  have e : hom0W2e r 1 (-r*c) c (r*c*(2-c-2*r*c)) =
      (r*(c^2+4*c+2)-2)*(c*r^4+2*c*r^3+c*r^2+4*r^3+8*r^2
    +4*r) := by
    unfold hom0W2e
    ring
  rw [e,h,sub_self,zero_mul]

theorem inf0W2e (r c : F) (h : r*c^2+1=0) :
    hom0W2e r 0 1 c (-2) = 0 := by
  have e : hom0W2e r 0 1 c (-2) =
      (r*c^2+1)*(4*c^2*r^2+c^2*r+4*c*r+1) := by
    unfold hom0W2e
    ring
  rw [e,h,zero_mul]

theorem orig0W2e (r p c q : F) :
    hom0W2e r 1 p c q = row0W2d r p c q := by
  unfold hom0W2e row0W2d
  ring

theorem transfer0W2e {L : Type} [Field L] (φ : F →+* L) (r p c q : F) :
    hom0W2e (φ r) 1 (φ p) (φ c) (φ q) = φ (row0W2d r p c q) := by
  rw [orig0W2e]
  simp only [row0W2d,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one]

end QSR.Integration.Ord.AxisField.Lower
