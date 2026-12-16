import FocusTL
import MatrixTL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTL
open FaceZ





noncomputable def mix {F : Type} [Field F] (a b l K0 q r m2 f2 : F) :=
  11133*(867138*K0*a^2 - 433569*a^2*b*l^2 + 169753655*a^2*l + 1734276*a*b*l*r - 6937104*a*f2 + 27748416*a*m2 + 867138*a*q^2 - 132672114*a*r - 1734276*b*r^2)

theorem forced {F : Type} [Field F] [CharZero F]
    {a b l K0 p q r m0 m2 f0 f2 t χ X0 A C : F}
    (na : a≠0) (nb : b≠0) (z : Chart χ t X0)
    (profile : a*X0-4*a*p+2*b*r+a*b*l=0)
    (sr : stepR a b l p q r χ t 1 A (2*χ*A) C 1=0)
    (sh : stepH a b l K0 p q r m2 f2 χ t 1 A (2*χ*A) C 1=0)
    (sf : stepF a b l K0 p q r m0 m2 f0 f2 χ t A C=0) :
    q=0 ∨ (t^2= -119795/3711 ∧
      5216502503140*a^2*b*q+t*mix a b l K0 q r m2 f2=0) := by
  unfold stepR at sr
  unfold stepH at sh
  unfold stepF at sf
  rcases z with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,e,rfl⟩
  · left
    have res : 132300*a^3*b*q=0 := by
      linear_combination sf-((324*K0*a^2*b - 270*a^2*b^2*l^2 - 204*a^2*b*l + 1296*a^2*f0 - 3456*a^2*m0 - 5527*a^2 + 756*a*b^2*l*r - 432*a*b*f2 + 864*a*b*m2 + 540*a*b*q^2 - 864*a*b*r - 432*b^2*r^2)/18)*sr-(-18*a*(-54*a*A*b^2*l^2 + 216*a*A*b*l*p - 186*a*A*b*l + 2592*a*A*p + 5729*a*A + 81*a*b^2*l*q + 972*a*b*q - 108*A*b^2*l*r - 1296*A*b*r))*profile
    by_contra nq
    exact (show 132300*a^3*b*q≠0 by
      have h₁ := pow_ne_zero 3 na
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₁) nb) nq) res
  · left
    have res : -61788455124*a^3*b*q/7025=0 := by
      linear_combination sf-(3*(1965876*K0*a^2*b - 1638230*a^2*b^2*l^2 + 5036644*a^2*b*l + 7863504*a^2*f0 - 20969344*a^2*m0 + 47459497*a^2 + 4587044*a*b^2*l*r - 2621168*a*b*f2 + 5242336*a*b*m2 + 3276460*a*b*q^2 - 5242336*a*b*r - 2621168*b^2*r^2)/327646)*sr-(-3498*a*(-327646*a*A*b^2*l^2 + 1310584*a*A*b*l*p - 971698*a*A*b*l + 15727008*a*A*p + 26305817*a*A + 491469*a*b^2*l*q + 5897628*a*b*q - 655292*A*b^2*l*r - 7863504*A*b*r)/7025)*profile
    by_contra nq
    exact (show -61788455124*a^3*b*q/7025≠0 by
      have h₁ := pow_ne_zero 3 na
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₁) nb) nq) (by norm_num)) res
  right
  refine ⟨e,?_⟩
  unfold mix
  apply mul_left_cancel₀ (show (579040:F)*a/13670249825073≠0 from
    div_ne_zero (mul_ne_zero (by norm_num) na) (by norm_num))
  rw [mul_zero]
  linear_combination sf-(3*(2069214958272*K0*a^2*b - 1724345798560*a^2*b^2*l^2 + 29831182315088*a^2*b*l + 8276859833088*a^2*f0 - 22071626221568*a^2*m0 + 542751240832919*a^2 + 4828168235968*a*b^2*l*r - 2758953277696*a*b*f2 + 5517906555392*a*b*m2 + 3448691597120*a*b*q^2 - 5517906555392*a*b*r - 2758953277696*b^2*r^2)/344869159712)*sr-(636662940*a*t/2977939)*sh-(-115808*a*(-344869159712*a*A*b^2*l^2 + 1379476638848*a*A*b*l*p - 221022632580*a*A*b*l*t^2 - 1123016532168*a*A*b*l + 16553719666176*a*A*p + 338901369956*a*A*t^2 + 235174876732577*a*A + 517303739568*a*b^2*l*q - 397840738644*a*b*C*l*t + 198920369322*a*b*l^2*t + 6207644874816*a*b*q - 1635567481092*a*C*t + 2686314341841*a*l*t - 689738319424*A*b^2*l*r - 8276859833088*A*b*r - 297237554850*r*t)/13670249825073)*profile-(16*a^2*(6884728718300*a*A*t^2 - 915888142388805*a*A + 18019413594952*a*b*q - 35217542076780*a*C*t + 5428391628105*a*l*t + 1968880141950*r*t)/3683710543)*e


end CommonTL
end QSR.Integration.Ord.AxisField.Lower
