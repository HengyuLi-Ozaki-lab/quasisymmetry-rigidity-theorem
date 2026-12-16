import Null2g
import FormsG2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 65000

noncomputable def eqM2g {F : Type} [Field F] (p m e M : F) : F :=
  4*M-e*p+4*m^2+4*m*p-8*m

noncomputable def eqQ2g {F : Type} [Field F] (p m e q Q : F) : F :=
  4*Q-e*p^2-e*q+4*e+8*m*p^2+8*m*p+8*m*q-16*m+8*p^3+16*p^2+16*p*q+8*q

noncomputable def eqB2g {F : Type} [Field F] (p m e q : F) : F :=
  -e*m*p^2-e*m*q+4*e*m-e*p^3-4*e*p^2-e*p*q+16*e*p-32*e+
    8*m^2*p^2+8*m^2*p+8*m^2*q-16*m^2+32*m*p^2-48*m*p+16*m*q+64*m+
    8*p^4-16*p^3+16*p^2*q-176*p^2-8*p*q-160*p+8*q^2-128*q+128

variable {F : Type} [Field F] [CharZero F] {a s t p q Q l d g i m e M : F}

theorem flowP2g (sq : s^2 = -4*a^2) (ns : s ≠ 0)
    (hp : respP2g a s t p (q+2*p^2) l 1 d g = 0) (hm : m=p+d) (he : e=s*t*l) :
    4*g-e*p+8*m*p-8*m+4*q=0 := by
  apply (mul_eq_zero.mp (show s*(4*g-e*p+8*m*p-8*m+4*q)=0 by
    unfold respP2g at hp
    rw [hm,he]
    linear_combination 2*hp-t*l*p*sq)).resolve_left ns

theorem flowH2g (sq : s^2 = -4*a^2) (na : a ≠ 0) (ns : s ≠ 0)
    (hp : 4*g-e*p+8*m*p-8*m+4*q=0)
    (hh : respH2g a s t p (q+2*p^2) (Q+7*p*q+6*p^3) l 1 d g i = 0)
    (hm : m=p+d) (he : e=s*t*l) :
    4*i-(4*Q-3*e*p^2+4*e*p-e*q+8*e+16*m*p^2+4*m*q-16*m+16*p^3+32*p^2+28*p*q+16*q)=0 := by
  subst m e
  unfold respH2g at hh
  apply (mul_right_injective₀ (show -2*a^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero 2 na)))
  linear_combination hh+2*a^2*(2+p)*hp

theorem flowQ2g
    (hp : 4*g-e*p+8*m*p-8*m+4*q=0)
    (hh : 4*i-(4*Q-3*e*p^2+4*e*p-e*q+8*e+16*m*p^2+4*m*q-16*m+16*p^3+32*p^2+28*p*q+16*q)=0)
    (md : eqM2g p m e M=0)
    (diff : 4*(i-(p+m)*g)-(e*(2-m)*p+e*q)+8*(M*p+m*q)-8*M+4*Q=0) :
    eqQ2g p m e q Q=0 := by
  unfold eqQ2g
  unfold eqM2g at md
  apply (mul_right_injective₀ (by norm_num : (2:F) ≠ 0))
  linear_combination diff-hh+(p+m)*hp-(2*p-2)*md

theorem flowG2g (sq : s^2 = -4*a^2) (na : a ≠ 0) (ns : s ≠ 0)
    (hp : 4*g-e*p+8*m*p-8*m+4*q=0)
    (hh : 4*i-(4*Q-3*e*p^2+4*e*p-e*q+8*e+16*m*p^2+4*m*q-16*m+16*p^3+32*p^2+28*p*q+16*q)=0)
    (hg : respTopG2g a s p (q+2*p^2) (Q+7*p*q+6*p^3) 1 d g i +
        l*(8*a^4*t*(115*p+2*(q+2*p^2)-15*p^2))=0)
    (hm : m=p+d) (he : e=s*t*l) (hq : eqQ2g p m e q Q=0) :
    eqB2g p m e q=0 := by
  subst m e
  unfold eqQ2g at hq
  unfold respTopG2g at hg
  unfold eqB2g
  apply (mul_right_injective₀ (show -6*a^2*s ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) ns))
  linear_combination hg-2*a^2*t*l*(115*p+2*(q+2*p^2)-15*p^2)*sq -
    a^2*s*((12*(q+2*p^2)+78*p-122)*hp + (6*p+52)*hh + (6*(p+d)+56)*hq)

end QSR.Integration.Ord.AxisField.Lower
