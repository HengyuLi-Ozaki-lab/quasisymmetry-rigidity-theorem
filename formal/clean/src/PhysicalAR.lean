import DynamicsAR
import ReadAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP


variable {F : Type} [_root_.Field F] [CharZero F]
variable {e p z E y Q M U t w L J x y₁ r f g m₁ q₁ : F}

theorem cutH (ne : e≠0)
    (pm : eqM2g p z E M/e=mu z t w L+e*r)
    (dm1 : md p z E y M U/e=dm z t w L+e*m₁)
    (hh : rawH p z E y Q M U/e=MixedAK.h0 z t w L+e*f) :
    (eqQ2g p z E y Q/e-qu z t)/e=(f+m₁+(z+4)*r)/2 := by
  rw [div_eq_iff ne,sub_eq_iff_eq_add,div_eq_iff ne]
  rw [div_eq_iff ne] at pm dm1 hh
  unfold rawH MixedAK.h0 at hh
  linear_combination (hh+dm1+(z+4)*pm)/2

theorem cutG (ne : e≠0)
    (px : p= -2+e*x) (vy : y=e*y₁)
    (pm : eqM2g p z E M/e=mu z t w L+e*r)
    (hh : rawH p z E y Q M U/e=MixedAK.h0 z t w L+e*f)
    (hg : rawG p z E y Q M U/e=MixedAK.b0 z t w L J+e*g)
    (hq : eqQ2g p z E y Q/e=qu z t+e*q₁) :
    (eqB2g p z E y/e-bu z t w L J)/e=flowB z t w L x y₁ r f g q₁ e := by
  rw [div_eq_iff ne,sub_eq_iff_eq_add,div_eq_iff ne]
  rw [div_eq_iff ne] at pm hh hg hq
  unfold rawG MixedAK.b0 at hg
  unfold rawH MixedAK.h0 at hh
  unfold flowB MixedAK.h0
  subst p y
  linear_combination (-hg+(12*(e*y₁)+18*(-2+e*x)^2+14*(-2+e*x)-226)*pm
    -(40+6*e*x)*hh+(6*z+56)*hq)/6

theorem centered {k v a : F} (ne : e≠0) (h : (k-v)/e=a) :
    k=v+e*a := by
  rw [div_eq_iff ne] at h
  linear_combination h

theorem centerZ (ne : e≠0) {Z ξ : F}
    (he : E=4*z+4*z^2*(e*ξ))
    (hm : eqM2g p z E Z/e=mu z t w L+e*r) :
    (Z-z*(2-z))/e=z^2*ξ*p+(mu z t w L+e*r)/4 := by
  rw [div_eq_iff ne] at hm ⊢
  unfold eqM2g at hm
  subst E
  linear_combination hm/4

end QSR.Integration.Ord.AxisField.Lower.JointAR
