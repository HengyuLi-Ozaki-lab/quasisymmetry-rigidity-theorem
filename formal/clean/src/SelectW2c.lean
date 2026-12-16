import DataW2c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000


variable {F : Type} [Field F] {a z r c p q e : F}

theorem selectW2c (na : a≠0) (ratio : z^2=a^2*r) (nn : 1+r≠0)
    (hp : p+r*c=0) (rad : radialW2b a z p c q e=0)
    (root : quadraticW2b a z p c q=0)
    (lin : leadW2b a z p c*q+freeW2b a z p c=0) :
    r*e+2*c^2*r*(1+r)+q=0 ∧
    slopeW2c r c*q+baseW2c r c=0 ∧
    (r*(c^2+4*c+2)-2)*auxW2c r c=0 := by
  have pp : p = -r*c := by linear_combination hp
  have z4 : z^4 = (a^2*r)^2 := by rw [← ratio];ring
  have z6 : z^6 = (a^2*r)^3 := by rw [← ratio];ring
  have z8 : z^8 = (a^2*r)^4 := by rw [← ratio];ring
  have p2 : r*e+2*c^2*r*(1+r)+q=0 := by
    unfold radialW2b at rad
    rw [pp,ratio] at rad
    apply (mul_eq_zero.mp (_ : a^2*(r*e+2*c^2*r*(1+r)+q)=0)).resolve_left (pow_ne_zero 2 na)
    linear_combination rad
  have l : slopeW2c r c*q+baseW2c r c=0 := by
    apply (mul_eq_zero.mp (_ : a^6*(1+r)^2*(slopeW2c r c*q+baseW2c r c)=0)).resolve_left
      (mul_ne_zero (pow_ne_zero 6 na) (pow_ne_zero 2 nn))
    unfold leadW2b freeW2b at lin
    simp only [pp,ratio,z4,z6,z8] at lin
    unfold slopeW2c baseW2c
    linear_combination lin
  have f : q^2+linW2c r c*q+freeW2c r c=0 := by
    apply (mul_eq_zero.mp (_ : a^8*(1+r)^2*(q^2+linW2c r c*q+freeW2c r c)=0)).resolve_left
      (mul_ne_zero (pow_ne_zero 8 na) (pow_ne_zero 2 nn))
    unfold quadraticW2b constantW2b linearW2b at root
    simp only [pp,ratio,z4,z6,z8] at root
    unfold linW2c freeW2c
    linear_combination root
  refine ⟨p2,l,?_⟩
  have fac : (r*(c^2+4*c+2)-2)*auxW2c r c =
      baseW2c r c^2-linW2c r c*slopeW2c r c*baseW2c r c+freeW2c r c*slopeW2c r c^2 := by
    unfold auxW2c baseW2c linW2c freeW2c slopeW2c
    ring
  rw [fac]
  linear_combination (slopeW2c r c)^2*f+
    (baseW2c r c-slopeW2c r c*q-linW2c r c*slopeW2c r c)*l

theorem residualW2c (p2 : r*e+2*c^2*r*(1+r)+q=0)
    (l : slopeW2c r c*q+baseW2c r c=0) (d : rateW2c r c e=0) : testW2c r c=0 := by
  let t := 6*c^5*r^3+320*c^4*r^4+170*c^4*r^3+1536*c^3*r^4
    -308*c^3*r^3-308*c^3*r^2+1824*c^2*r^4-4170*c^2*r^3
    -858*c^2*r^2+192*c*r^4-5432*c*r^3+2040*c*r^2
    +272*c*r+4*r^4-40*r^3+4076*r^2+184*r
  have idt : testW2c r c = slopeW2c r c*r*rateW2c r c e+
      t*(slopeW2c r c*q+baseW2c r c-slopeW2c r c*(r*e+2*c^2*r*(1+r)+q)) := by
    unfold testW2c slopeW2c rateW2c baseW2c t
    ring
  rw [idt,p2,l,d]
  ring


end QSR.Integration.Ord.AxisField.Lower

