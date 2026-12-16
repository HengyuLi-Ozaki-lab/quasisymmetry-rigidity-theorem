import DataW2d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 460000000
set_option maxRecDepth 54000


variable {F : Type} [Field F] {a z r p c q e Q E : F}

theorem realW2d (na : a≠0) (ratio : z^2=a^2*r)
    (rad : radialW2b a z p c q e=0)
    (dr : rateW2b a z p c q e Q E=0) (ang : angleW2b p c q e Q E=0)
    (root : quadraticW2b a z p c q=0)
    (lin : leadW2b a z p c*q+freeW2b a z p c=0) :
    r*e=ecW2d r p c q ∧ (1+r)*Q=qcW2d r p c q ∧
    row0W2d r p c q=0 ∧ row1W2d r p c q=0 := by
  have z4 : z^4 = (a^2*r)^2 := by rw [← ratio];ring
  have z6 : z^6 = (a^2*r)^3 := by rw [← ratio];ring
  have z8 : z^8 = (a^2*r)^4 := by rw [← ratio];ring
  unfold radialW2b at rad
  unfold rateW2b at dr
  unfold angleW2b at ang
  rw [ratio] at rad dr
  refine ⟨?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 na)
    unfold ecW2d
    linear_combination rad
  · apply mul_left_cancel₀ (pow_ne_zero 2 na)
    unfold qcW2d
    linear_combination dr-a^2*r*ang-(3*c-5*p-4)*rad
  · apply mul_left_cancel₀ (pow_ne_zero 8 na)
    unfold quadraticW2b constantW2b linearW2b at root
    simp only [ratio,z4,z6,z8] at root
    unfold row0W2d
    linear_combination root
  · apply mul_left_cancel₀ (pow_ne_zero 6 na)
    unfold leadW2b freeW2b at lin
    simp only [ratio,z4,z6,z8] at lin
    unfold row1W2d
    linear_combination lin

theorem nextW2d (nr : r≠0) (ec : r*e=ecW2d r p c q)
    (qc : (1+r)*Q=qcW2d r p c q)
    (root : row0W2d r p c q=0) (d : derivative1W2d r p c q e Q=0) :
    row2W2d r p c q=0 := by
  have k : r*(1+r)*derivative1W2d r p c q e Q = r*row2W2d r p c q+
      (1+r)*(16*p-24*r+23)*row0W2d r p c q+
      (1+r)*dc1W2d r p c q*(r*e-ecW2d r p c q)+
      r*dq1W2d r p c q*((1+r)*Q-qcW2d r p c q) := by
    unfold derivative1W2d row2W2d row0W2d dc1W2d dq1W2d ecW2d qcW2d
    ring
  rw [d,ec,qc,root] at k
  apply mul_left_cancel₀ nr
  linear_combination -k


end QSR.Integration.Ord.AxisField.Lower

