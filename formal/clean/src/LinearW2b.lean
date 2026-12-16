import ObsDataW2b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 360000000
set_option maxRecDepth 54000


variable {F : Type} [Field F] {a z p c q e Q E : F}

private theorem identityW2b (a z p c q e Q E : F) :
    let A := a^2
    let B := z^2
    let N := A+B
    B*N*derivW2b a z p c q e Q +
      B*(2*c*(B-A)+p*(10*B+14*A)+5*N)*quadraticW2b a z p c q+
      B^2*N*(leadW2b a z p c*q+freeW2b a z p c) =
    (N*partCW2b a z p c q+B*(-3*c+5*p+4)*partQW2b a z p c q)*radialW2b a z p c q e
      +B*partQW2b a z p c q*(rateW2b a z p c q e Q E-B*angleW2b p c q e Q E) := by
  dsimp only
  unfold derivW2b quadraticW2b linearW2b constantW2b leadW2b freeW2b partCW2b partQW2b
    radialW2b rateW2b angleW2b
  ring

noncomputable def velocityW2b (a z p c : F) :=
  let L := leadW2b a z p c
  let C := freeW2b a z p c
  a^4*(a^2+z^2)^2*C^2 - linearW2b a z p c*C*L + constantW2b a z p c*L^2

theorem obstructionW2b (nz : z≠0) (nn : a^2+z^2≠0)
    (rp : radialW2b a z p c q e=0) (dr : rateW2b a z p c q e Q E=0)
    (ang : angleW2b p c q e Q E=0) (root : quadraticW2b a z p c q=0)
    (diff : derivW2b a z p c q e Q=0) :
    leadW2b a z p c*q+freeW2b a z p c=0 ∧ velocityW2b a z p c=0 := by
  have k := identityW2b a z p c q e Q E
  dsimp only at k
  rw [rp,dr,ang,root,diff] at k
  have lin : leadW2b a z p c*q+freeW2b a z p c=0 := by
    apply (mul_eq_zero.mp (_ : (z^2)^2*(a^2+z^2)*(leadW2b a z p c*q+freeW2b a z p c)=0)).resolve_left
      (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 nz)) nn)
    linear_combination k
  refine ⟨lin,?_⟩
  have cf : freeW2b a z p c = -(leadW2b a z p c*q) := by linear_combination lin
  unfold velocityW2b
  dsimp only
  rw [cf]
  unfold quadraticW2b at root
  linear_combination (leadW2b a z p c)^2*root

theorem velocity_valueW2b : velocityW2b (1:ℚ) 2 0 1 = -9380039840 := by
  norm_num [velocityW2b,leadW2b,freeW2b,linearW2b,constantW2b]

end QSR.Integration.Ord.AxisField.Lower

