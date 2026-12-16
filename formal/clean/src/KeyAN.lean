import FirstOrderAL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SingleAN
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
variable {F : Type} [_root_.Field F]


open First2y
noncomputable def invariant (z n t w L : F) :=
  (z+16*n*L-(1+2/n)*t+10*w)/(n*w)

theorem constant {z L : ResidueField O} (hn : n≠0) (hw : w≠0)
    (dn : Pair74 h O η 1 n ((2-n)*n))
    (dt : Pair74 h O η 1 t (4*t)) (dw : Pair74 h O η 1 w 0)
    (dl : Pair74 h O η 1 L (-8*L))
    (dz : Pair74 h O η 1 z ((2-n)*z-mu n t w L)) :
    Pair74 h O η 1 (invariant z n t w L) 0 := by
  have pn := CubicI.pn h O η
  have pp := (((dz.add (((pn 16).times dn).times dl)).add
    (negPair74 (((pn 1).add (divPair79 (pn 2) dn hn)).times dt))).add ((pn 10).times dw))
  convert divPair79 pp (dn.times dw) (mul_ne_zero hn hw) using 1
  · unfold invariant;norm_num;ring
  · unfold mu;norm_num;field_simp <;> ring

theorem collapse (co : ConstantsIn O) (g : Tangent69 h O η)
    {j : ResidueField O} (hn : n≠0) (dn : Pair74 h O η 1 n ((2-n)*n))
    (dj : Pair74 h O η 1 j 0) (key : (41-16*n)*(19*j-16)=9*(n+1)) :
    n=2 ∧ j=1 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have pn := CubicI.pn h O η
  have law : Pair74 h O η 1 ((41-16*n)*(19*j-16)-9*(n+1))
      (((2-n)*n)*(-16*(19*j-16)-9)) := by
    convert ((((pn 41).add (negPair74 ((pn 16).times dn))).times
      (((pn 19).times dj).add (negPair74 (pn 16)))).add
      (negPair74 ((pn 9).times (dn.add (pn 1))))) using 1 <;> norm_num <;> ring
  have z := law.zero g (sub_eq_zero.mpr key)
  have d : n=2 := by
    by_contra h0
    have f := (mul_eq_zero.mp z).resolve_left (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h0)) hn)
    have neq : (513:ResidueField O) = 0 := by
      linear_combination -16*key-(41-16*n)*f
    norm_num at neq
  subst n
  exact ⟨rfl,by linear_combination key / 171⟩

theorem normalize [CharZero F] (n t w s z : F) (hn : n≠0) (nt : t≠0) (hw : w≠0) :
    C11 n t*(4*n*z/t-64*s*n^2/t^3)+C02 n w t (-s/2)=0 ↔
    (41-16*n)*(19*invariant z n t w (s/t^2)-16)=9*(n+1) := by
  have e : C11 n t*(4*n*z/t-64*s*n^2/t^3)+C02 n w t (-s/2) =
      (131072*n^8*w/(19*t^3))*((41-16*n)*(19*invariant z n t w (s/t^2)-16)-9*(n+1)) := by
    have h : 4*n*z/t-64*s*n^2/t^3-Hstar n w t (-s/2)=
        4*n^2*w/(19*t)*(19*invariant z n t w (s/t^2)-16) := by
      unfold Hstar invariant
      simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
      generalize ht : t⁻¹ = T
      generalize hu : n⁻¹ = N
      generalize hv : w⁻¹ = W
      have ft : t*T=1 := ht ▸ mul_inv_cancel₀ nt
      have fu : n*N=1 := hu ▸ mul_inv_cancel₀ hn
      have fv : w*W=1 := hv ▸ mul_inv_cancel₀ hw
      let A := 4*n*T*(z+16*n*s*T^2+10*w)
      let u := n*N
      let p := w*W
      linear_combination (-A+4*n+8*(u+1))*fu + (-A*u+4*n*u+8*u^2)*fv +
        (4*n*u*p+8*u^2*p)*ft
    rw [show C11 n t*(4*n*z/t-64*s*n^2/t^3)+C02 n w t (-s/2) =
      C11 n t*(4*n*z/t-64*s*n^2/t^3-Hstar n w t (-s/2)) -
      1179648*n^8*(n+1)*w/(19*t^3) by unfold C02; ring,h]
    unfold C11
    ring
  rw [e,mul_eq_zero,or_iff_right (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hw) (mul_ne_zero (by norm_num) (pow_ne_zero _ nt))),sub_eq_zero]

end QSR.Integration.Ord.AxisField.Lower.SingleAN
