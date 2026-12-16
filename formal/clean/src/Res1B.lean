import Beam1B
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack EulerAV
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 184000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

theorem proj_resultant {F : Type} [_root_.Field F] (a b d e f g u : F)
    (p : a*u^2+b*u+d=0) (p' : e*u^2+f*u+g=0) :
    d*(a*f-e*b)^2-b*(a*f-e*b)*(a*g-e*d)+a*(a*g-e*d)^2=0 := by
  have L : (a*f-e*b)*u+(a*g-e*d)=0 := by linear_combination a*p'-e*p
  have t : a*g-e*d= -((a*f-e*b)*u) := by linear_combination L
  rw [t]
  linear_combination (a*f-e*b)^2*p

variable {L M R S F z Q v : ResidueField O}

theorem elim (co : ConstantsIn O) (g : LogW1e h O η)
    (hc : Eigen h O η 0 c) (hF : Eigen h O η 0 F)
    (hL : Eigen h O η 0 L) (hM : Eigen h O η 0 M)
    (hR : Eigen h O η 0 R) (hS : Eigen h O η 0 S)
    (hQ : Eigen h O η 1 Q) (nQ : Q≠0) (nc : c≠0) (iz : z=Q-c)
    (p : (18*z-6*c)*v^2+(-2*F*z^2+L*z)*v+(F*M*z^2+R*z+S)=0)
    (p' : (z*72*Q+4*c*(18*z-6*c))*v^2+
      (z*(-16*F*z*Q+4*L*Q)+2*c*(-2*F*z^2+L*z)-2*c*F*z*(18*z-6*c))*v+
      (z*(8*F*M*z*Q+4*R*Q)-c*F*z*(-2*F*z^2+L*z))=0) :
    F=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hz : Beam h O η 1 z Q := iz.symm ▸ (ray hQ).subLow (ray hc) (by decide)
  have n (i : ℕ) [i.AtLeastTwo] := ray (Eigen.lit h O η i)
  have f := ray hF
  have t := ray hc
  have q := ray hQ
  have l := ray hL
  have m := ray hM
  have r := ray hR
  have s := ray hS
  have a := ((n 18).mul hz).subLow ((n 6).mul t) (by decide)
  have b := (((n 2).neg.mul f).mul (hz.pow 2)).addLow (l.mul hz) (by decide)
  have d := (((f.mul m).mul (hz.pow 2)).addLow (r.mul hz) (by decide)).addLow s (by decide)
  have a1 := ((hz.mul (n 72)).mul q).addLow (((n 4).mul t).mul a) (by decide)
  have b1 := ((hz.mul (((((n 16).neg.mul f).mul hz).mul q).addLow
    (((n 4).mul l).mul q) (by decide))).addLow (((n 2).mul t).mul b) (by decide)).subLow
    (((((n 2).mul t).mul f).mul hz).mul a) (by decide)
  have d1 := (hz.mul ((((((n 8).mul f).mul m).mul hz).mul q).addLow
    (((n 4).mul r).mul q) (by decide))).minus ((((t.mul f).mul hz).mul b))
  have E := (a.mul b1).minus (a1.mul b)
  have D := (a.mul d1).minus (a1.mul d)
  have H := ((d.mul (E.pow 2)).minus ((b.mul E).mul D)).addLow (a.mul (D.pow 2)) (by decide)
  have e := H.void co g (proj_resultant _ _ _ _ _ _ _ p p')
  have v0 : -10368*c*F^4*Q^10=0 := by linear_combination e
  by_contra nf
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nc) (pow_ne_zero _ nf))
    (pow_ne_zero _ nQ) v0

end QSR.Integration.Ord.AxisField.Lower.Bounded1
