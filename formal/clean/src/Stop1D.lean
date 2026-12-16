import Dif1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

variable {a c l D F N w t f y U : ResidueField O}

theorem stop (co : ConstantsIn O) (g : LogW1e h O 1)
    (pa : Pair74 h O 1 1 a 0) (pc : Pair74 h O 1 1 c 0) (pl : Pair74 h O 1 1 l 0)
    (pD : Pair74 h O 1 1 D 0) (pF : Pair74 h O 1 1 F 0) (pN : Pair74 h O 1 1 N 0)
    (pw : Pair74 h O 1 1 w (-(w^2+c))) (pt : Pair74 h O 1 1 t f)
    (pf : Pair74 h O 1 1 f (w*f+F*(w^2+c)))
    (py : Pair74 h O 1 1 y (-w*y-a*(l-2*t)-rad a c l D F w t f))
    (ey : y=adj c l D F N w t f / w)
    (nQ : w^2+c≠0) (nc : c≠0) (nw : w≠0) :
    F=0 ∧ f=0 ∧ a*D=c*(2*c*t^2-c*t*l-2*a*t+2*a*l) ∧
    2*D*t+N+2*c*t^2-4*c*t*l=0 ∧ y= -(t^2)*w := by
  letI : CharZero (ResidueField O) := co.characteristic
  have m : pJ c l D F N w t f=c*w*y := by
    rw [←momentIdentity _ _ _ _ _ _ _ nc,mul_assoc,ey,mul_div_cancel₀ _ nw]
  have q := difpJ pc pl pD pF pN pw pt pf
  rw [m] at q
  have b := q.uniqueLogW1e g ((pc.times pw).times py)
  have e : w*dJ c l D F w t f+(2*w^2+c)*pJ c l D F N w t f+
      w^2*(c*a*(l-2*t)+pR a c l D F w t f)=0 := by
    linear_combination w*b+(2*w^2+c)*m-w^2*(radicalIdentity a l D F w t f nc)
  let v := w*(f+F*w/2)
  let U := c*t+v
  have u : Pair74 h O 1 1 U 0 := by
    convert (pc.times pt).add (closed co pc pF pw pf) using 1
    ring
  have d := obstruction _ _ _ _ _ _ _ _ _ v U rfl rfl e
  obtain ⟨eF,ef,er,es⟩ := constant co g pc pF (difcoefL pa pc pl pD pF u)
    (difcoefM co pc pl pF u) (difcoefR co pa pc pl pD pF pN u) (difcoefS pc pl pD pF pN u)
    pw pf nQ nc nw rfl d
  have uz : U=c*t := by simp [U,v,ef,eF]
  unfold coefR at er
  unfold coefS at es
  rw [uz,eF] at er es
  have z : 2*D*t+N+2*c*t^2-4*c*t*l=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nc)
    linear_combination es
  refine ⟨eF,ef,?_,z,?_⟩
  · linear_combination -er+2*c*z
  apply mul_left_cancel₀ (mul_ne_zero nc nw)
  unfold pJ at m
  rw [ef,eF] at m
  linear_combination -m+c*z

end QSR.Integration.Ord.AxisField.Lower.Bounded1
