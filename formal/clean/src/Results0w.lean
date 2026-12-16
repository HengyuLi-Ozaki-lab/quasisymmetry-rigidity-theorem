import Fiber0w

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}


theorem mapFill {M N : Type} (φ : M → N) (a b l p q r w x d e t f j o : M) :
    (fun i => φ (fill a b l p q r w x d e t f j o i)) =
      fill (φ a) (φ b) (φ l) (φ p) (φ q) (φ r) (φ w) (φ x)
        (φ d) (φ e) (φ t) (φ f) (φ j) (φ o) := by
  funext i
  simp only [fill,apply_ite φ]

variable {F : Type} [Field F]
variable (a b l p q r w x t : F)

theorem read_target (d e : F) :
    target.read (fill a b l p q r w x d e t 0 0 0) = 144*a^3*(16*x-7*w)*(3*x-2*w)*(x-w)^2 := by
  have z : target.read (fill a b l p q r w x d e t 0 0 0) = ((((144:ℕ):F)*(a^3))*(((x+((-((1:ℕ):F))*w))^2)*((((-((7:ℕ):F))*w)+(((16:ℕ):F)*x))*(((-((2:ℕ):F))*w)+(((3:ℕ):F)*x))))) := rfl
  rw [z]
  push_cast
  ring

theorem read_unitSq (d e : F) :
    unitSq.read (fill a b l p q r w x d e t 0 0 0) = w^2+a*b := by
  have z : unitSq.read (fill a b l p q r w x d e t 0 0 0) = ((w^2)+(a*b)) := rfl
  rw [z]

theorem read_linearR (d e : F) :
    linearR.read (fill a b l p q r w x d e t 0 0 0) = b*(a*p-b*r-q*w)+2*w*x+2*t^2*w*(4*x-w) := by
  have z : linearR.read (fill a b l p q r w x d e t 0 0 0) = ((b*((a*p)+(((-((1:ℕ):F))*(b*r))+((-((1:ℕ):F))*(q*w)))))+((((2:ℕ):F)*(w*x))+((((2:ℕ):F)*w)*((t^2)*(((-((1:ℕ):F))*w)+(((4:ℕ):F)*x)))))) := rfl
  rw [z]
  push_cast
  ring

theorem read_linearH (d e : F) :
    linearH.read (fill a b l p q r w x d e t 0 0 0) = 2*t^2*w+9*x-4*w := by
  have z : linearH.read (fill a b l p q r w x d e t 0 0 0) = (((-((4:ℕ):F))*w)+((((9:ℕ):F)*x)+(((2:ℕ):F)*(w*(t^2))))) := rfl
  rw [z]
  push_cast
  ring

theorem read_pure (d e : F) :
    pure.read (fill a b l p q r w x d e t 0 0 0) = 12*a^2*compact a b l p q r w x := by
  have z : pure.read (fill a b l p q r w x d e t 0 0 0) = (((((((96:ℕ):F)*((a^3)*(w^3)))+(((192:ℕ):F)*((a^3)*(x^3))))+((((-((336:ℕ):F))*w)*((a^3)*(x^2)))+((((-((144:ℕ):F))*b)*(x*(a^4)))+(((-((48:ℕ):F))*x)*((a^3)*(w^2))))))+((((((36:ℕ):F)*q)*((a^4)*(b^2)))+((((144:ℕ):F)*p)*((a^3)*(w^3))))+(((((192:ℕ):F)*b)*(w*(a^4)))+((((-((72:ℕ):F))*b)*(r*((a^2)*(w^3))))+(((-((48:ℕ):F))*p)*(x*((a^3)*(w^2))))))))+((((((-((48:ℕ):F))*r)*(x*((a^3)*(b^2))))+(((-((36:ℕ):F))*b)*(l*((a^3)*(w^3)))))+((((-((36:ℕ):F))*l)*(w*((a^4)*(b^2))))+(((((12:ℕ):F)*l)*(x*((a^4)*(b^2))))+((((24:ℕ):F)*b)*(p*(x*(a^4)))))))+((((((72:ℕ):F)*r)*(w*((a^3)*(b^2))))+((((180:ℕ):F)*b)*(q*((a^3)*(w^2)))))+((((-((72:ℕ):F))*(b*q))*(w*(x*(a^3))))+(((((12:ℕ):F)*(b*l))*(x*((a^3)*(w^2))))+((((24:ℕ):F)*(b*r))*(x*((a^2)*(w^2))))))))) := rfl
  rw [z]
  unfold compact
  push_cast
  ring

theorem stationaryForm (d e : F) :
    (fun i => (stationarySub i).read (fill a b l p q r w x d e t 0 0 0)) =
       fill a b l p q r w x 0 0 t (t*x) (t*x^2) (t*x^3) := by
  unfold stationarySub
  erw [mapFill (fun m : Expr68 => m.read (fill a b l p q r w x d e t 0 0 0))]
  change fill a b l p q r w x ((0:ℕ):F) ((0:ℕ):F) t (t*x) (t*x^2) (t*x^3) = _
  rw [Nat.cast_zero]

theorem tinyForm (d e : F) :
    (fun i => (tinySub i).read (fill a b l p q r w x d e t 0 0 0)) =
       fill a b l p q r w x d e 0 0 0 0 := by
  unfold tinySub
  erw [mapFill (fun m : Expr68 => m.read (fill a b l p q r w x d e t 0 0 0))]
  change fill a b l p q r w x d e ((0:ℕ):F) ((0:ℕ):F) ((0:ℕ):F) ((0:ℕ):F) = _
  rw [Nat.cast_zero]

theorem zeroMode [CharZero F] (d e : F) :
    allShape a b l p q r w x d e 0 0 0 0 = 12*a^2*compact a b l p q r w x := by
  have eq := expr_equal68 (fill a b l p q r w x d e 0 0 0 0) _ _ _ byTiny
  rw [tinyForm,read_pure] at eq
  exact eq

theorem stationaryMode [CharZero F]
    (sq : w^2= -(a*b)) (ev : b*(a*p-b*r-q*w)+2*w*x+2*t^2*w*(4*x-w)=0)
    (od : 2*t^2*w+9*x-4*w=0)
    (fo : allShape a b l p q r w x 0 0 t (t*x) (t*x^2) (t*x^3) = 0) :
    w^2*(144*a^3*(16*x-7*w)*(3*x-2*w)*(x-w)^2) = 0 := by
  let σ := fill a b l p q r w x 0 0 t 0 0 0
  have eq := expr_equal68 (fill a b l p q r w x 0 0 t 0 0 0) _ _ _ byStationary
  rw [stationaryForm] at eq
  change w^3*allShape a b l p q r w x 0 0 t (t*x) (t*x^2) (t*x^3) =
    w^2 * target.read σ + certSq.read σ * unitSq.read σ +
      (certR.read σ * linearR.read σ + certH.read σ * linearH.read σ) at eq
  dsimp only [σ] at eq
  rw [fo,read_target,read_unitSq,read_linearR,read_linearH,ev,od,
    show w^2+a*b=0 from eq_neg_iff_add_eq_zero.mp sq] at eq
  simpa only [mul_zero,add_zero] using eq.symm

end QSR.Integration.Ord.AxisField.Lower.Fast0w
