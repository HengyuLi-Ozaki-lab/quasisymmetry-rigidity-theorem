import Final0t
import ScreenZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0u
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack FaceZ Time0t Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 360000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {x y w : ResidueField O}

variable {F : Type} [Field F] [CharZero F]
theorem noFast {c w x y : F} (nw : w≠0) (q : w^2= -c)
    (f : 4*w*x-4*w^2+2*c+8*(0+y^2)+(20*w-16*x)*y+8*y^2=0)
    (g : 26*w*y-(10*w^2+2*c)=0)
    (r : ℚ) (pr : 0<r) (rate : x-y= -(r:F)*x) : False := by
  have yy : 13*y=4*w := by
    apply mul_left_cancel₀ nw
    linear_combination g/2 + q
  have xx : 26*x=47*w := by
    apply mul_left_cancel₀ nw
    linear_combination (-169/6)*f + (13/6)*(16*y+324*w/13-16*x)*yy + (169/3)*q
  have z : (39+47*(r:F))*w=0 := by linear_combination 26*rate-(1+(r:F))*xx+2*yy
  have t : (39+47*r:ℚ) ≠ 0 := by positivity
  have t' : 39+47*(r:F) ≠ 0 := by exact_mod_cast t
  exact mul_ne_zero t' nw z

theorem slowRate {x y w : F} (nw : w≠0)
    (p : y^2-(2*x-w)*y-4*w^2+12*w*x-8*x^2=0)
    (a b : ℚ) (pa : 0<a) (pb : 0<b)
    (e : -y= -(a:F)*x) (f : y-x= -(b:F)*x) :
    x≠0 ∧ 0<a ∧ a<1 ∧ y=(a:F)*x := by
  have yy : y=(a:F)*x := by linear_combination -e
  have nx : x≠0 := by
    intro z
    rw [yy,z] at p
    have u : w^2=0 := by linear_combination -p/4
    exact nw (pow_eq_zero u)
  have eq : (a:F)+b=1 := by
    apply mul_right_cancel₀ nx
    linear_combination e+f
  have q : a+b=1 := by exact_mod_cast eq
  exact ⟨nx,pa,by linarith,yy⟩

end QSR.Integration.Ord.AxisField.Lower.Time0u
