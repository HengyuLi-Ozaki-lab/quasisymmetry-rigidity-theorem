import PairGe
import MethodGf
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGf
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


section

variable {y U V : ℂ}

theorem frac_two (q : ℚ) (e : y=(q:ℂ)*(2/3)) (p : 0<q) (d : 2*q≤1)
    (r : -4*(y-3)*(-9*U+12*V*y-10*V)/3=0)
    (h : 4*(-27*U*y-9*U+21*V*y^2-11*V*y+4*V)/3=0)
    (n : U≠0 ∨ V≠0) : False := by
  have e₁ : y=((q*(2/3):ℚ):ℂ) := by push_cast;exact e
  have u : 15*y^2-7*y-14=0 := by
    have y3 : y-3≠0 := by rw [e₁];exact_mod_cast (by linarith : q*(2/3)-3≠0)
    have a : -9*U+(12*y-10)*V=0 := by
      apply mul_left_cancel₀ (show -4*(y-3)≠0 from mul_ne_zero (by norm_num) y3)
      linear_combination 3*r
    have b : (-27*y-9)*U+(21*y^2-11*y+4)*V=0 := by
      linear_combination 3*h/4
    have l := FastGe.pair a b n
    linear_combination l/9
  rw [e₁] at u
  have a : 15*(q*(2/3))^2-7*(q*(2/3))-14=0 := by exact_mod_cast u
  nlinarith

theorem frac_seven (q : ℚ) (e : y=(q:ℂ)*(7/16)) (p : 0<q) (d : 2*q≤1)
    (r : (y-3)*(-72*U+8*V*y-3*V)/16=0)
    (h : -(96*U*y+648*U+160*V*y^2-132*V*y+9*V)/32=0)
    (n : U≠0 ∨ V≠0) : False := by
  have e₁ : y=((q*(7/16):ℚ):ℂ) := by push_cast;exact e
  have u : (16*y-9)*(16*y+3)=0 := by
    have y3 : y-3≠0 := by rw [e₁];exact_mod_cast (by linarith : q*(7/16)-3≠0)
    have a : -72*U+(8*y-3)*V=0 := by
      apply mul_left_cancel₀ y3
      linear_combination 16*r
    have b : (96*y+648)*U+(160*y^2-132*y+9)*V=0 := by
      linear_combination -32*h
    have l := FastGe.pair a b n
    linear_combination -l/48
  rw [e₁] at u
  have a : (16*(q*(7/16))-9)*(16*(q*(7/16))+3)=0 := by exact_mod_cast u
  rcases mul_eq_zero.mp a with a|a <;> linarith

variable {F M L C : ℂ}

theorem impossible
    (s : 40*F-24*M+(-46)^2-128*(-46)-620=0)
    (j : -48*(F+6)=0)
    (r : -2*(14*L+126*U+28*V-1305)/9=0)
    (h : 2*(F+M-18*U+4*V+12)=0)
    (g : -16*(63*F*L-3726*F+644*L^2+63*L*M+4662*L*U+1540*L*V-34522*L-
      3726*M+288378*U+34924*V-2344986)/27=0) : False := by
  have a : (10448:ℂ)=0 := by
    linear_combination g+2*s+8*j/3-16*(23*L+884)*r/3+8*(7*L-405)*h/3
  norm_num at a

theorem unique
    (s : 40*F-24*M+(-175/16)^2-128*(-175/16)-620=0)
    (j : -3*(4096*F-24363)/256=0)
    (r : -(1025*L-295200*U+2050*V+68144)/25600=0)
    (h : (25600*F+36025*L+25600*M-276000*U+7250*V-617691)/12800=0)
    (p : 3*(171000*C+149504*F-280925*L+149504*M+11436000*U+434900*V-5687980)/102400=0)
    (g : -3*(524800*F*L+25804800*F+664200*L^2+524800*L*M+15744000*L*U+
      14005007*L+25804800*M+466834800*U-13161375*V-805415928)/3276800=0) :
    F=24363/4096 ∧ M=582425/12288 ∧
    L= -4800853970461/242185917600 ∧ C= -11579447152388107/184061297376000 := by
  have d : -(242185917600*L+4800853970461)/2686976000=0 := by
    linear_combination g-28679*s/10240-28679*j/7680+3*(5945*L-12916)*r/10496+3*(205*L-18599)*h/2560
  have f : 3*(4487040000*C-95063551200*L-1602162401027)/2686976000=0 := by
    linear_combination p-144951*s/51200-48317*j/12800-1014717*r/10496-92577*h/2560
  have d0 : L= -4800853970461/242185917600 := by
    linear_combination -2686976000*d/242185917600
  refine ⟨?_,?_,d0,?_⟩
  · linear_combination -j/48
  · linear_combination -s/24-5*j/144
  · rw [d0] at f
    linear_combination 2686976000*f/13461120000

end

end QSR.Integration.Ord.AxisField.Lower.FastGf
