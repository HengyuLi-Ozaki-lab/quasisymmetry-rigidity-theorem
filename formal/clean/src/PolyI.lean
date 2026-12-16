import BoundI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ScaleI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


variable {F : Type} [_root_.Field F]

noncomputable def f (z : F) := -8*z^2 - 96*z + 96
noncomputable def j (z : F) := 4*z^2 + 24*z - 48
noncomputable def lin (z x y d : F) := f z*x+j z*y-72*d
noncomputable def u2 (z : F) := 24*z^3 + 80*z^2 - 480*z + 384
noncomputable def v2 (z : F) := -12*z^3 - 16*z^2 + 144*z - 192
noncomputable def adv (z x y d : F) := u2 z*x+v2 z*y-72*(4-z)*d
noncomputable def slow (z x y : F) := (2*z-8)*x+(6-z)*y
noncomputable def err (z x y d : F) := eqB2g (x-2) z (d+4*z) y - lin z x y d

theorem splitB (z x y d : F) :
    err z x y d =
    x*x*(4*z^2-4*z*x+40*z+8*x^2-80*x+112) +
    x*y*(-4*z+16*x-72) + y*y*8 +
    d*x*(-z*x+4*z-x^2+2*x-y+20) + d*y*(-z+2) := by
  unfold err eqB2g lin f j
  ring

theorem splitQ (z x y d dy : F) :
    eqQ2g (x-2) z (d+4*z) y dy - 4*(dy-slow z x y) =
    x*x*(4*z+8*x-32)+x*y*16+d*x*(4-x)-d*y := by
  unfold eqQ2g slow
  ring

theorem splitM (z x d dz : F) :
    eqM2g (x-2) z (d+4*z) dz = 4*(dz-(2-z)*z)-d*(x-2) := by
  unfold eqM2g
  ring

theorem lin_id (z x y d : F) :
    v2 z*lin z x y d - j z*adv z x y d =
      (192*z^2*(z+1))*(2*z*x+3*d) := by
  unfold lin adv f j u2 v2
  ring

theorem adv_id (z x y d : F) :
    f z*adv z x y d - u2 z*lin z x y d =
      (384*z^2*(z+1))*(z*y+3*d) := by
  unfold lin adv f j u2 v2
  ring

theorem differentiate (z x y d dz dy dd : F) :
    ((-16*z-96)*dz*x+f z*y+(8*z+24)*dz*y+j z*dy-72*dd) - adv z x y d =
      (dz-(2-z)*z)*x*(-16*z-96)+(dz-(2-z)*z)*y*(8*z+24) +
      (dy-slow z x y)*j z - (dd-(4-z)*d)*72 := by
  unfold f j adv u2 v2 slow
  ring

end QSR.Integration.Ord.AxisField.Lower.ScaleI
