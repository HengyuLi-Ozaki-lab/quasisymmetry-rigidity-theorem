import WitnessCubicI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


variable {F : Type} [_root_.Field F]
noncomputable def mu (n t w L : F) := -128*L*n - t*(n+6)+w*(10*n-20)
noncomputable def dm (n t w L : F) :=
  128*L*n^2 + 512*L*n + n^2*t - 10*n^2*w - 8*n*t + 40*n*w - 36*t - 40*w
noncomputable def qu (n t : F) := -8*t*(n+4)
noncomputable def bu (n t w L J : F) :=
  96*J*n + 1152*L*n - 8*n^2*t - 32*n*t - 312*n*w - 24*t + 720*w

theorem value (a b lam w t r5 r6 r7 r8 s z n L J : F)
    (h1 : n*z*4=s*t) (h2 : s^2 = -4*a^2) (h3 : J*s=a*(r5-4*lam)) (h4 : L*t^2=s) :
    coefficientP2j a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0 =
      -(t*s*z*mu n t w L) ∧
    coefficientH2j a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0 =
      -(6*a^2*t*z*(2*qu n t-dm n t w L-(n+4)*mu n t w L)) ∧
    coefficientG2j a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0 =
      -(2*t*a^2*s*z*(-6*bu n t w L J -182*mu n t w L+
        40*(dm n t w L+(n+4)*mu n t w L-2*qu n t)+(6*n+56)*qu n t)) := by
  refine ⟨?_,?_,?_⟩
  · unfold coefficientP2j mu
    linear_combination (t*(-32*L*s + n*z + 3*s*w + 6*z))*h1 +
      (-32*s + 3*t^2*w)*h2 +
      (-32*s^2)*h4
  · unfold coefficientH2j qu dm mu
    linear_combination (24*a^2*t*w)*h1
  · unfold coefficientG2j bu qu dm mu
    linear_combination (2*a*t*(-144*J*a*s + 4096*L*a*s - 192*a^2*lam + 334*a*n*z + 30*a*r6*s*t - 54*a*s*t + 1198*a*s*w + 12*a*z - 18*b*r8*s*t - 12*lam*s*t*w^2 - 33*r7*s*t*w))*h1 +
      (2*(-36*J*s^2*t^2 + 1024*L*s^2*t^2 + 30*a^2*r6*t^3 + 4096*a^2*s - 54*a^2*t^3 + 1198*a^2*t^2*w - 18*a*b*r8*t^3 - 144*a*lam*s*t^2 - 12*a*lam*t^3*w^2 + 36*a*r5*s*t^2 - 33*a*r7*t^3*w - 1024*s^3))*h2 +
      (72*s^3*t^2)*h3 +
      (-2048*s^4)*h4
end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
