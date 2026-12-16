import WavePAK
import WaveHAK
import WaveGAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


variable {F : Type} [_root_.Field F]
noncomputable def mx (n t w L : F) :=
  -464*L*n^2 + n^2*t + 28*n^2*w - 10*n*t - 24*t
noncomputable def mdx (n t w L : F) :=
  464*L*n^3 + 1952*L*n^2 - n^3*t - 28*n^3*w + 208*n^2*w - 176*n*t - 120*n*w - 144*t
noncomputable def qx (n t w L : F) :=
  192*L*n^2 - n^2*t + 104*n^2*w - 108*n*t + 120*n*w - 120*t
noncomputable def bx (n t w L J H : F) :=
  288*H*n^2 - 576*H*n + 480*J*n^2 + 192*L*n^3 + 6336*L*n^2 - n^3*t + 104*n^3*w - 150*n^2*t - 480*n^2*w - 720*n*t + 1008*n*w - 144*t

noncomputable def h0 (n t w L : F) := 2*qu n t-dm n t w L-(n+4)*mu n t w L
noncomputable def h1 (n t w L : F) := 2*qx n t w L-mdx n t w L-(n+4)*mx n t w L
noncomputable def b0 (n t w L J : F) := -6*bu n t w L J-182*mu n t w L+
    40*(dm n t w L+(n+4)*mu n t w L-2*qu n t)+(6*n+56)*qu n t
noncomputable def b1 (n t w L J H : F) :=
  -6*bx n t w L J H-36*n*mu n t w L-182*mx n t w L+
    40*(mdx n t w L+(n+4)*mx n t w L+6*n*mu n t w L-2*qx n t w L)-
    36*n*(dm n t w L+(n+4)*mu n t w L-2*qu n t)+(6*n+56)*qx n t w L

theorem change (a b lam w t r5 r6 r7 r8 s z n L J H : F)
    (e1 : n*z*4=s*t) (e2 : s^2 = -4*a^2) (e3 : J*s=a*(r5-4*lam)) (e4 : L*t^2=s) (e5 : H*s=a*lam) :
    slopeP a b lam w t r5 r6 r7 r8 s z n = -(t*s*z*(mx n t w L-n*mu n t w L)) ∧
    slopeH a b lam w t r5 r6 r7 r8 s z n = -(6*a^2*t*z*(h1 n t w L-n*h0 n t w L)) ∧
    slopeG a b lam w t r5 r6 r7 r8 s z n = -(2*t*a^2*s*z*(b1 n t w L J H-n*b0 n t w L J)) := by
  refine ⟨?_,?_,?_⟩
  · unfold slopeP mx mu
    linear_combination (-2*t*(42*L*n*s + n^2*z - 2*n*z - 12*z))*e1 +
      (-84*n*s^2)*e4 +
      (-84*n*s)*e2
  · unfold slopeH h1 h0 mx mu mdx dm qx qu
    linear_combination (-36*a^2*n*t*(-12*L + 5*w))*e1 +
      (432*a^2*n*s)*e4 +
      (432*a^2*n)*e2
  · unfold slopeG b1 b0 bx bu mx mu mdx dm qx qu
    linear_combination (-2*a*t*(432*H*a*n*s - 864*H*a*s + 576*J*a*n*s - 792*L*a*n*s + 216*a^2*lam*n + 864*a^2*lam + 8*a*n^2*z - 90*a*n*r6*s*t + 216*a*n*s*t - 3180*a*n*s*w - 1792*a*n*z - 1488*a*z + 54*b*n*r8*s*t + 36*lam*n*s*t*w^2 + 99*n*r7*s*t*w))*e1 +
      (-1152*a^2*n*s*t^2)*e3 +
      (-864*a^2*s*t^2*(n - 2))*e5 +
      (1584*a^2*n*s^2)*e4 +
      (6*a*n*(30*a*r6*t^3 + 264*a*s - 72*a*t^3 + 1060*a*t^2*w - 18*b*r8*t^3 - 12*lam*t^3*w^2 - 33*r7*t^3*w))*e2
end QSR.Integration.Ord.AxisField.Lower.MixedAK
