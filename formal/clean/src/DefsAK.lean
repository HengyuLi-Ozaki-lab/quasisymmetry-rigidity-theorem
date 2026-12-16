import SharpAH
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
noncomputable def a₁ (n t w L J H : F) :=
  -(408*H*n^3 - 816*H*n^2 + 544*J*n^3 - 1360*J*n^2 + 5712*L*n^3 - 13056*L*n^2 + 8*n^3*t - 1292*n^3*w - 15*n^2*t + 5576*n^2*w - 112*n*t - 8160*n*w + 2328*t)/(68*n^2)

noncomputable def u₁ (n t w L J H : F) :=
  -(816*H*n^3 - 1632*H*n^2 + 2448*J*n^3 - 2720*J*n^2 + 24480*L*n^3 - 26112*L*n^2 + 547*n^3*t - 8772*n^3*w + 514*n^2*t + 19312*n^2*w - 2552*n*t - 16320*n*w + 4656*t)/(68*n^2)

noncomputable def c₁ (n t : F) :=
  -19*t*(n - 2)/(408*n^3)

noncomputable def da (n t w L J : F) :=
  (24*J*n^2 + 888*L*n^2 - 1536*L*n + 9*n^2*t - 135*n^2*w - 18*n*t + 360*n*w - 80*t - 240*w)/n

noncomputable def db (n t w L J : F) :=
  -(80*J*n^3 - 192*J*n^2 + 768*L*n^3 - 13248*L*n^2 + 12288*L*n + 29*n^3*t - 364*n^3*w + 32*n^2*t + 2040*n^2*w - 24*n*t - 3840*n*w + 640*t + 1920*w)/(4*n)

noncomputable def ob (n t w L J H : F) :=
  -288*H*n^2 + 576*H*n + 80*J*n^3 + 96*J*n^2 + 768*L*n^3 + 576*L*n^2 + 29*n^3*t - 364*n^3*w + 178*n^2*t - 792*n^2*w - 336*n*t + 3312*n*w - 912*t
end QSR.Integration.Ord.AxisField.Lower.MixedAK
