import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 130000000
set_option maxRecDepth 74000

noncomputable def raw0h {F : Type} [CommRing F] (x m L H d u e b c : F) : F :=
  let T := x+L
  let j := m-x*(T^2+d)
  let h := (H-2*T)*x-j
  let y := 2*T*x^2+m
  let F₁ := -8*T^2+32*T+u
  let F₂ := -24*T^3+e*T^2+b*T+c
  16*T*x*(-2*h^2*y^2+4*j*h*(y-2*x^2)*y+4*j*h^2*(2*m-2*x^3))+
    64*j*h^2*x^2*y-(40*T-24)*2*j*h*x*y^2+(F₁*j+F₂*x)*y^3

noncomputable def cf0W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  m^4*(-8*L^2 + 32*L + u)

noncomputable def cf1W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -m^3*(-8*L^4 + 56*L^3 - 8*L^2*d - L^2*e + L^2*u - L*b + 32*L*d - 96*L*m - c + d*u + 16*m)

noncomputable def cf2W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  m^3*(-208*H*L + 48*H - 368*L^3 + 536*L^2 - 336*L*d + 2*L*e + 4*L*u - 96*L + b + 64*d + 168*m)

noncomputable def cf3W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -m^2*(-96*H^2*L - 464*H*L^3 + 432*H*L^2 - 464*H*L*d + 48*H*d + 336*H*m - 416*L^5 + 1312*L^4 - 784*L^3*d - 6*L^3*e + 6*L^3*u - 480*L^3 - 6*L^2*b + 1216*L^2*d + 1408*L^2*m - 6*L*c - 368*L*d^2 + 6*L*d*u - 96*L*d - 1432*L*m + 48*d^2 + 536*d*m - e*m - 5*m*u + 96*m)

noncomputable def cf4W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -2*m*(64*H^2*L^3 + 64*H^2*L*d - 80*H^2*m + 128*H*L^5 - 256*H*L^4 + 256*H*L^3*d - 256*H*L^2*d - 920*H*L^2*m + 128*H*L*d^2 + 528*H*L*m - 360*H*d*m + 64*L^7 - 256*L^6 + 192*L^5*d + 256*L^5 - 512*L^4*d - 1152*L^4*m + 192*L^3*d^2 + 256*L^3*d + 2816*L^3*m - 256*L^2*d^2 - 1432*L^2*d*m - 9*L^2*e*m + 3*L^2*m*u - 784*L^2*m - 6*L*b*m + 64*L*d^3 + 1408*L*d*m + 840*L*m^2 - 3*c*m - 280*d^2*m + 3*d*m*u - 48*d*m - 420*m^2)

noncomputable def cf5W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -2*m*(288*H^2*L^2 + 96*H^2*d + 800*H*L^4 - 1376*H*L^3 + 992*H*L^2*d - 608*H*L*d - 1144*H*L*m + 192*H*d^2 + 312*H*m + 464*L^6 - 1488*L^5 + 1072*L^4*d - 6*L^4*e + 6*L^4*u + 1600*L^4 - 6*L^3*b - 2240*L^3*d - 2496*L^3*m - 6*L^2*c + 704*L^2*d^2 + 6*L^2*d*u + 832*L^2*d + 4480*L^2*m - 608*L*d^2 - 1688*L*d*m - 9*L*e*m - 3*L*m*u - 848*L*m - 3*b*m + 96*d^3 + 800*d*m + 324*m^2)

noncomputable def cf6W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -2*m*(384*H^2*L + 1824*H*L^3 - 2560*H*L^2 + 1216*H*L*d - 352*H*d - 456*H*m + 1408*L^5 - 3472*L^4 + 2304*L^3*d - 24*L^3*e + 20*L^3*u + 3776*L^3 - 18*L^2*b - 3584*L^2*d - 2656*L^2*m - 12*L*c + 832*L*d^2 + 12*L*d*u + 896*L*d + 3136*L*m - 352*d^2 - 648*d*m - 3*e*m - 3*m*u - 304*m)

noncomputable def cf7W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -4*(32*H^2*L^3 + 80*H^2*m + 48*H*L^5 - 144*H*L^4 + 48*H*L^3*d - 16*H*L^2*d + 976*H*L^2*m - 1008*H*L*m + 240*H*d*m + 16*L^5*d - 2*L^5*e + 2*L^5*u + 160*L^5 - 2*L^4*b - 64*L^4*d + 1160*L^4*m - 2*L^3*c + 16*L^3*d^2 + 2*L^3*d*u + 32*L^3*d - 2064*L^3*m - 16*L^2*d^2 + 1200*L^2*d*m - 18*L^2*e*m + 12*L^2*m*u + 2144*L^2*m - 9*L*b*m - 1248*L*d*m - 696*L*m^2 - 3*c*m + 160*d^2*m + 3*d*m*u + 160*d*m + 408*m^2)

noncomputable def cf8W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -4*(96*H^2*L^2 + 240*H*L^4 - 576*H*L^3 + 144*H*L^2*d - 32*H*L*d + 496*H*L*m - 288*H*m + 80*L^4*d - 10*L^4*e + 10*L^4*u + 800*L^4 - 8*L^3*b - 256*L^3*d + 1120*L^3*m - 6*L^2*c + 48*L^2*d^2 + 6*L^2*d*u + 96*L^2*d - 1296*L^2*m - 32*L*d^2 + 608*L*d*m - 12*L*e*m + 6*L*m*u + 1184*L*m - 3*b*m - 320*d*m - 144*m^2)

noncomputable def cf9W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -4*(96*H^2*L + 480*H*L^3 - 864*H*L^2 + 144*H*L*d - 16*H*d + 96*H*m + 160*L^3*d - 20*L^3*e + 20*L^3*u + 1600*L^3 - 12*L^2*b - 384*L^2*d + 632*L^2*m - 6*L*c + 48*L*d^2 + 6*L*d*u + 96*L*d - 392*L*m - 16*d^2 + 120*d*m - 3*e*m + m*u + 256*m)

noncomputable def cf10W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -8*(16*H^2 + 240*H*L^2 - 288*H*L + 24*H*d + 80*L^2*d - 10*L^2*e + 10*L^2*u + 800*L^2 - 4*L*b - 128*L*d + 96*L*m - c + 8*d^2 + d*u + 16*d - 20*m)

noncomputable def cf11W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -8*(120*H*L - 72*H + 40*L*d - 5*L*e + 5*L*u + 400*L - b - 32*d + 12*m)

noncomputable def cf12W0h {F : Type} [CommRing F] (m L H d u e b c : F) : F :=
  -8*(24*H + 8*d - e + u + 80)


end QSR.Integration.Ord.AxisField.Lower
