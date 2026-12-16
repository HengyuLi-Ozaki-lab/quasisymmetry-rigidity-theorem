import Station2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 85000

noncomputable def homB2g {F : Type} [Field F] (p m t : F) : F :=
    -m^2*p
    +m^2*t
    -2*m^2
    +2*m*p^2
    -10*m*p
    +2*m*t
    +8*m
    -p^3
    -5*p*t
    +12*p
    +t^2
    -16*t
    +16

noncomputable def homC2g {F : Type} [Field F] (p m t : F) : F :=
    5*m^2*p^2
    -37*m^2*p
    +10*m^2*t
    +14*m^2
    -2*m*p^3
    -24*m*p^2
    -30*m*p
    -20*m*t
    +56*m
    -p^4
    +p^3
    -8*p^2*t
    +36*p^2
    -47*p*t
    +100*p
    -68*t
    +80

noncomputable def homD2g {F : Type} [Field F] (p m t : F) : F :=
    -10*m^3*p^2
    +94*m^3*p
    -40*m^3*t
    +12*m^3
    -18*m^2*p^3
    +119*m^2*p^2
    -14*m^2*p*t
    -191*m^2*p
    +110*m^2*t
    -174*m^2
    +8*m*p^4
    +96*m*p^3
    +10*m*p^2*t
    -84*m*p^2
    +138*m*p*t
    -722*m*p
    +160*m*t
    +216*m
    +4*p^5
    -11*p^4
    +28*p^3*t
    -125*p^3
    +96*p^2*t
    -52*p^2
    -189*p*t
    +620*p
    -652*t
    +752

noncomputable def homH2g {F : Type} [Field F] (p m : F) : F :=
    -50*m^6*p^2
    +270*m^6*p
    -340*m^6
    +20*m^5*p^3
    +440*m^5*p^2
    -300*m^5*p
    +1040*m^5
    +75*m^4*p^4
    -131*m^4*p^3
    -528*m^4*p^2
    -2554*m^4*p
    +3468*m^4
    -36*m^3*p^5
    -718*m^3*p^4
    -2506*m^3*p^3
    -3580*m^3*p^2
    -10068*m^3*p
    -5520*m^3
    -14*m^2*p^6
    -45*m^2*p^5
    +1064*m^2*p^4
    +6382*m^2*p^3
    +10356*m^2*p^2
    +2104*m^2*p
    -1568*m^2
    +4*m*p^7
    +236*m*p^6
    +2120*m*p^5
    +8256*m*p^4
    +18016*m*p^3
    +26176*m*p^2
    +26624*m*p
    +13824*m
    +p^8
    -26*p^7
    -500*p^6
    -3368*p^5
    -12080*p^4
    -25568*p^3
    -32192*p^2
    -22400*p
    -6656

noncomputable def homK2g {F : Type} [Field F] (p m : F) : F :=
    100*m^5*p^2
    -540*m^5*p
    +680*m^5
    -190*m^4*p^3
    -638*m^4*p^2
    -724*m^4*p
    -1280*m^4
    +42*m^3*p^4
    +642*m^3*p^3
    +772*m^3*p^2
    +1716*m^3*p
    -376*m^3
    +50*m^2*p^5
    +820*m^2*p^4
    +2420*m^2*p^3
    +3220*m^2*p^2
    +7520*m^2*p
    +6400*m^2
    +2*m*p^6
    -232*m*p^5
    -1736*m*p^4
    -4960*m*p^3
    -8096*m*p^2
    -9472*m*p
    -6016*m
    -4*p^7
    -32*p^6
    -48*p^5
    +320*p^4
    +1600*p^3
    +3072*p^2
    +2816*p
    +1024

noncomputable def homR2g {F : Type} [Field F] (p m : F) : F :=
    m^6*p^8
    -26*m^6*p^7
    -500*m^6*p^6
    -3368*m^6*p^5
    -12080*m^6*p^4
    -25568*m^6*p^3
    -32192*m^6*p^2
    -22400*m^6*p
    -6656*m^6
    +4*m^5*p^7
    +236*m^5*p^6
    +2120*m^5*p^5
    +8256*m^5*p^4
    +18016*m^5*p^3
    +26176*m^5*p^2
    +26624*m^5*p
    +13824*m^5
    -14*m^4*p^6
    -45*m^4*p^5
    +1064*m^4*p^4
    +6382*m^4*p^3
    +10356*m^4*p^2
    +2104*m^4*p
    -1568*m^4
    -36*m^3*p^5
    -718*m^3*p^4
    -2506*m^3*p^3
    -3580*m^3*p^2
    -10068*m^3*p
    -5520*m^3
    +75*m^2*p^4
    -131*m^2*p^3
    -528*m^2*p^2
    -2554*m^2*p
    +3468*m^2
    +20*m*p^3
    +440*m*p^2
    -300*m*p
    +1040*m
    -50*p^2
    +270*p
    -340

theorem hom_elim2g {F : Type} [Field F] {p m t : F} (b : homB2g p m t=0)
    (c : homC2g p m t=0) (d : homD2g p m t=0) : homH2g p m=0 ∧ homK2g p m=0 := by
  unfold homB2g at b
  unfold homC2g at c
  unfold homD2g at d
  unfold homH2g homK2g
  constructor
  · linear_combination (10*m^2
    -20*m
    -8*p^2
    -47*p
    -68)^2*b-(10*m^4
    -13*m^2*p^2
    -60*m^2*p
    +10*m^2*t
    -282*m^2
    +2*m*p^3
    +8*m*p^2
    +36*m*p
    -20*m*t
    +128*m
    +p^4
    +39*p^3
    -8*p^2*t
    +327*p^2
    -47*p*t
    +992*p
    -68*t
    +1008)*c
  · linear_combination (10*m^2
    -20*m
    -8*p^2
    -47*p
    -68)*d-(-40*m^3
    -14*m^2*p
    +110*m^2
    +10*m*p^2
    +138*m*p
    +160*m
    +28*p^3
    +96*p^2
    -189*p
    -652)*c

theorem hom_rev2g {F : Type} [Field F] {p m : F} (nz : m≠0) (b : homH2g p m=0) :
    homR2g p m⁻¹=0 := by
  unfold homR2g
  unfold homH2g at b
  let x := m⁻¹
  have inv : m*x-1=0 := sub_eq_zero.mpr (mul_inv_cancel₀ nz)
  linear_combination x^6*b + (50*m^5*p^2*x^5
    -270*m^5*p*x^5
    +340*m^5*x^5
    -20*m^4*p^3*x^5
    -440*m^4*p^2*x^5
    +50*m^4*p^2*x^4
    +300*m^4*p*x^5
    -270*m^4*p*x^4
    -1040*m^4*x^5
    +340*m^4*x^4
    -75*m^3*p^4*x^5
    +131*m^3*p^3*x^5
    -20*m^3*p^3*x^4
    +528*m^3*p^2*x^5
    -440*m^3*p^2*x^4
    +50*m^3*p^2*x^3
    +2554*m^3*p*x^5
    +300*m^3*p*x^4
    -270*m^3*p*x^3
    -3468*m^3*x^5
    -1040*m^3*x^4
    +340*m^3*x^3
    +36*m^2*p^5*x^5
    +718*m^2*p^4*x^5
    -75*m^2*p^4*x^4
    +2506*m^2*p^3*x^5
    +131*m^2*p^3*x^4
    -20*m^2*p^3*x^3
    +3580*m^2*p^2*x^5
    +528*m^2*p^2*x^4
    -440*m^2*p^2*x^3
    +50*m^2*p^2*x^2
    +10068*m^2*p*x^5
    +2554*m^2*p*x^4
    +300*m^2*p*x^3
    -270*m^2*p*x^2
    +5520*m^2*x^5
    -3468*m^2*x^4
    -1040*m^2*x^3
    +340*m^2*x^2
    +14*m*p^6*x^5
    +45*m*p^5*x^5
    +36*m*p^5*x^4
    -1064*m*p^4*x^5
    +718*m*p^4*x^4
    -75*m*p^4*x^3
    -6382*m*p^3*x^5
    +2506*m*p^3*x^4
    +131*m*p^3*x^3
    -20*m*p^3*x^2
    -10356*m*p^2*x^5
    +3580*m*p^2*x^4
    +528*m*p^2*x^3
    -440*m*p^2*x^2
    +50*m*p^2*x
    -2104*m*p*x^5
    +10068*m*p*x^4
    +2554*m*p*x^3
    +300*m*p*x^2
    -270*m*p*x
    +1568*m*x^5
    +5520*m*x^4
    -3468*m*x^3
    -1040*m*x^2
    +340*m*x
    -4*p^7*x^5
    -236*p^6*x^5
    +14*p^6*x^4
    -2120*p^5*x^5
    +45*p^5*x^4
    +36*p^5*x^3
    -8256*p^4*x^5
    -1064*p^4*x^4
    +718*p^4*x^3
    -75*p^4*x^2
    -18016*p^3*x^5
    -6382*p^3*x^4
    +2506*p^3*x^3
    +131*p^3*x^2
    -20*p^3*x
    -26176*p^2*x^5
    -10356*p^2*x^4
    +3580*p^2*x^3
    +528*p^2*x^2
    -440*p^2*x
    +50*p^2
    -26624*p*x^5
    -2104*p*x^4
    +10068*p*x^3
    +2554*p*x^2
    +300*p*x
    -270*p
    -13824*x^5
    +1568*x^4
    +5520*x^3
    -3468*x^2
    -1040*x
    +340)*inv

theorem hom_bez2g {F : Type} [Field F] [CharZero F] {m : F}
    (h : homH2g 0 m=0) (k : homK2g 0 m=0) : False := by
  unfold homH2g at h
  unfold homK2g at k
  apply (show (1313454621547855872:F) ≠ 0 by norm_num)
  linear_combination (183274756403410*m^4
    -240265625307360*m^3
    -188960407700022*m^2
    +1513322831595040*m
    -675584316573120)*h+(91637378201705*m^5
    -227941492890980*m^4
    -1040112647355871*m^3
    +812407382690660*m^2
    +693799946993912*m
    -3108627528869952)*k

end QSR.Integration.Ord.AxisField.Lower
