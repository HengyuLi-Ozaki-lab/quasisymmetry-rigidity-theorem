import DefsAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ChainAW
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV


theorem inP {n t w ξ L J H A C D : K}
    (mn : n ∈ intrinsic h) (mt : t ∈ intrinsic h) (mw : w ∈ intrinsic h) (mξ : ξ ∈ intrinsic h) (mL : L ∈ intrinsic h) (mJ : J ∈ intrinsic h) (mH : H ∈ intrinsic h) (mA : A ∈ intrinsic h) (mC : C ∈ intrinsic h) (mD : D ∈ intrinsic h) :
    resP n t w ξ L J H A C D ∈ intrinsic h := by
  exact
    (add_mem (sub_mem (add_mem (sub_mem (add_mem (add_mem (sub_mem (add_mem (sub_mem (add_mem (sub_mem (sub_mem (add_mem (add_mem (add_mem (add_mem (sub_mem (add_mem (add_mem (sub_mem (sub_mem (sub_mem (sub_mem (sub_mem (add_mem (sub_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 10)) mA) (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 112) mJ) mL) mn))
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 8) mJ) mn) mw)) (mul_mem (mul_mem (ofNat_mem (intrinsic h) 6) mJ) mt)) (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 8) mJ) mt) mn)) (mul_mem (mul_mem (ofNat_mem (intrinsic h) 1344) (pow_mem mL 2)) mn)) (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 464) mL) (pow_mem mn 2)) mξ)) (mul_mem (mul_mem mL mn) mt))
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 416) mL) mn) mw))
    (mul_mem (mul_mem (ofNat_mem (intrinsic h) 42) mL) mt)) (mul_mem (mul_mem (ofNat_mem (intrinsic h) 840) mL) mw))
    (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 16) mL) mt) mn))
    (mul_mem (mul_mem (pow_mem mn 2) mt) mξ))
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 28) (pow_mem mn 2)) mw) mξ))
    (mul_mem (mul_mem mn mt) mw)) (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 10) mn) mt) mξ)) (mul_mem (mul_mem (ofNat_mem (intrinsic h) 18) mn) (pow_mem mw 2)))
    (mul_mem mn (add_mem (add_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 3)) mA)
    mC)
    (div_mem mD mt)))) (div_mem (mul_mem (ofNat_mem (intrinsic h) 5) (pow_mem mt 2)) (ofNat_mem (intrinsic h) 4)))
    (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 21) mt) mw) (ofNat_mem (intrinsic h) 2))) (mul_mem (mul_mem (ofNat_mem (intrinsic h) 24) mt) mξ))
    (mul_mem (ofNat_mem (intrinsic h) 60) (pow_mem mw 2)))
    (div_mem (mul_mem (ofNat_mem (intrinsic h) 2) (pow_mem mt 2)) mn)) (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 39) mt) mw) (mul_mem (ofNat_mem (intrinsic h) 2) mn)))
    (div_mem (mul_mem (ofNat_mem (intrinsic h) 10) (pow_mem mt 2)) (pow_mem mn 2))) (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 60) mt) mw) (pow_mem mn 2)))
    (div_mem (mul_mem (ofNat_mem (intrinsic h) 8) (pow_mem mt 2)) (pow_mem mn 3)))

theorem inBeta {n t w ξ L J H A C D : K}
    (mn : n ∈ intrinsic h) (mt : t ∈ intrinsic h) (mw : w ∈ intrinsic h) (mξ : ξ ∈ intrinsic h) (mL : L ∈ intrinsic h) (mJ : J ∈ intrinsic h) (mH : H ∈ intrinsic h) (mA : A ∈ intrinsic h) (mC : C ∈ intrinsic h) (mD : D ∈ intrinsic h) :
    beta n t w ξ L J H A C D ∈ intrinsic h := by
  exact
    (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 11)) mA) (inv_mem mn))
    (div_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 11)) mA) (ofNat_mem (intrinsic h) 2)))
    (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 2) mC) (inv_mem mn))
    (div_mem mC (ofNat_mem (intrinsic h) 2))))
    (add_mem (add_mem (div_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 3)) mD) (inv_mem mt)) (ofNat_mem (intrinsic h) 2))
    (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 4)) (pow_mem mH 2)) (inv_mem mn)))
    (add_mem (mul_mem (ofNat_mem (intrinsic h) 2) (pow_mem mH 2))
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 8)) mH) mJ) (inv_mem mn)))))
    (add_mem (add_mem (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 4) mH) mJ)
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 96)) mH) mL) (inv_mem mn)))
    (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 48) mH) mL)
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 8) mH) (pow_mem (inv_mem mn) 3)) mt)))
    (add_mem (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 6) mH) (pow_mem (inv_mem mn) 2)) mt)
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 60)) mH) (pow_mem (inv_mem mn) 2)) mw))
    (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 6)) mH) (inv_mem mn)) mt)
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 42) mH) (inv_mem mn)) mw)))))
    (add_mem (add_mem (add_mem (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 12) mH) mn) mξ)
    (div_mem (mul_mem mH mt) (ofNat_mem (intrinsic h) 2)))
    (add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 6)) mH) mw)
    (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 24)) mH) mξ)))
    (add_mem (add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 8)) (pow_mem mJ 2)) (inv_mem mn))
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 160)) mJ) mL) (inv_mem mn)))
    (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 8) mJ) mL)
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 12) mJ) (pow_mem (inv_mem mn) 3)) mt))))
    (add_mem (add_mem (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 12) mJ) (pow_mem (inv_mem mn) 2)) mt)
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 100)) mJ) (pow_mem (inv_mem mn) 2)) mw))
    (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 6)) mJ) (inv_mem mn)) mt)
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 32) mJ) (inv_mem mn)) mw)))
    (add_mem (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 4)) mJ) mn) mξ)
    (div_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 5)) mJ) mt) (ofNat_mem (intrinsic h) 2)))
    (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 17) mJ) mw)
    (add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 40)) mJ) mξ)
    (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 768)) (pow_mem mL 2)) (inv_mem mn))))))))
    (add_mem (add_mem (add_mem (add_mem (add_mem (mul_mem (ofNat_mem (intrinsic h) 96) (pow_mem mL 2))
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 48)) mL) (pow_mem (inv_mem mn) 3)) mt))
    (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 172) mL) (pow_mem (inv_mem mn) 2)) mt)
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 960)) mL) (pow_mem (inv_mem mn) 2)) mw)))
    (add_mem (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 29)) mL) (inv_mem mn)) mt)
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 476) mL) (inv_mem mn)) mw))
    (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 24)) mL) mn) mξ)
    (div_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 119)) mL) mt) (ofNat_mem (intrinsic h) 2)))))
    (add_mem (add_mem (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 164) mL) mw)
    (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 384)) mL) mξ))
    (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 16) (pow_mem (inv_mem mn) 5)) (pow_mem mt 2))
    (div_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 13)) (pow_mem (inv_mem mn) 4)) (pow_mem mt 2)) (ofNat_mem (intrinsic h) 2))))
    (add_mem (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 30)) (pow_mem (inv_mem mn) 4)) mt) mw)
    (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 7)) (pow_mem (inv_mem mn) 3)) (pow_mem mt 2)))
    (add_mem (div_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 169) (pow_mem (inv_mem mn) 3)) mt) mw) (ofNat_mem (intrinsic h) 2))
    (add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 300)) (pow_mem (inv_mem mn) 3)) (pow_mem mw 2))
    (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 47) (pow_mem (inv_mem mn) 2)) (pow_mem mt 2)) (ofNat_mem (intrinsic h) 8)))))))
    (add_mem (add_mem (add_mem (add_mem (div_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 267)) (pow_mem (inv_mem mn) 2)) mt) mw) (ofNat_mem (intrinsic h) 4))
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 12)) (pow_mem (inv_mem mn) 2)) mt) mξ))
    (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 260) (pow_mem (inv_mem mn) 2)) (pow_mem mw 2))
    (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 13) (inv_mem mn)) (pow_mem mt 2)) (ofNat_mem (intrinsic h) 8))))
    (add_mem (add_mem (div_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 181)) (inv_mem mn)) mt) mw) (ofNat_mem (intrinsic h) 8))
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 57) (inv_mem mn)) mt) mξ))
    (add_mem (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 129) (inv_mem mn)) (pow_mem mw 2)) (ofNat_mem (intrinsic h) 2))
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 240)) (inv_mem mn)) mw) mξ))))
    (add_mem (add_mem (add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 24)) (pow_mem mn 2)) (pow_mem mξ 2))
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 9)) mn) mt) mξ))
    (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 53) mn) mw) mξ)
    (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 48)) mn) (pow_mem mξ 2))))
    (add_mem (add_mem (div_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 7)) (pow_mem mt 2)) (ofNat_mem (intrinsic h) 16))
    (mul_mem (mul_mem (ofNat_mem (intrinsic h) 10) mt) mw))
    (add_mem (div_mem (mul_mem mt mξ) (ofNat_mem (intrinsic h) 2))
    (add_mem (div_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 167)) (pow_mem mw 2)) (ofNat_mem (intrinsic h) 4))
    (mul_mem (mul_mem (ofNat_mem (intrinsic h) 44) mw) mξ))))))))

theorem inAlpha {n t w ξ L J H A C D : K}
    (mn : n ∈ intrinsic h) (mt : t ∈ intrinsic h) (mw : w ∈ intrinsic h) (mξ : ξ ∈ intrinsic h) (mL : L ∈ intrinsic h) (mJ : J ∈ intrinsic h) (mH : H ∈ intrinsic h) (mA : A ∈ intrinsic h) (mC : C ∈ intrinsic h) (mD : D ∈ intrinsic h) :
    alpha n t w ξ L J H A C D ∈ intrinsic h := by
  exact
    (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 11) mA) (inv_mem mn)) (ofNat_mem (intrinsic h) 2))
    (div_mem (neg_mem mA) (ofNat_mem (intrinsic h) 4)))
    (add_mem (mul_mem (neg_mem mC) (inv_mem mn))
    (div_mem mC (ofNat_mem (intrinsic h) 4))))
    (add_mem (add_mem (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 3) mD) (inv_mem mt)) (ofNat_mem (intrinsic h) 4))
    (mul_mem (mul_mem (ofNat_mem (intrinsic h) 2) (pow_mem mH 2)) (inv_mem mn)))
    (add_mem (neg_mem (pow_mem mH 2))
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 4) mH) mJ) (inv_mem mn)))))
    (add_mem (add_mem (add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 2)) mH) mJ)
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 48) mH) mL) (inv_mem mn)))
    (add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 24)) mH) mL)
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 4)) mH) (pow_mem (inv_mem mn) 3)) mt)))
    (add_mem (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 3)) mH) (pow_mem (inv_mem mn) 2)) mt)
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 30) mH) (pow_mem (inv_mem mn) 2)) mw))
    (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 3) mH) (inv_mem mn)) mt)
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 21)) mH) (inv_mem mn)) mw)))))
    (add_mem (add_mem (add_mem (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 6)) mH) mn) mξ)
    (div_mem (mul_mem (neg_mem mH) mt) (ofNat_mem (intrinsic h) 4)))
    (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 3) mH) mw)
    (mul_mem (mul_mem (ofNat_mem (intrinsic h) 12) mH) mξ)))
    (add_mem (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 4) (pow_mem mJ 2)) (inv_mem mn))
    (mul_mem (neg_mem (ofNat_mem (intrinsic h) 2)) (pow_mem mJ 2)))
    (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 80) mJ) mL) (inv_mem mn))
    (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 44)) mJ) mL))))
    (add_mem (add_mem (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 6)) mJ) (pow_mem (inv_mem mn) 3)) mt)
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 3)) mJ) (pow_mem (inv_mem mn) 2)) mt))
    (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 50) mJ) (pow_mem (inv_mem mn) 2)) mw)
    (div_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 7) mJ) (inv_mem mn)) mt) (ofNat_mem (intrinsic h) 2))))
    (add_mem (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 41)) mJ) (inv_mem mn)) mw)
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 8)) mJ) mn) mξ))
    (add_mem (div_mem (mul_mem (neg_mem mJ) mt) (ofNat_mem (intrinsic h) 4))
    (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 6) mJ) mw)
    (mul_mem (mul_mem (ofNat_mem (intrinsic h) 20) mJ) mξ)))))))
    (add_mem (add_mem (add_mem (add_mem (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 384) (pow_mem mL 2)) (inv_mem mn))
    (mul_mem (neg_mem (ofNat_mem (intrinsic h) 240)) (pow_mem mL 2)))
    (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 24) mL) (pow_mem (inv_mem mn) 3)) mt)
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 98)) mL) (pow_mem (inv_mem mn) 2)) mt)))
    (add_mem (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 480) mL) (pow_mem (inv_mem mn) 2)) mw)
    (div_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 59) mL) (inv_mem mn)) mt) (ofNat_mem (intrinsic h) 2)))
    (add_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 478)) mL) (inv_mem mn)) mw)
    (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 84)) mL) mn) mξ))))
    (add_mem (add_mem (add_mem (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 57) mL) mt) (ofNat_mem (intrinsic h) 4))
    (mul_mem (mul_mem (ofNat_mem (intrinsic h) 100) mL) mw))
    (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 192) mL) mξ)
    (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 8)) (pow_mem (inv_mem mn) 5)) (pow_mem mt 2))))
    (add_mem (add_mem (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 29) (pow_mem (inv_mem mn) 4)) (pow_mem mt 2)) (ofNat_mem (intrinsic h) 4))
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 15) (pow_mem (inv_mem mn) 4)) mt) mw))
    (add_mem (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 35) (pow_mem (inv_mem mn) 3)) (pow_mem mt 2)) (ofNat_mem (intrinsic h) 8))
    (div_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 199)) (pow_mem (inv_mem mn) 3)) mt) mw) (ofNat_mem (intrinsic h) 4))))))
    (add_mem (add_mem (add_mem (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 150) (pow_mem (inv_mem mn) 3)) (pow_mem mw 2))
    (div_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 27)) (pow_mem (inv_mem mn) 2)) (pow_mem mt 2)) (ofNat_mem (intrinsic h) 16)))
    (add_mem (div_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 117) (pow_mem (inv_mem mn) 2)) mt) mw) (ofNat_mem (intrinsic h) 4))
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 6) (pow_mem (inv_mem mn) 2)) mt) mξ)))
    (add_mem (add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 205)) (pow_mem (inv_mem mn) 2)) (pow_mem mw 2))
    (div_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 5)) (inv_mem mn)) (pow_mem mt 2)) (ofNat_mem (intrinsic h) 32)))
    (add_mem (div_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 89)) (inv_mem mn)) mt) mw) (ofNat_mem (intrinsic h) 16))
    (div_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 63)) (inv_mem mn)) mt) mξ) (ofNat_mem (intrinsic h) 2)))))
    (add_mem (add_mem (add_mem (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 163) (inv_mem mn)) (pow_mem mw 2)) (ofNat_mem (intrinsic h) 2))
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 120) (inv_mem mn)) mw) mξ))
    (add_mem (div_mem (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 7) mn) mt) mξ) (ofNat_mem (intrinsic h) 8))
    (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 19) mn) mw) mξ)))
    (add_mem (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 24) mn) (pow_mem mξ 2))
    (div_mem (mul_mem mt mw) (ofNat_mem (intrinsic h) 32)))
    (add_mem (div_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 9) mt) mξ) (ofNat_mem (intrinsic h) 2))
    (add_mem (div_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 11)) (pow_mem mw 2)) (ofNat_mem (intrinsic h) 2))
    (mul_mem (mul_mem (neg_mem (ofNat_mem (intrinsic h) 82)) mw) mξ))))))))

theorem inK {n t w ξ L J H A C D : K}
    (mn : n ∈ intrinsic h) (mt : t ∈ intrinsic h) (mw : w ∈ intrinsic h) (mξ : ξ ∈ intrinsic h) (mL : L ∈ intrinsic h) (mJ : J ∈ intrinsic h) (mH : H ∈ intrinsic h) (mA : A ∈ intrinsic h) (mC : C ∈ intrinsic h) (mD : D ∈ intrinsic h) :
    force n t w ξ L ∈ intrinsic h := by
  exact
    (div_mem (mul_mem mt (sub_mem (mul_mem (sub_mem (ofNat_mem (intrinsic h) 41) (mul_mem (ofNat_mem (intrinsic h) 16) mn)) (sub_mem (mul_mem (ofNat_mem (intrinsic h) 19) (add_mem (sub_mem (add_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 4) (pow_mem mn 2)) mξ)
    (mul_mem (mul_mem (ofNat_mem (intrinsic h) 16) mn) mL)) (mul_mem (add_mem (one_mem (intrinsic h))
    (div_mem (ofNat_mem (intrinsic h) 2) mn)) mt))
    (mul_mem (ofNat_mem (intrinsic h) 10) mw))) (mul_mem (mul_mem (ofNat_mem (intrinsic h) 16) mn) mw))) (mul_mem (mul_mem (mul_mem (ofNat_mem (intrinsic h) 9) mn) (add_mem mn
    (one_mem (intrinsic h)))) mw))) (mul_mem (ofNat_mem (intrinsic h) 152) (pow_mem mn 3)))

end QSR.Integration.Ord.AxisField.Lower.ChainAW
