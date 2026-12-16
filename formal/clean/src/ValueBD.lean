import DefsBD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ExtraBD
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL JointAR RawAP StationAV



variable {n t w ξ L J H A C D : K} {n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀ : ResidueField O}

theorem corrections (co : ConstantsIn O) (nn : n₀≠0) (nt : t₀≠0)
    (hn : Reduces O n n₀) (ht : Reduces O t t₀) (hw : Reduces O w w₀) (hξ : Reduces O ξ ξ₀)
    (hL : Reduces O L L₀) (hJ : Reduces O J J₀) (hH : Reduces O H H₀) (hA : Reduces O A A₀)
    (hC : Reduces O C C₀) (hD : Reduces O D D₀) :
    Reduces O (alpha n t w ξ L J H A C D) (alpha n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀) ∧
    Reduces O (beta n t w ξ L J H A C D) (beta n₀ t₀ w₀ ξ₀ L₀ J₀ H₀ A₀ C₀ D₀) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hi := hn.inv nn
  have ho := ht.inv nt
  have k2 : Reduces O 2 2 := by simpa using num O 2
  have k3 : Reduces O 3 3 := by simpa using num O 3
  have k4 : Reduces O 4 4 := by simpa using num O 4
  have k5 : Reduces O 5 5 := by simpa using num O 5
  have k6 : Reduces O 6 6 := by simpa using num O 6
  have k7 : Reduces O 7 7 := by simpa using num O 7
  have k8 : Reduces O 8 8 := by simpa using num O 8
  have k9 : Reduces O 9 9 := by simpa using num O 9
  have k10 : Reduces O 10 10 := by simpa using num O 10
  have k11 : Reduces O 11 11 := by simpa using num O 11
  have k12 : Reduces O 12 12 := by simpa using num O 12
  have k13 : Reduces O 13 13 := by simpa using num O 13
  have k15 : Reduces O 15 15 := by simpa using num O 15
  have k16 : Reduces O 16 16 := by simpa using num O 16
  have k17 : Reduces O 17 17 := by simpa using num O 17
  have k19 : Reduces O 19 19 := by simpa using num O 19
  have k20 : Reduces O 20 20 := by simpa using num O 20
  have k21 : Reduces O 21 21 := by simpa using num O 21
  have k24 : Reduces O 24 24 := by simpa using num O 24
  have k27 : Reduces O 27 27 := by simpa using num O 27
  have k29 : Reduces O 29 29 := by simpa using num O 29
  have k30 : Reduces O 30 30 := by simpa using num O 30
  have k32 : Reduces O 32 32 := by simpa using num O 32
  have k35 : Reduces O 35 35 := by simpa using num O 35
  have k40 : Reduces O 40 40 := by simpa using num O 40
  have k41 : Reduces O 41 41 := by simpa using num O 41
  have k42 : Reduces O 42 42 := by simpa using num O 42
  have k44 : Reduces O 44 44 := by simpa using num O 44
  have k47 : Reduces O 47 47 := by simpa using num O 47
  have k48 : Reduces O 48 48 := by simpa using num O 48
  have k50 : Reduces O 50 50 := by simpa using num O 50
  have k53 : Reduces O 53 53 := by simpa using num O 53
  have k57 : Reduces O 57 57 := by simpa using num O 57
  have k59 : Reduces O 59 59 := by simpa using num O 59
  have k60 : Reduces O 60 60 := by simpa using num O 60
  have k63 : Reduces O 63 63 := by simpa using num O 63
  have k80 : Reduces O 80 80 := by simpa using num O 80
  have k82 : Reduces O 82 82 := by simpa using num O 82
  have k84 : Reduces O 84 84 := by simpa using num O 84
  have k89 : Reduces O 89 89 := by simpa using num O 89
  have k96 : Reduces O 96 96 := by simpa using num O 96
  have k98 : Reduces O 98 98 := by simpa using num O 98
  have k100 : Reduces O 100 100 := by simpa using num O 100
  have k117 : Reduces O 117 117 := by simpa using num O 117
  have k119 : Reduces O 119 119 := by simpa using num O 119
  have k120 : Reduces O 120 120 := by simpa using num O 120
  have k129 : Reduces O 129 129 := by simpa using num O 129
  have k150 : Reduces O 150 150 := by simpa using num O 150
  have k160 : Reduces O 160 160 := by simpa using num O 160
  have k163 : Reduces O 163 163 := by simpa using num O 163
  have k164 : Reduces O 164 164 := by simpa using num O 164
  have k167 : Reduces O 167 167 := by simpa using num O 167
  have k169 : Reduces O 169 169 := by simpa using num O 169
  have k172 : Reduces O 172 172 := by simpa using num O 172
  have k181 : Reduces O 181 181 := by simpa using num O 181
  have k192 : Reduces O 192 192 := by simpa using num O 192
  have k199 : Reduces O 199 199 := by simpa using num O 199
  have k205 : Reduces O 205 205 := by simpa using num O 205
  have k240 : Reduces O 240 240 := by simpa using num O 240
  have k260 : Reduces O 260 260 := by simpa using num O 260
  have k267 : Reduces O 267 267 := by simpa using num O 267
  have k300 : Reduces O 300 300 := by simpa using num O 300
  have k384 : Reduces O 384 384 := by simpa using num O 384
  have k476 : Reduces O 476 476 := by simpa using num O 476
  have k478 : Reduces O 478 478 := by simpa using num O 478
  have k480 : Reduces O 480 480 := by simpa using num O 480
  have k768 : Reduces O 768 768 := by simpa using num O 768
  have k960 : Reduces O 960 960 := by simpa using num O 960
  have d2 : (2:ResidueField O)≠0 := by norm_num
  have d4 : (4:ResidueField O)≠0 := by norm_num
  have d8 : (8:ResidueField O)≠0 := by norm_num
  have d16 : (16:ResidueField O)≠0 := by norm_num
  have d32 : (32:ResidueField O)≠0 := by norm_num
  constructor
  · exact (((((((((k11.mul hA).mul hi).div k2 d2).add
      ((hA.neg).div k4 d4)).add
      (((hC.neg).mul hi).add
      (hC.div k4 d4))).add
      (((((k3.mul hD).mul ho).div k4 d4).add
      ((k2.mul (hH.pow 2)).mul hi)).add
      (((hH.pow 2).neg).add
      (((k4.mul hH).mul hJ).mul hi)))).add
      ((((((k2.neg).mul hH).mul hJ).add
      (((k48.mul hH).mul hL).mul hi)).add
      ((((k24.neg).mul hH).mul hL).add
      ((((k4.neg).mul hH).mul (hi.pow 3)).mul ht))).add
      ((((((k3.neg).mul hH).mul (hi.pow 2)).mul ht).add
      (((k30.mul hH).mul (hi.pow 2)).mul hw)).add
      ((((k3.mul hH).mul hi).mul ht).add
      ((((k21.neg).mul hH).mul hi).mul hw))))).add
      ((((((((k6.neg).mul hH).mul hn).mul hξ).add
      (((hH.neg).mul ht).div k4 d4)).add
      (((k3.mul hH).mul hw).add
      ((k12.mul hH).mul hξ))).add
      ((((k4.mul (hJ.pow 2)).mul hi).add
      ((k2.neg).mul (hJ.pow 2))).add
      ((((k80.mul hJ).mul hL).mul hi).add
      (((k44.neg).mul hJ).mul hL)))).add
      (((((((k6.neg).mul hJ).mul (hi.pow 3)).mul ht).add
      ((((k3.neg).mul hJ).mul (hi.pow 2)).mul ht)).add
      ((((k50.mul hJ).mul (hi.pow 2)).mul hw).add
      ((((k7.mul hJ).mul hi).mul ht).div k2 d2))).add
      ((((((k41.neg).mul hJ).mul hi).mul hw).add
      ((((k8.neg).mul hJ).mul hn).mul hξ)).add
      ((((hJ.neg).mul ht).div k4 d4).add
      (((k6.mul hJ).mul hw).add
      ((k20.mul hJ).mul hξ))))))).add
      (((((((k384.mul (hL.pow 2)).mul hi).add
      ((k240.neg).mul (hL.pow 2))).add
      ((((k24.mul hL).mul (hi.pow 3)).mul ht).add
      ((((k98.neg).mul hL).mul (hi.pow 2)).mul ht))).add
      (((((k480.mul hL).mul (hi.pow 2)).mul hw).add
      ((((k59.mul hL).mul hi).mul ht).div k2 d2)).add
      (((((k478.neg).mul hL).mul hi).mul hw).add
      ((((k84.neg).mul hL).mul hn).mul hξ)))).add
      ((((((k57.mul hL).mul ht).div k4 d4).add
      ((k100.mul hL).mul hw)).add
      (((k192.mul hL).mul hξ).add
      (((k8.neg).mul (hi.pow 5)).mul (ht.pow 2)))).add
      (((((k29.mul (hi.pow 4)).mul (ht.pow 2)).div k4 d4).add
      (((k15.mul (hi.pow 4)).mul ht).mul hw)).add
      ((((k35.mul (hi.pow 3)).mul (ht.pow 2)).div k8 d8).add
      (((((k199.neg).mul (hi.pow 3)).mul ht).mul hw).div k4 d4))))).add
      ((((((k150.mul (hi.pow 3)).mul (hw.pow 2)).add
      ((((k27.neg).mul (hi.pow 2)).mul (ht.pow 2)).div k16 d16)).add
      (((((k117.mul (hi.pow 2)).mul ht).mul hw).div k4 d4).add
      (((k6.mul (hi.pow 2)).mul ht).mul hξ))).add
      (((((k205.neg).mul (hi.pow 2)).mul (hw.pow 2)).add
      ((((k5.neg).mul hi).mul (ht.pow 2)).div k32 d32)).add
      ((((((k89.neg).mul hi).mul ht).mul hw).div k16 d16).add
      (((((k63.neg).mul hi).mul ht).mul hξ).div k2 d2)))).add
      ((((((k163.mul hi).mul (hw.pow 2)).div k2 d2).add
      (((k120.mul hi).mul hw).mul hξ)).add
      (((((k7.mul hn).mul ht).mul hξ).div k8 d8).add
      (((k19.mul hn).mul hw).mul hξ))).add
      ((((k24.mul hn).mul (hξ.pow 2)).add
      ((ht.mul hw).div k32 d32)).add
      ((((k9.mul ht).mul hξ).div k2 d2).add
      ((((k11.neg).mul (hw.pow 2)).div k2 d2).add
      (((k82.neg).mul hw).mul hξ))))))))
  · exact (((((((((k11.neg).mul hA).mul hi).add
      (((k11.neg).mul hA).div k2 d2)).add
      (((k2.mul hC).mul hi).add
      (hC.div k2 d2))).add
      ((((((k3.neg).mul hD).mul ho).div k2 d2).add
      (((k4.neg).mul (hH.pow 2)).mul hi)).add
      ((k2.mul (hH.pow 2)).add
      ((((k8.neg).mul hH).mul hJ).mul hi)))).add
      (((((k4.mul hH).mul hJ).add
      ((((k96.neg).mul hH).mul hL).mul hi)).add
      (((k48.mul hH).mul hL).add
      (((k8.mul hH).mul (hi.pow 3)).mul ht))).add
      (((((k6.mul hH).mul (hi.pow 2)).mul ht).add
      ((((k60.neg).mul hH).mul (hi.pow 2)).mul hw)).add
      (((((k6.neg).mul hH).mul hi).mul ht).add
      (((k42.mul hH).mul hi).mul hw))))).add
      (((((((k12.mul hH).mul hn).mul hξ).add
      ((hH.mul ht).div k2 d2)).add
      ((((k6.neg).mul hH).mul hw).add
      (((k24.neg).mul hH).mul hξ))).add
      (((((k8.neg).mul (hJ.pow 2)).mul hi).add
      ((((k160.neg).mul hJ).mul hL).mul hi)).add
      (((k8.mul hJ).mul hL).add
      (((k12.mul hJ).mul (hi.pow 3)).mul ht)))).add
      ((((((k12.mul hJ).mul (hi.pow 2)).mul ht).add
      ((((k100.neg).mul hJ).mul (hi.pow 2)).mul hw)).add
      (((((k6.neg).mul hJ).mul hi).mul ht).add
      (((k32.mul hJ).mul hi).mul hw))).add
      ((((((k4.neg).mul hJ).mul hn).mul hξ).add
      ((((k5.neg).mul hJ).mul ht).div k2 d2)).add
      (((k17.mul hJ).mul hw).add
      ((((k40.neg).mul hJ).mul hξ).add
      (((k768.neg).mul (hL.pow 2)).mul hi))))))).add
      ((((((k96.mul (hL.pow 2)).add
      ((((k48.neg).mul hL).mul (hi.pow 3)).mul ht)).add
      ((((k172.mul hL).mul (hi.pow 2)).mul ht).add
      ((((k960.neg).mul hL).mul (hi.pow 2)).mul hw))).add
      ((((((k29.neg).mul hL).mul hi).mul ht).add
      (((k476.mul hL).mul hi).mul hw)).add
      (((((k24.neg).mul hL).mul hn).mul hξ).add
      ((((k119.neg).mul hL).mul ht).div k2 d2)))).add
      (((((k164.mul hL).mul hw).add
      (((k384.neg).mul hL).mul hξ)).add
      (((k16.mul (hi.pow 5)).mul (ht.pow 2)).add
      ((((k13.neg).mul (hi.pow 4)).mul (ht.pow 2)).div k2 d2))).add
      ((((((k30.neg).mul (hi.pow 4)).mul ht).mul hw).add
      (((k7.neg).mul (hi.pow 3)).mul (ht.pow 2))).add
      (((((k169.mul (hi.pow 3)).mul ht).mul hw).div k2 d2).add
      ((((k300.neg).mul (hi.pow 3)).mul (hw.pow 2)).add
      (((k47.mul (hi.pow 2)).mul (ht.pow 2)).div k8 d8)))))).add
      (((((((((k267.neg).mul (hi.pow 2)).mul ht).mul hw).div k4 d4).add
      ((((k12.neg).mul (hi.pow 2)).mul ht).mul hξ)).add
      (((k260.mul (hi.pow 2)).mul (hw.pow 2)).add
      (((k13.mul hi).mul (ht.pow 2)).div k8 d8))).add
      (((((((k181.neg).mul hi).mul ht).mul hw).div k8 d8).add
      (((k57.mul hi).mul ht).mul hξ)).add
      ((((k129.mul hi).mul (hw.pow 2)).div k2 d2).add
      ((((k240.neg).mul hi).mul hw).mul hξ)))).add
      ((((((k24.neg).mul (hn.pow 2)).mul (hξ.pow 2)).add
      ((((k9.neg).mul hn).mul ht).mul hξ)).add
      ((((k53.mul hn).mul hw).mul hξ).add
      (((k48.neg).mul hn).mul (hξ.pow 2)))).add
      (((((k7.neg).mul (ht.pow 2)).div k16 d16).add
      ((k10.mul ht).mul hw)).add
      (((ht.mul hξ).div k2 d2).add
      ((((k167.neg).mul (hw.pow 2)).div k4 d4).add
      ((k44.mul hw).mul hξ))))))))

end QSR.Integration.Ord.AxisField.Lower.ExtraBD
