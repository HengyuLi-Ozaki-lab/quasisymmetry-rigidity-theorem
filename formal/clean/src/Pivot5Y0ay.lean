import Pivot4Y0ay
import ReadJ5He
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]


noncomputable def sol10 : Term55 := (.div (.add (.add (.add (.add (.mul (.neg (.lit 3)) (.pow (.atom 2) 2)) (.mul (.lit 24) (.mul (.atom 2) (.atom 14)))) (.add (.mul (.lit 320) (.pow (.atom 0) 6)) (.mul (.mul (.neg (.lit 18)) (.atom 1)) (.mul (.atom 2) (.atom 3))))) (.add (.add (.mul (.mul (.lit 36) (.atom 1)) (.mul (.atom 2) (.atom 13))) (.mul (.lit 15) (.mul (.pow (.atom 0) 4) (.atom 1)))) (.add (.mul (.lit 162) (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 2))) (.mul (.mul (.lit 13) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 3)))))) (.add (.add (.add (.mul (.mul (.neg (.lit 18)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 13))) (.mul (.mul (.neg (.lit 27)) (.pow (.atom 0) 4)) (.mul (.atom 3) (.atom 13)))) (.add (.mul (.lit 27) (.mul (.pow (.atom 0) 4) (.pow (.atom 13) 2))) (.mul (.neg (.lit 41)) (.mul (.pow (.atom 0) 6) (.atom 5))))) (.add (.add (.mul (.mul (.lit 48) (.pow (.atom 0) 2)) (.mul (.atom 13) (.atom 14))) (.mul (.mul (.neg (.lit 24)) (.pow (.atom 0) 2)) (.mul (.atom 3) (.atom 14)))) (.add (.mul (.mul (.neg (.lit 1)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 3) (.atom 5)))) (.add (.mul (.mul (.lit 2) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 5) (.atom 13)))) (.mul (.mul (.neg (.lit 1)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 4)))))))) (.lit 240))
theorem cert10 : Series0ax.lift tab10 rawB4
    (pair 80 0 0 35 false sol10)=true := by decide +kernel
theorem obtain10 [CharZero E] {σ : ℕ→E} (f : Fact σ) : σ 35=ev σ sol10 :=
  pivot f (path10 f) (eqB4 f) cert10 (by decide)

noncomputable def tab11 : Vec := Series0ax.simple tab10 35 sol10
theorem path11 [CharZero E] {σ : ℕ→E} (f : Fact σ) : Under σ tab11 :=
  basisStep f (path10 f) (obtain10 f)

noncomputable def sol11 : Term55 := (.div (.add (.add (.add (.add (.mul (.neg (.lit 432)) (.mul (.atom 0) (.pow (.atom 1) 2))) (.mul (.neg (.lit 288)) (.mul (.atom 13) (.atom 15)))) (.add (.mul (.lit 144) (.mul (.atom 3) (.atom 15))) (.mul (.mul (.neg (.lit 96)) (.atom 0)) (.mul (.atom 3) (.atom 14))))) (.add (.add (.mul (.mul (.neg (.lit 144)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 3) (.atom 13)))) (.mul (.mul (.lit 144) (.atom 0)) (.mul (.atom 1) (.pow (.atom 13) 2)))) (.add (.mul (.mul (.lit 192) (.atom 0)) (.mul (.atom 13) (.atom 14))) (.add (.mul (.mul (.neg (.lit 84)) (.atom 0)) (.mul (.atom 2) (.atom 13))) (.mul (.mul (.lit 60) (.atom 0)) (.mul (.atom 2) (.atom 3))))))) (.add (.add (.add (.mul (.lit 1620) (.mul (.pow (.atom 0) 3) (.atom 1))) (.mul (.neg (.lit 48)) (.pow (.atom 0) 5))) (.add (.mul (.neg (.lit 60)) (.mul (.pow (.atom 0) 3) (.pow (.atom 13) 2))) (.mul (.mul (.lit 60) (.pow (.atom 0) 3)) (.mul (.atom 3) (.atom 13))))) (.add (.add (.mul (.neg (.lit 4)) (.mul (.pow (.atom 0) 5) (.atom 5))) (.mul (.mul (.neg (.lit 5)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 3) (.atom 5))))) (.add (.mul (.mul (.lit 10) (.atom 0)) (.mul (.atom 2) (.mul (.atom 5) (.atom 13)))) (.add (.mul (.mul (.neg (.lit 168)) (.pow (.atom 0) 3)) (.mul (.atom 1) (.atom 5))) (.mul (.mul (.neg (.lit 6)) (.atom 0)) (.mul (.atom 2) (.atom 4)))))))) (.lit 288))
theorem cert11 : Series0ax.lift tab11 rawR5
    (pair 3072 1 0 18 false sol11)=true := by decide +kernel
theorem obtain11 [CharZero E] {σ : ℕ→E} (f : Fact σ) : σ 18=ev σ sol11 :=
  pivot f (path11 f) (eqR5 f) cert11 (by decide)

noncomputable def tab12 : Vec := Series0ax.simple tab11 18 sol11
theorem path12 [CharZero E] {σ : ℕ→E} (f : Fact σ) : Under σ tab12 :=
  basisStep f (path11 f) (obtain11 f)

noncomputable def sol12 : Term55 := (.div (.add (.add (.add (.add (.add (.mul (.mul (.lit 2592) (.atom 1)) (.mul (.atom 15) (.atom 0))) (.mul (.mul (.neg (.lit 432)) (.pow (.atom 0) 2)) (.mul (.pow (.atom 1) 2) (.atom 13)))) (.add (.mul (.mul (.neg (.lit 2736)) (.pow (.atom 0) 2)) (.mul (.atom 1) (.atom 14))) (.add (.mul (.mul (.lit 216) (.pow (.atom 0) 2)) (.mul (.pow (.atom 1) 2) (.atom 3))) (.mul (.lit 6360) (.mul (.pow (.atom 0) 3) (.atom 15)))))) (.add (.add (.mul (.mul (.lit 576) (.atom 3)) (.mul (.atom 13) (.mul (.atom 15) (.atom 0)))) (.add (.mul (.mul (.neg (.lit 144)) (.pow (.atom 3) 2)) (.mul (.atom 15) (.atom 0))) (.mul (.mul (.neg (.lit 1296)) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (.atom 13) (.atom 14)))))) (.add (.mul (.mul (.neg (.lit 5310)) (.pow (.atom 0) 2)) (.mul (.atom 1) (.atom 2))) (.add (.mul (.mul (.lit 282) (.pow (.atom 0) 2)) (.mul (.atom 1) (.mul (.atom 2) (.atom 5)))) (.mul (.mul (.neg (.lit 741)) (.pow (.atom 0) 4)) (.mul (.atom 1) (.atom 3))))))) (.add (.add (.add (.mul (.mul (.lit 288) (.pow (.atom 0) 2)) (.mul (.pow (.atom 3) 2) (.atom 14))) (.mul (.mul (.neg (.lit 216)) (.pow (.atom 0) 2)) (.mul (.atom 1) (.mul (.atom 3) (.pow (.atom 13) 2))))) (.add (.mul (.mul (.lit 72) (.pow (.atom 0) 2)) (.mul (.atom 1) (.mul (.pow (.atom 3) 2) (.atom 13)))) (.add (.mul (.neg (.lit 4848)) (.mul (.pow (.atom 0) 4) (.atom 14))) (.mul (.mul (.neg (.lit 246)) (.pow (.atom 0) 4)) (.mul (.atom 1) (.atom 13)))))) (.add (.add (.mul (.mul (.lit 1296) (.pow (.atom 0) 2)) (.mul (.pow (.atom 13) 2) (.atom 14))) (.add (.mul (.mul (.neg (.lit 94)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.pow (.atom 13) 2))) (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.mul (.atom 5) (.atom 13))))) (.add (.mul (.neg (.lit 72)) (.mul (.pow (.atom 2) 2) (.atom 13))) (.add (.mul (.mul (.lit 458) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 3) (.atom 13)))) (.mul (.mul (.neg (.lit 317)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.pow (.atom 3) 2)))))))) (.add (.add (.add (.add (.mul (.mul (.neg (.lit 8)) (.pow (.atom 2) 2)) (.mul (.atom 3) (.atom 5))) (.mul (.lit 36) (.mul (.pow (.atom 2) 2) (.atom 3)))) (.add (.mul (.lit 8136) (.mul (.pow (.atom 0) 4) (.atom 2))) (.add (.mul (.mul (.lit 48) (.pow (.atom 0) 4)) (.mul (.atom 5) (.atom 14))) (.mul (.neg (.lit 460)) (.mul (.pow (.atom 0) 6) (.atom 3)))))) (.add (.add (.mul (.mul (.neg (.lit 886)) (.pow (.atom 0) 4)) (.mul (.atom 2) (.atom 5))) (.add (.mul (.lit 2968) (.mul (.pow (.atom 0) 6) (.atom 13))) (.mul (.neg (.lit 174)) (.mul (.pow (.atom 0) 4) (.pow (.atom 13) 3))))) (.add (.mul (.mul (.neg (.lit 51)) (.pow (.atom 0) 4)) (.mul (.pow (.atom 3) 2) (.atom 13))) (.add (.mul (.mul (.lit 86) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 5) (.pow (.atom 13) 2)))) (.mul (.mul (.lit 549) (.pow (.atom 0) 4)) (.mul (.atom 3) (.pow (.atom 13) 2))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 54)) (.mul (.pow (.atom 0) 2) (.atom 2))) (.mul (.atom 3) (.mul (.atom 5) (.atom 13)))) (.add (.mul (.mul (.lit 125) (.pow (.atom 0) 6)) (.mul (.atom 3) (.atom 5))) (.mul (.mul (.neg (.lit 12)) (.pow (.atom 0) 4)) (.mul (.atom 2) (.pow (.atom 5) 2))))) (.add (.mul (.mul (.lit 358) (.pow (.atom 0) 6)) (.mul (.atom 5) (.atom 13))) (.add (.mul (.mul (.lit 13) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.pow (.atom 3) 2) (.atom 5)))) (.mul (.mul (.lit 96) (.pow (.atom 0) 4)) (.mul (.atom 1) (.mul (.atom 3) (.atom 5))))))) (.add (.add (.mul (.mul (.neg (.lit 192)) (.pow (.atom 0) 4)) (.mul (.atom 1) (.mul (.atom 5) (.atom 13)))) (.add (.mul (.mul (.lit 119) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 3) (.atom 4)))) (.mul (.mul (.neg (.lit 228)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 4) (.atom 13)))))) (.add (.mul (.mul (.lit 144) (.pow (.atom 0) 2)) (.mul (.atom 1) (.pow (.atom 13) 3))) (.add (.mul (.mul (.neg (.lit 42)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 12))) (.mul (.mul (.neg (.lit 576)) (.pow (.atom 13) 2)) (.mul (.atom 15) (.atom 0))))))))) (.mul (.lit 2880) (.atom 0)))
theorem cert12 : Series0ax.lift tab12 rawH5
    (pair 46080 2 0 25 false sol12)=true := by decide +kernel
theorem obtain12 [CharZero E] {σ : ℕ→E} (f : Fact σ) : σ 25=ev σ sol12 :=
  pivot f (path12 f) (eqH5 f) cert12 (by decide)

noncomputable def tab13 : Vec := Series0ax.simple tab12 25 sol12
theorem path13 [CharZero E] {σ : ℕ→E} (f : Fact σ) : Under σ tab13 :=
  basisStep f (path12 f) (obtain12 f)

noncomputable def sol13 : Term55 := (.div (.add (.add (.add (.mul (.neg (.lit 120)) (.mul (.atom 1) (.atom 2))) (.mul (.neg (.lit 288)) (.mul (.pow (.atom 0) 4) (.atom 13)))) (.add (.mul (.lit 8) (.mul (.pow (.atom 13) 2) (.atom 2))) (.add (.mul (.mul (.lit 92) (.pow (.atom 0) 2)) (.mul (.atom 5) (.atom 2))) (.mul (.neg (.lit 168)) (.mul (.pow (.atom 0) 2) (.atom 2)))))) (.add (.add (.mul (.mul (.neg (.lit 12)) (.atom 3)) (.mul (.atom 13) (.atom 2))) (.add (.mul (.neg (.lit 3)) (.mul (.pow (.atom 3) 2) (.atom 2))) (.mul (.mul (.lit 24) (.pow (.atom 0) 4)) (.mul (.atom 5) (.atom 13))))) (.add (.mul (.mul (.neg (.lit 6)) (.pow (.atom 0) 2)) (.mul (.pow (.atom 5) 2) (.atom 2))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 4)) (.mul (.atom 13) (.atom 2))) (.mul (.mul (.lit 5) (.atom 3)) (.mul (.atom 4) (.atom 2))))))) (.mul (.lit 2) (.atom 2)))
theorem cert13 : Series0ax.lift tab13 rawJ5
    (pair 6144 2 1 12 true sol13)=true := by decide +kernel
theorem obtain13 [CharZero E] {σ : ℕ→E} (f : Fact σ) : σ 12=ev σ sol13 :=
  pivot f (path13 f) (eqJ5 f) cert13 (by decide)

noncomputable def tab14x0 : Vec := Series0ax.simple tab13 12 sol13
theorem path14x0 [CharZero E] {σ : ℕ→E} (f : Fact σ) : Under σ tab14x0 :=
  basisStep f (path13 f) (obtain13 f)

noncomputable def tab14x1 : Vec := Series0ax.update tab14x0 24 sol6
theorem path14x1 [CharZero E] {σ : ℕ→E} (f : Fact σ) : Under σ tab14x1 :=
  fresh f (path14x0 f) (obtain6 f)

noncomputable def tab14 : Vec := Series0ax.update tab14x1 25 sol12
theorem path14 [CharZero E] {σ : ℕ→E} (f : Fact σ) : Under σ tab14 :=
  fresh f (path14x1 f) (obtain12 f)

end QSR.Integration.Ord.AxisField.Lower.Series0ax
