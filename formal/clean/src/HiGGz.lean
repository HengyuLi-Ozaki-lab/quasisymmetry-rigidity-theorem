import DefsGz
import RawGGe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionGz
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe FastGf PackT
open ReadingTi ReadingTi.Reader
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 980000000
set_option maxRecDepth 380000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {r : Remaining}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}

noncomputable def exprHiG : Term55 := (.sub (.sub (.sub (.add (.add (.mul (.lit 863) (.atom 7)) (.div (.mul (.mul (.mul (.lit 195) (.atom 7)) (.atom 3)) (.pow (.atom 2) 2)) (.atom 0))) (.div (.mul (.mul (.mul (.lit 432) (.atom 7)) (.pow (.atom 3) 2)) (.pow (.atom 2) 4)) (.pow (.atom 0) 2))) (.mul (.lit 171) (.atom 5))) (.div (.mul (.mul (.mul (.lit 108) (.atom 5)) (.atom 3)) (.pow (.atom 2) 2)) (.atom 0))) (.mul (.lit 1722) (.atom 6)))

noncomputable def normHiG : Term55 := (.div (.mul (.neg (.lit 3)) (.atom 1)) (.mul (.pow (.atom 0) 4) (.atom 2)))

noncomputable def diffHiG : Term55 := (.add (.pow (.atom 1) 2) (.div (.lit 1) (.lit 4)))

noncomputable def restHiG : Term55 := (.div (.add (.add (.add (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.sub (.sub (.sub (.sub (.add (.add (.sub (.sub (.add (.sub (.mul (.mul (.mul (.mul (.mul (.neg (.lit 7488)) (.atom 7)) (.atom 4)) (.atom 0)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2)) (.mul (.mul (.mul (.lit 919104) (.atom 7)) (.pow (.atom 0) 2)) (.pow (.atom 1) 6))) (.mul (.mul (.mul (.lit 377360) (.atom 7)) (.pow (.atom 0) 2)) (.pow (.atom 1) 4))) (.mul (.mul (.mul (.lit 572) (.atom 7)) (.pow (.atom 0) 2)) (.pow (.atom 1) 2))) (.mul (.mul (.lit 3452) (.atom 7)) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 958368) (.atom 7)) (.atom 0)) (.atom 3)) (.pow (.atom 1) 4)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 88656) (.atom 7)) (.atom 0)) (.atom 3)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.lit 780) (.atom 7)) (.atom 0)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.lit 33408) (.atom 7)) (.pow (.atom 3) 2)) (.pow (.atom 1) 2)) (.pow (.atom 2) 4))) (.mul (.mul (.mul (.lit 1728) (.atom 7)) (.pow (.atom 3) 2)) (.pow (.atom 2) 4))) (.mul (.mul (.mul (.lit 77760) (.atom 7)) (.pow (.atom 1) 2)) (.pow (.atom 2) 6))) (.mul (.mul (.mul (.lit 33408) (.atom 5)) (.pow (.atom 0) 2)) (.pow (.atom 1) 6))) (.mul (.mul (.mul (.lit 128496) (.atom 5)) (.pow (.atom 0) 2)) (.pow (.atom 1) 4))) (.mul (.mul (.mul (.lit 2304) (.atom 5)) (.pow (.atom 0) 2)) (.pow (.atom 1) 2))) (.mul (.mul (.lit 684) (.atom 5)) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 34560) (.atom 5)) (.atom 0)) (.atom 3)) (.pow (.atom 1) 4)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 1728) (.atom 5)) (.atom 0)) (.atom 3)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.lit 432) (.atom 5)) (.atom 0)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 121536) (.atom 6)) (.pow (.atom 0) 2)) (.pow (.atom 1) 4))) (.mul (.mul (.mul (.lit 63744) (.atom 6)) (.pow (.atom 0) 2)) (.pow (.atom 1) 2))) (.mul (.mul (.lit 6888) (.atom 6)) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 56160) (.atom 6)) (.atom 0)) (.atom 3)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2))) (.pow (.atom 0) 2))

theorem checkHiG : zeroCheck ((runCode exprHiG).plus
    (revised (lawHi.inspect rowG) normHiG diffHiG restHiG).neg)=true :=
  by decide +kernel

theorem readHiG {a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3 : ℂ} (rows : FieldRows h r)
    (j : p.Chart r (assign a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3) lawHi) (e : t^2=-1/4) :
    ((((((863 * A) + ((((195 * A) * l) * (w^2)) / a)) + ((((432 * A) * (l^2)) * (w^4)) / (a^2))) - (171 * M)) - ((((108 * M) * l) * (w^2)) / a)) - (1722 * N))=0 := by
  have v := j.zero rowG 2 rowG_test (g_ok r rows)
  have red := revised_zero j.mode.nz v normHiG diffHiG restHiG (by
    change ((t^2) + (((1:ℕ):ℂ) / ((4:ℕ):ℂ)))=0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred j.mode.nz red exprHiG checkHiG
  change ((((((((863:ℕ):ℂ) * A) + ((((((195:ℕ):ℂ) * A) * l) * (w^2)) / a)) + ((((((432:ℕ):ℂ) * A) * (l^2)) * (w^4)) / (a^2))) - (((171:ℕ):ℂ) * M)) - ((((((108:ℕ):ℂ) * M) * l) * (w^2)) / a)) - (((1722:ℕ):ℂ) * N))=0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FractionGz
