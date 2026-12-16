import DefsGz
import RawRGe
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

noncomputable def exprHiR : Term55 := (.sub (.mul (.lit 9) (.atom 7)) (.mul (.lit 8) (.atom 6)))

noncomputable def normHiR : Term55 := (.div (.mul (.neg (.lit 4)) (.atom 1)) (.pow (.atom 0) 2))

noncomputable def diffHiR : Term55 := (.add (.pow (.atom 1) 2) (.div (.lit 1) (.lit 4)))

noncomputable def restHiR : Term55 := (.add (.sub (.sub (.mul (.mul (.lit 32) (.atom 7)) (.pow (.atom 1) 2)) (.mul (.lit 36) (.atom 7))) (.mul (.mul (.lit 32) (.atom 5)) (.pow (.atom 1) 2))) (.mul (.lit 32) (.atom 6)))

theorem checkHiR : zeroCheck ((runCode exprHiR).plus
    (revised (lawHi.inspect rowR) normHiR diffHiR restHiR).neg)=true :=
  by decide +kernel

theorem readHiR {a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3 : ℂ} (rows : FieldRows h r)
    (j : p.Chart r (assign a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3) lawHi) (e : t^2=-1/4) :
    ((9 * A) - (8 * N))=0 := by
  have v := j.zero rowR 0 rowR_test (correctLower r rows)
  have red := revised_zero j.mode.nz v normHiR diffHiR restHiR (by
    change ((t^2) + (((1:ℕ):ℂ) / ((4:ℕ):ℂ)))=0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred j.mode.nz red exprHiR checkHiR
  change ((((9:ℕ):ℂ) * A) - (((8:ℕ):ℂ) * N))=0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FractionGz
