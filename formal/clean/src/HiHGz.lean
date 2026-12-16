import DefsGz
import RawHGe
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

noncomputable def exprHiH : Term55 := (.add (.add (.sub (.mul (.lit 7) (.atom 7)) (.div (.mul (.mul (.mul (.lit 36) (.atom 7)) (.atom 3)) (.pow (.atom 2) 2)) (.atom 0))) (.mul (.lit 9) (.atom 5))) (.mul (.lit 30) (.atom 6)))

noncomputable def normHiH : Term55 := (.div (.lit 3) (.pow (.atom 0) 3))

noncomputable def diffHiH : Term55 := (.add (.pow (.atom 1) 2) (.div (.lit 1) (.lit 4)))

noncomputable def restHiH : Term55 := (.div (.sub (.sub (.add (.add (.add (.mul (.mul (.mul (.neg (.lit 364)) (.atom 7)) (.atom 0)) (.pow (.atom 1) 2)) (.mul (.mul (.lit 60) (.atom 7)) (.atom 0))) (.mul (.mul (.mul (.lit 192) (.atom 7)) (.atom 3)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 264) (.atom 5)) (.atom 0)) (.pow (.atom 1) 2))) (.mul (.mul (.lit 36) (.atom 5)) (.atom 0))) (.mul (.mul (.lit 300) (.atom 6)) (.atom 0))) (.atom 0))

theorem checkHiH : zeroCheck ((runCode exprHiH).plus
    (revised (lawHi.inspect rowH) normHiH diffHiH restHiH).neg)=true :=
  by decide +kernel

theorem readHiH {a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3 : ℂ} (rows : FieldRows h r)
    (j : p.Chart r (assign a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3) lawHi) (e : t^2=-1/4) :
    ((((7 * A) - ((((36 * A) * l) * (w^2)) / a)) + (9 * M)) + (30 * N))=0 := by
  have v := j.zero rowH 1 rowH_test (h_ok r rows)
  have red := revised_zero j.mode.nz v normHiH diffHiH restHiH (by
    change ((t^2) + (((1:ℕ):ℂ) / ((4:ℕ):ℂ)))=0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred j.mode.nz red exprHiH checkHiH
  change ((((((7:ℕ):ℂ) * A) - ((((((36:ℕ):ℂ) * A) * l) * (w^2)) / a)) + (((9:ℕ):ℂ) * M)) + (((30:ℕ):ℂ) * N))=0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FractionGz
