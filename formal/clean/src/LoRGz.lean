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

noncomputable def exprLoR : Term55 := (.sub (.sub (.mul (.lit 85) (.pow (.atom 7) 2)) (.mul (.lit 60) (.atom 5))) (.mul (.lit 24) (.atom 6)))

noncomputable def normLoR : Term55 := (.div (.lit 25) (.mul (.mul (.lit 9) (.atom 0)) (.pow (.atom 2) 2)))

noncomputable def diffLoR : Term55 := (.add (.pow (.atom 1) 2) (.lit 1))

noncomputable def restLoR : Term55 := (.add (.add (.div (.mul (.neg (.lit 275)) (.pow (.atom 7) 2)) (.lit 3)) (.mul (.lit 80) (.atom 5))) (.mul (.lit 24) (.atom 6)))

theorem checkLoR : zeroCheck ((runCode exprLoR).plus
    (revised (lawLo.inspect rowR) normLoR diffLoR restLoR).neg)=true :=
  by decide +kernel

theorem readLoR {a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3 : ℂ} (rows : FieldRows h r)
    (j : p.Chart r (assign a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3) lawLo) (e : t^2=-1) :
    (((85 * (A^2)) - (60 * M)) - (24 * N))=0 := by
  have v := j.zero rowR 0 rowR_test (correctLower r rows)
  have red := revised_zero j.mode.nz v normLoR diffLoR restLoR (by
    change ((t^2) + ((1:ℕ):ℂ))=0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred j.mode.nz red exprLoR checkLoR
  change (((((85:ℕ):ℂ) * (A^2)) - (((60:ℕ):ℂ) * M)) - (((24:ℕ):ℂ) * N))=0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FractionGz
