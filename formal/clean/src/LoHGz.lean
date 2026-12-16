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

noncomputable def exprLoH : Term55 := (.sub (.sub (.mul (.lit 520) (.pow (.atom 7) 2)) (.mul (.lit 195) (.atom 5))) (.mul (.lit 18) (.atom 6)))

noncomputable def normLoH : Term55 := (.div (.mul (.neg (.lit 25)) (.atom 1)) (.mul (.mul (.lit 4) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)))

noncomputable def diffLoH : Term55 := (.add (.pow (.atom 1) 2) (.lit 1))

noncomputable def restLoH : Term55 := (.add (.sub (.add (.sub (.sub (.div (.mul (.mul (.lit 1175) (.pow (.atom 7) 2)) (.pow (.atom 1) 2)) (.lit 3)) (.mul (.lit 520) (.pow (.atom 7) 2))) (.mul (.mul (.lit 290) (.atom 5)) (.pow (.atom 1) 2))) (.mul (.lit 195) (.atom 5))) (.mul (.mul (.lit 12) (.atom 6)) (.pow (.atom 1) 2))) (.mul (.lit 18) (.atom 6)))

theorem checkLoH : zeroCheck ((runCode exprLoH).plus
    (revised (lawLo.inspect rowH) normLoH diffLoH restLoH).neg)=true :=
  by decide +kernel

theorem readLoH {a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3 : ℂ} (rows : FieldRows h r)
    (j : p.Chart r (assign a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3) lawLo) (e : t^2=-1) :
    (((520 * (A^2)) - (195 * M)) - (18 * N))=0 := by
  have v := j.zero rowH 1 rowH_test (h_ok r rows)
  have red := revised_zero j.mode.nz v normLoH diffLoH restLoH (by
    change ((t^2) + ((1:ℕ):ℂ))=0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred j.mode.nz red exprLoH checkLoH
  change (((((520:ℕ):ℂ) * (A^2)) - (((195:ℕ):ℂ) * M)) - (((18:ℕ):ℂ) * N))=0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FractionGz
