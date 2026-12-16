import DefsGz
import RawJGe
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

noncomputable def exprLoJ : Term55 := (.add (.add (.mul (.lit 3745) (.pow (.atom 7) 2)) (.mul (.lit 2430) (.atom 5))) (.mul (.lit 2052) (.atom 6)))

noncomputable def normLoJ : Term55 := (.div (.lit 75) (.mul (.mul (.lit 8) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)))

noncomputable def diffLoJ : Term55 := (.add (.pow (.atom 1) 2) (.lit 1))

noncomputable def restLoJ : Term55 := (.sub (.sub (.add (.add (.sub (.mul (.mul (.neg (.lit 9990)) (.pow (.atom 7) 2)) (.pow (.atom 1) 2)) (.mul (.lit 2395) (.pow (.atom 7) 2))) (.mul (.mul (.lit 14220) (.atom 5)) (.pow (.atom 1) 2))) (.mul (.lit 2970) (.atom 5))) (.mul (.mul (.lit 28800) (.atom 6)) (.pow (.atom 1) 2))) (.mul (.lit 2052) (.atom 6)))

theorem checkLoJ : zeroCheck ((runCode exprLoJ).plus
    (revised (lawLo.inspect rowJ) normLoJ diffLoJ restLoJ).neg)=true :=
  by decide +kernel

theorem readLoJ {a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3 : ℂ} (rows : FieldRows h r)
    (j : p.Chart r (assign a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3) lawLo) (e : t^2=-1) :
    (((3745 * (A^2)) + (2430 * M)) + (2052 * N))=0 := by
  have v := j.zero rowJ 0 rowJ_test (SmallAB.sweep_correct r rows)
  have red := revised_zero j.mode.nz v normLoJ diffLoJ restLoJ (by
    change ((t^2) + ((1:ℕ):ℂ))=0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred j.mode.nz red exprLoJ checkLoJ
  change (((((3745:ℕ):ℂ) * (A^2)) + (((2430:ℕ):ℂ) * M)) + (((2052:ℕ):ℂ) * N))=0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.FractionGz
