import NodeTF
import PolyHTF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y : K} {d v w a b : ResidueField O}


open FastGe
variable {p : Frame h O E s ρ d} {i : ℂ} {r : Remaining} {χ ι A B C : ResidueField O}

noncomputable def rateH : Term55 := (.div (.mul (.neg (.pow (.atom 2) 2)) (.sub (.sub (.add (.sub (.sub (.add (.add (.sub (.mul (.mul (.mul (.mul (.lit 10) (.atom 32)) (.atom 29)) (.atom 27)) (.pow (.atom 31) 3)) (.mul (.mul (.mul (.mul (.lit 169) (.atom 32)) (.atom 29)) (.atom 27)) (.pow (.atom 31) 2))) (.mul (.mul (.mul (.mul (.lit 447) (.atom 32)) (.atom 29)) (.atom 27)) (.atom 31))) (.mul (.mul (.mul (.lit 774) (.atom 32)) (.atom 29)) (.atom 27))) (.mul (.mul (.lit 540) (.atom 33)) (.atom 29))) (.mul (.mul (.lit 144) (.atom 34)) (.pow (.atom 31) 3))) (.mul (.mul (.lit 936) (.atom 34)) (.pow (.atom 31) 2))) (.mul (.mul (.lit 1296) (.atom 34)) (.atom 31))) (.mul (.lit 5184) (.atom 34)))) (.lit 2))

theorem readH_ok : zeroCheck ((runCode rateH).plus
    (FastGe.Dual.expand feed mainH).rate.neg)=true := by decide +kernel

theorem readH (r : Remaining)
    (ok : ∀ j, Tracks p (symbols p r χ ι A B C) (inputs h r i j) (feed j))
    (eq : mainH.read (inputs h r i)=0) :
    (((-((putConstant p.co ((m.a):ℂ)) ^ 2)) * ((((((((((((10 * A) * ι) * χ) * (d ^ 3)) - ((((169 * A) * ι) * χ) * (d ^ 2))) + ((((447 * A) * ι) * χ) * d)) + (((774 * A) * ι) * χ)) - ((540 * B) * ι)) - ((144 * C) * (d ^ 3))) + ((936 * C) * (d ^ 2))) - ((1296 * C) * d)) - (5184 * C))) / 2)=0 := by
  have z := Tracks.infer (symbols_ne p r χ ι A B C)
    (Tracks.eval _ feed ok mainH) eq rateH readH_ok
  change (((-((putConstant p.co ((m.a):ℂ)) ^ 2)) * ((((((((((((((10:ℕ):ResidueField O) * A) * ι) * χ) * (d ^ 3)) - ((((((169:ℕ):ResidueField O) * A) * ι) * χ) * (d ^ 2))) + ((((((447:ℕ):ResidueField O) * A) * ι) * χ) * d)) + (((((774:ℕ):ResidueField O) * A) * ι) * χ)) - ((((540:ℕ):ResidueField O) * B) * ι)) - ((((144:ℕ):ResidueField O) * C) * (d ^ 3))) + ((((936:ℕ):ResidueField O) * C) * (d ^ 2))) - ((((1296:ℕ):ResidueField O) * C) * d)) - (((5184:ℕ):ResidueField O) * C))) / ((2:ℕ):ResidueField O))=0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_one] using z

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
