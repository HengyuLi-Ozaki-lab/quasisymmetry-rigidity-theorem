import NodeTF
import PolyRTF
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

noncomputable def rateR : Term55 := (.add (.div (.neg (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.sub (.mul (.mul (.mul (.mul (.lit 10) (.atom 32)) (.atom 2)) (.atom 27)) (.pow (.atom 31) 2)) (.mul (.mul (.mul (.mul (.lit 19) (.atom 32)) (.atom 2)) (.atom 27)) (.atom 31))) (.mul (.mul (.mul (.lit 123) (.atom 32)) (.atom 2)) (.atom 27))) (.mul (.mul (.mul (.mul (.lit 6) (.atom 33)) (.atom 2)) (.atom 3)) (.atom 4))) (.mul (.mul (.mul (.lit 24) (.atom 33)) (.atom 2)) (.atom 6))) (.mul (.mul (.lit 48) (.atom 33)) (.atom 2))) (.mul (.mul (.mul (.lit 12) (.atom 33)) (.atom 3)) (.atom 8))) (.mul (.mul (.mul (.mul (.lit 144) (.atom 34)) (.atom 29)) (.atom 2)) (.pow (.atom 31) 2))) (.mul (.mul (.mul (.mul (.lit 72) (.atom 34)) (.atom 29)) (.atom 2)) (.atom 31))) (.mul (.mul (.mul (.lit 432) (.atom 34)) (.atom 29)) (.atom 2)))) (.lit 6)) (.mul (.div (.mul (.mul (.mul (.mul (.mul (.lit 5) (.atom 32)) (.atom 2)) (.atom 27)) (.add (.atom 31) (.lit 3))) (.sub (.mul (.lit 2) (.atom 31)) (.lit 5))) (.lit 6)) (.add (.pow (.atom 29) 2) (.lit 1))))

theorem readR_ok : zeroCheck ((runCode rateR).plus
    (FastGe.Dual.expand feed mainR).rate.neg)=true := by decide +kernel

theorem readR (r : Remaining)
    (ok : ∀ j, Tracks p (symbols p r χ ι A B C) (inputs h r i j) (feed j))
    (eq : mainR.read (inputs h r i)=0) :
    (((-(((((((((((((10 * A) * (putConstant p.co ((m.a):ℂ))) * χ) * (d ^ 2)) - ((((19 * A) * (putConstant p.co ((m.a):ℂ))) * χ) * d)) - (((123 * A) * (putConstant p.co ((m.a):ℂ))) * χ)) - ((((6 * B) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * (putConstant p.co ((m.lam):ℂ)))) + (((24 * B) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((r.p₂ 0):ℂ)))) + ((48 * B) * (putConstant p.co ((m.a):ℂ)))) - (((12 * B) * (putConstant p.co ((m.b):ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ)))) - ((((144 * C) * ι) * (putConstant p.co ((m.a):ℂ))) * (d ^ 2))) - ((((72 * C) * ι) * (putConstant p.co ((m.a):ℂ))) * d)) + (((432 * C) * ι) * (putConstant p.co ((m.a):ℂ))))) / 6) + (((((((5 * A) * (putConstant p.co ((m.a):ℂ))) * χ) * (d + 3)) * ((2 * d) - 5)) / 6) * ((ι ^ 2) + 1)))=0 := by
  have z := Tracks.infer (symbols_ne p r χ ι A B C)
    (Tracks.eval _ feed ok mainR) eq rateR readR_ok
  change (((-(((((((((((((((10:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * χ) * (d ^ 2)) - ((((((19:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * χ) * d)) - (((((123:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * χ)) - ((((((6:ℕ):ResidueField O) * B) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * (putConstant p.co ((m.lam):ℂ)))) + (((((24:ℕ):ResidueField O) * B) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((r.p₂ 0):ℂ)))) + ((((48:ℕ):ResidueField O) * B) * (putConstant p.co ((m.a):ℂ)))) - (((((12:ℕ):ResidueField O) * B) * (putConstant p.co ((m.b):ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ)))) - ((((((144:ℕ):ResidueField O) * C) * ι) * (putConstant p.co ((m.a):ℂ))) * (d ^ 2))) - ((((((72:ℕ):ResidueField O) * C) * ι) * (putConstant p.co ((m.a):ℂ))) * d)) + (((((432:ℕ):ResidueField O) * C) * ι) * (putConstant p.co ((m.a):ℂ))))) / ((6:ℕ):ResidueField O)) + (((((((((5:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * χ) * (d + ((3:ℕ):ResidueField O))) * ((((2:ℕ):ResidueField O) * d) - ((5:ℕ):ResidueField O))) / ((6:ℕ):ResidueField O)) * ((ι ^ 2) + ((1:ℕ):ResidueField O))))=0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_one] using z

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
