import SlotsTM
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
namespace CommonTM
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

set_option maxHeartbeats 2400000000
set_option maxRecDepth 400000

noncomputable def eqPin : Expr68 := (.add (.add (.add (.mul (.neg (.lit 4)) (.mul (.atom 2) (.pow (.atom 1) 2))) (.add (.mul (.mul (.neg (.lit 56)) (.atom 1)) (.mul (.atom 2) (.pow (.atom 18) 2))) (.mul (.mul (.neg (.lit 16)) (.atom 1)) (.mul (.atom 2) (.atom 20))))) (.add (.add (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 2) (.atom 19))) (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.atom 6) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.lit 2) (.atom 3)) (.mul (.atom 8) (.pow (.atom 1) 2))) (.mul (.mul (.lit 4) (.atom 2)) (.mul (.atom 19) (.pow (.atom 1) 2)))))) (.add (.add (.add (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 2) (.pow (.atom 18) 3))) (.mul (.mul (.lit 12) (.atom 2)) (.mul (.atom 18) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.pow (.atom 19) 2))) (.mul (.mul (.lit 64) (.atom 1)) (.mul (.atom 2) (.atom 18))))) (.add (.add (.mul (.mul (.atom 2) (.atom 3)) (.mul (.atom 4) (.pow (.atom 1) 2))) (.mul (.mul (.neg (.lit 32)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 19) (.pow (.atom 18) 2))))) (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.mul (.atom 20) (.atom 18)))) (.mul (.mul (.lit 72) (.atom 1)) (.mul (.atom 2) (.mul (.atom 19) (.atom 18))))))))

noncomputable def valPin {F : Type} [Field F] (U a b l p r x d e : F) :=
  U^2*a*b*l + 4*U^2*a*d - 4*U^2*a*p + 12*U^2*a*x - 4*U^2*a + 2*U^2*b*r + 16*U*a*d^2 - 32*U*a*d*x^2 + 72*U*a*d*x - 8*U*a*d + 16*U*a*e*x - 16*U*a*e + 8*U*a*x^3 - 56*U*a*x^2 + 64*U*a*x

theorem expandPin {F : Type} [Field F] (σ : ℕ → F) :
    eqPin.read σ=valPin (σ 1) (σ 2) (σ 3) (σ 4) (σ 6) (σ 8) (σ 18) (σ 19) (σ 20) := by
  have g : eqPin.read σ=(((((-((4:ℕ):F))*((σ 2)*((σ 1)^2)))+((((-((56:ℕ):F))*(σ 1))*((σ 2)*((σ 18)^2)))+(((-((16:ℕ):F))*(σ 1))*((σ 2)*(σ 20)))))+(((((-((8:ℕ):F))*(σ 1))*((σ 2)*(σ 19)))+(((-((4:ℕ):F))*(σ 2))*((σ 6)*((σ 1)^2))))+(((((2:ℕ):F)*(σ 3))*((σ 8)*((σ 1)^2)))+((((4:ℕ):F)*(σ 2))*((σ 19)*((σ 1)^2))))))+(((((((8:ℕ):F)*(σ 1))*((σ 2)*((σ 18)^3)))+((((12:ℕ):F)*(σ 2))*((σ 18)*((σ 1)^2))))+(((((16:ℕ):F)*(σ 1))*((σ 2)*((σ 19)^2)))+((((64:ℕ):F)*(σ 1))*((σ 2)*(σ 18)))))+(((((σ 2)*(σ 3))*((σ 4)*((σ 1)^2)))+(((-((32:ℕ):F))*(σ 1))*((σ 2)*((σ 19)*((σ 18)^2)))))+(((((16:ℕ):F)*(σ 1))*((σ 2)*((σ 20)*(σ 18))))+((((72:ℕ):F)*(σ 1))*((σ 2)*((σ 19)*(σ 18)))))))) := rfl
  rw [g]
  unfold valPin
  push_cast
  ring

theorem actualPin (h : Ready u m) (r : Remaining) (χ : ℂ) :
    eqPin.read (firstSlots h r χ)=valPin (rawU h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) (rawX h 0) (rawX h 1) (rawX h 2) := by
  rw [expandPin]
  rfl

noncomputable def eqTailPin : Expr68 := (.add (.add (.add (.add (.mul (.pow (.atom 0) 2) (.add (.add (.add (.mul (.lit 16) (.mul (.atom 24) (.pow (.atom 2) 2))) (.add (.mul (.lit 16) (.mul (.atom 25) (.pow (.atom 2) 2))) (.mul (.lit 16) (.mul (.atom 26) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.neg (.lit 72)) (.atom 25)) (.mul (.atom 18) (.pow (.atom 2) 2))) (.add (.mul (.mul (.neg (.lit 24)) (.atom 24)) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2))) (.mul (.mul (.neg (.lit 16)) (.atom 1)) (.mul (.atom 24) (.pow (.atom 2) 2)))))) (.add (.add (.mul (.mul (.lit 40) (.atom 19)) (.mul (.atom 24) (.pow (.atom 2) 2))) (.add (.mul (.mul (.lit 128) (.atom 24)) (.mul (.atom 18) (.pow (.atom 2) 2))) (.mul (.mul (.lit 4) (.atom 1)) (.mul (.atom 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 2)))))) (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 6) (.mul (.atom 24) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 3) (.mul (.atom 8) (.atom 24)))) (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 3))) (.mul (.atom 4) (.mul (.atom 24) (.pow (.atom 2) 2))))))))) (.mul (.mul (.neg (.lit 24)) (.pow (.atom 2) 2)) (.mul (.pow (.atom 0) 4) (.pow (.atom 24) 3)))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 2) (.pow (.atom 24) 2))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2))) (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.pow (.atom 25) 2)))))) (.add (.add (.mul (.mul (.lit 28) (.atom 1)) (.mul (.atom 3) (.pow (.atom 2) 2))) (.mul (.mul (.atom 4) (.pow (.atom 1) 2)) (.mul (.pow (.atom 2) 2) (.pow (.atom 3) 2)))) (.add (.mul (.mul (.neg (.lit 28)) (.atom 1)) (.mul (.atom 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2)))) (.add (.mul (.mul (.neg (.lit 20)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 4) (.atom 25)))) (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 4) (.atom 26)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.atom 8) (.mul (.pow (.atom 1) 2) (.pow (.atom 3) 2)))) (.mul (.mul (.lit 2) (.atom 3)) (.mul (.atom 6) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 2) (.mul (.atom 4) (.atom 24)))) (.add (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 2) (.mul (.atom 18) (.pow (.atom 24) 2)))) (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.mul (.atom 24) (.atom 26))))))) (.add (.add (.mul (.mul (.lit 32) (.atom 1)) (.mul (.atom 3) (.mul (.atom 19) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.lit 32) (.atom 1)) (.mul (.atom 3) (.mul (.atom 18) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 40) (.atom 1)) (.mul (.atom 2) (.mul (.atom 24) (.atom 25)))))) (.add (.mul (.mul (.neg (.lit 32)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 24) (.mul (.atom 25) (.atom 18)))) (.add (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 4) (.mul (.atom 24) (.atom 18)))) (.mul (.mul (.lit 16) (.mul (.atom 1) (.atom 2))) (.mul (.atom 4) (.mul (.atom 25) (.atom 18)))))))))

noncomputable def packPin : Expr68 := (.add eqPin (.mul (.pow (.atom 0) 2) eqTailPin))
theorem checkPin : equal68 firstSrc mainR packPin=true := by decide +kernel

theorem actualPackPin (s : Site h r O χ) :
    mainR.read (inputs h r (eps h))=
      eqPin.read (firstSlots h r χ)+(eps h)^2*eqTailPin.read (firstSlots h r χ) := by
  rw [firstMatch s,expr_equal68 _ _ _ _ checkPin]
  rfl

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
