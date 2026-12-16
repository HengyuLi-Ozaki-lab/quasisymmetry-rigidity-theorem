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

noncomputable def eqBand : Expr68 := (.add (.add (.add (.add (.mul (.neg (.lit 160)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.neg (.lit 80)) (.atom 19)) (.mul (.atom 2) (.atom 17)))) (.add (.mul (.mul (.neg (.lit 32)) (.atom 20)) (.mul (.atom 2) (.atom 17))) (.add (.mul (.mul (.neg (.lit 24)) (.atom 1)) (.mul (.atom 2) (.atom 17))) (.mul (.mul (.neg (.lit 16)) (.atom 2)) (.mul (.atom 17) (.pow (.atom 24) 2)))))) (.add (.add (.mul (.mul (.neg (.lit 4)) (.atom 3)) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2))) (.mul (.mul (.lit 4) (.atom 19)) (.mul (.atom 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.lit 12) (.atom 18)) (.mul (.atom 2) (.pow (.atom 17) 2))) (.add (.mul (.mul (.lit 16) (.atom 2)) (.mul (.atom 17) (.pow (.atom 25) 2))) (.mul (.mul (.lit 304) (.atom 18)) (.mul (.atom 2) (.atom 17))))))) (.add (.add (.add (.mul (.mul (.atom 4) (.pow (.atom 2) 2)) (.mul (.pow (.atom 3) 2) (.pow (.atom 17) 2))) (.mul (.mul (.neg (.lit 36)) (.atom 2)) (.mul (.atom 17) (.mul (.atom 4) (.atom 25))))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 17) (.atom 6)))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 2)) (.mul (.atom 17) (.mul (.atom 4) (.atom 26)))) (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.atom 8) (.mul (.pow (.atom 3) 2) (.pow (.atom 17) 2))))))) (.add (.add (.mul (.mul (.lit 2) (.atom 3)) (.mul (.atom 6) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.lit 4) (.atom 1)) (.mul (.atom 3) (.mul (.atom 17) (.atom 8)))) (.mul (.mul (.lit 16) (.atom 2)) (.mul (.atom 17) (.mul (.atom 4) (.atom 24)))))) (.add (.mul (.mul (.lit 16) (.atom 2)) (.mul (.atom 17) (.mul (.atom 24) (.atom 26)))) (.add (.mul (.mul (.lit 72) (.atom 2)) (.mul (.atom 17) (.mul (.atom 24) (.atom 25)))) (.mul (.mul (.lit 2) (.mul (.atom 1) (.atom 2))) (.mul (.atom 3) (.mul (.atom 17) (.atom 4)))))))))

noncomputable def valBand {F : Type} [Field F] (Uv a b l p r χ D0 D1 D2 v0 v1 v2 : F) :=
  12*D0*a*χ^2 + 304*D0*a*χ + 4*D1*a*χ^2 - 80*D1*a*χ - 32*D2*a*χ + 2*Uv*a*b*χ*l - 8*Uv*a*χ*p - 24*Uv*a*χ - 160*Uv*a + 4*Uv*b*χ*r + a^2*b^2*χ^2*l + 2*a^2*b*χ^2*p - 4*a^2*b*χ^2 - 4*a*b^2*χ^2*r + 16*a*χ*l*v0 - 36*a*χ*l*v1 - 8*a*χ*l*v2 - 16*a*χ*v0^2 + 72*a*χ*v0*v1 + 16*a*χ*v0*v2 + 16*a*χ*v1^2

theorem expandBand {F : Type} [Field F] (σ : ℕ → F) :
    eqBand.read σ=valBand (σ 1) (σ 2) (σ 3) (σ 4) (σ 6) (σ 8) (σ 17) (σ 18) (σ 19) (σ 20) (σ 24) (σ 25) (σ 26) := by
  have g : eqBand.read σ=((((((-((160:ℕ):F))*((σ 1)*(σ 2)))+(((-((80:ℕ):F))*(σ 19))*((σ 2)*(σ 17))))+((((-((32:ℕ):F))*(σ 20))*((σ 2)*(σ 17)))+((((-((24:ℕ):F))*(σ 1))*((σ 2)*(σ 17)))+(((-((16:ℕ):F))*(σ 2))*((σ 17)*((σ 24)^2))))))+(((((-((4:ℕ):F))*(σ 3))*(((σ 2)^2)*((σ 17)^2)))+((((4:ℕ):F)*(σ 19))*((σ 2)*((σ 17)^2))))+(((((12:ℕ):F)*(σ 18))*((σ 2)*((σ 17)^2)))+(((((16:ℕ):F)*(σ 2))*((σ 17)*((σ 25)^2)))+((((304:ℕ):F)*(σ 18))*((σ 2)*(σ 17)))))))+((((((σ 4)*((σ 2)^2))*(((σ 3)^2)*((σ 17)^2)))+(((-((36:ℕ):F))*(σ 2))*((σ 17)*((σ 4)*(σ 25)))))+((((-((8:ℕ):F))*(σ 1))*((σ 2)*((σ 17)*(σ 6))))+((((-((8:ℕ):F))*(σ 2))*((σ 17)*((σ 4)*(σ 26))))+(((-((4:ℕ):F))*(σ 2))*((σ 8)*(((σ 3)^2)*((σ 17)^2)))))))+((((((2:ℕ):F)*(σ 3))*((σ 6)*(((σ 2)^2)*((σ 17)^2))))+(((((4:ℕ):F)*(σ 1))*((σ 3)*((σ 17)*(σ 8))))+((((16:ℕ):F)*(σ 2))*((σ 17)*((σ 4)*(σ 24))))))+(((((16:ℕ):F)*(σ 2))*((σ 17)*((σ 24)*(σ 26))))+(((((72:ℕ):F)*(σ 2))*((σ 17)*((σ 24)*(σ 25))))+((((2:ℕ):F)*((σ 1)*(σ 2)))*((σ 3)*((σ 17)*(σ 4))))))))) := rfl
  rw [g]
  unfold valBand
  push_cast
  ring

theorem actualBand (h : Ready u m) (r : Remaining) (χ : ℂ) :
    eqBand.read (secondSlots h r χ)=valBand (corrU h χ) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) (turn χ) (corrX h 0) (corrX h 1) (corrX h 2) (rawT h 0) (rawT h 1) (rawT h 2) := by
  rw [expandBand]
  rfl

noncomputable def eqTailBand : Expr68 := (.add (.add (.add (.add (.add (.mul (.pow (.atom 0) 2) (.add (.add (.add (.add (.mul (.neg (.lit 24)) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 3))) (.add (.mul (.mul (.neg (.lit 112)) (.atom 1)) (.mul (.atom 2) (.pow (.atom 18) 2))) (.mul (.mul (.neg (.lit 72)) (.atom 18)) (.mul (.atom 25) (.pow (.atom 2) 2))))) (.add (.add (.mul (.mul (.neg (.lit 16)) (.atom 1)) (.mul (.atom 24) (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 4)) (.atom 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.lit 4) (.atom 19)) (.mul (.atom 2) (.pow (.atom 1) 2))) (.mul (.mul (.lit 8) (.atom 2)) (.mul (.atom 17) (.pow (.atom 18) 3)))))) (.add (.add (.mul (.mul (.lit 12) (.atom 18)) (.mul (.atom 2) (.pow (.atom 1) 2))) (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.pow (.atom 19) 2))) (.mul (.mul (.lit 40) (.atom 19)) (.mul (.atom 24) (.pow (.atom 2) 2))))) (.add (.add (.mul (.mul (.lit 176) (.atom 18)) (.mul (.atom 24) (.pow (.atom 2) 2))) (.mul (.mul (.atom 4) (.pow (.atom 1) 2)) (.mul (.pow (.atom 2) 2) (.pow (.atom 3) 2)))) (.add (.mul (.mul (.neg (.lit 32)) (.atom 19)) (.mul (.atom 2) (.mul (.atom 17) (.pow (.atom 18) 2)))) (.mul (.mul (.neg (.lit 28)) (.atom 3)) (.mul (.atom 17) (.mul (.pow (.atom 18) 2) (.pow (.atom 2) 2)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.atom 8) (.mul (.pow (.atom 1) 2) (.pow (.atom 3) 2)))) (.add (.mul (.mul (.lit 2) (.atom 3)) (.mul (.atom 6) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 4) (.atom 1)) (.mul (.atom 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 2)))))) (.add (.add (.mul (.mul (.lit 8) (.atom 18)) (.mul (.atom 1) (.mul (.atom 2) (.pow (.atom 24) 2)))) (.mul (.mul (.lit 16) (.atom 18)) (.mul (.atom 20) (.mul (.atom 1) (.atom 2))))) (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 6) (.mul (.atom 24) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 32) (.atom 19)) (.mul (.atom 1) (.mul (.atom 3) (.pow (.atom 2) 2))))))) (.add (.add (.mul (.mul (.lit 88) (.atom 18)) (.mul (.atom 1) (.mul (.atom 3) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.lit 136) (.atom 18)) (.mul (.atom 19) (.mul (.atom 1) (.atom 2)))) (.mul (.mul (.neg (.lit 32)) (.mul (.atom 18) (.atom 1))) (.mul (.atom 2) (.mul (.atom 24) (.atom 25)))))) (.add (.add (.mul (.mul (.neg (.lit 8)) (.mul (.atom 18) (.atom 1))) (.mul (.atom 2) (.mul (.atom 4) (.atom 24)))) (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 3) (.mul (.atom 8) (.atom 24))))) (.add (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 3))) (.mul (.atom 4) (.mul (.atom 24) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 16) (.mul (.atom 18) (.atom 1))) (.mul (.atom 2) (.mul (.atom 4) (.atom 25)))))))))) (.mul (.pow (.atom 0) 4) (.add (.add (.mul (.mul (.neg (.lit 24)) (.atom 24)) (.mul (.pow (.atom 18) 2) (.pow (.atom 2) 2))) (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 2) (.pow (.atom 18) 3)))) (.add (.mul (.mul (.neg (.lit 32)) (.atom 19)) (.mul (.atom 1) (.mul (.atom 2) (.pow (.atom 18) 2)))) (.mul (.mul (.neg (.lit 28)) (.atom 1)) (.mul (.atom 3) (.mul (.pow (.atom 18) 2) (.pow (.atom 2) 2)))))))) (.add (.mul (.neg (.lit 96)) (.mul (.atom 24) (.pow (.atom 2) 2))) (.add (.mul (.neg (.lit 12)) (.mul (.atom 2) (.pow (.atom 1) 2))) (.mul (.lit 16) (.mul (.atom 26) (.pow (.atom 2) 2)))))) (.add (.add (.mul (.lit 88) (.mul (.atom 25) (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 112)) (.atom 2)) (.mul (.atom 17) (.pow (.atom 18) 2)))) (.add (.mul (.mul (.neg (.lit 80)) (.atom 19)) (.mul (.atom 1) (.atom 2))) (.add (.mul (.mul (.neg (.lit 32)) (.atom 20)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.neg (.lit 16)) (.atom 1)) (.mul (.atom 2) (.pow (.atom 24) 2))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 16)) (.atom 17)) (.mul (.atom 24) (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.atom 6) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.lit 2) (.atom 3)) (.mul (.atom 8) (.pow (.atom 1) 2))) (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.pow (.atom 25) 2))) (.mul (.mul (.lit 16) (.atom 2)) (.mul (.atom 17) (.pow (.atom 19) 2)))))) (.add (.add (.mul (.mul (.lit 304) (.atom 18)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 2) (.atom 3)) (.mul (.atom 4) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.neg (.lit 36)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 4) (.atom 25)))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 4) (.atom 26)))) (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 3) (.mul (.atom 17) (.pow (.atom 2) 2))))))))) (.add (.add (.add (.add (.mul (.mul (.lit 4) (.atom 3)) (.mul (.atom 17) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 2)))) (.mul (.mul (.lit 8) (.atom 18)) (.mul (.atom 2) (.mul (.atom 17) (.pow (.atom 24) 2))))) (.add (.mul (.mul (.lit 8) (.atom 19)) (.mul (.atom 1) (.mul (.atom 2) (.atom 17)))) (.add (.mul (.mul (.lit 16) (.atom 18)) (.mul (.atom 20) (.mul (.atom 2) (.atom 17)))) (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.mul (.atom 4) (.atom 24))))))) (.add (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.mul (.atom 24) (.atom 26)))) (.mul (.mul (.lit 16) (.atom 17)) (.mul (.atom 6) (.mul (.atom 24) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.lit 24) (.atom 18)) (.mul (.atom 1) (.mul (.atom 2) (.atom 17)))) (.add (.mul (.mul (.lit 32) (.atom 19)) (.mul (.atom 3) (.mul (.atom 17) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 72) (.atom 1)) (.mul (.atom 2) (.mul (.atom 24) (.atom 25)))))))) (.add (.add (.add (.mul (.mul (.lit 88) (.atom 18)) (.mul (.atom 3) (.mul (.atom 17) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 136) (.atom 18)) (.mul (.atom 19) (.mul (.atom 2) (.atom 17))))) (.add (.mul (.mul (.neg (.lit 32)) (.mul (.atom 18) (.atom 2))) (.mul (.atom 17) (.mul (.atom 24) (.atom 25)))) (.add (.mul (.mul (.neg (.lit 8)) (.mul (.atom 18) (.atom 2))) (.mul (.atom 17) (.mul (.atom 4) (.atom 24)))) (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 17) (.mul (.atom 8) (.pow (.atom 3) 2))))))) (.add (.add (.mul (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 3))) (.mul (.atom 17) (.mul (.atom 8) (.atom 24)))) (.mul (.mul (.neg (.lit 8)) (.mul (.atom 3) (.atom 17))) (.mul (.atom 4) (.mul (.atom 24) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.lit 2) (.mul (.atom 1) (.atom 17))) (.mul (.atom 4) (.mul (.pow (.atom 2) 2) (.pow (.atom 3) 2)))) (.add (.mul (.mul (.lit 4) (.mul (.atom 1) (.atom 3))) (.mul (.atom 17) (.mul (.atom 6) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 16) (.mul (.atom 18) (.atom 2))) (.mul (.atom 17) (.mul (.atom 4) (.atom 25))))))))))

noncomputable def eqOriginBand : Expr68 := (.add (.add (.mul (.neg (.lit 160)) (.mul (.atom 2) (.atom 17))) (.mul (.neg (.lit 12)) (.mul (.atom 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.atom 6) (.pow (.atom 17) 2))) (.add (.mul (.mul (.lit 2) (.atom 3)) (.mul (.atom 8) (.pow (.atom 17) 2))) (.mul (.mul (.atom 2) (.atom 3)) (.mul (.atom 4) (.pow (.atom 17) 2))))))

noncomputable def valOriginBand {F : Type} [Field F] (a b l p r χ : F) :=
  a*b*χ^2*l - 4*a*χ^2*p - 12*a*χ^2 - 160*a*χ + 2*b*χ^2*r

theorem expandOriginBand {F : Type} [Field F] (σ : ℕ → F) :
    eqOriginBand.read σ=valOriginBand (σ 2) (σ 3) (σ 4) (σ 6) (σ 8) (σ 17) := by
  have g : eqOriginBand.read σ=((((-((160:ℕ):F))*((σ 2)*(σ 17)))+((-((12:ℕ):F))*((σ 2)*((σ 17)^2))))+((((-((4:ℕ):F))*(σ 2))*((σ 6)*((σ 17)^2)))+(((((2:ℕ):F)*(σ 3))*((σ 8)*((σ 17)^2)))+(((σ 2)*(σ 3))*((σ 4)*((σ 17)^2)))))) := rfl
  rw [g]
  unfold valOriginBand
  push_cast
  ring

theorem actualOriginBand (h : Ready u m) (r : Remaining) (χ : ℂ) :
    eqOriginBand.read (secondSlots h r χ)=valOriginBand (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) (turn χ) := by
  rw [expandOriginBand]
  rfl

noncomputable def packBand : Expr68 := (.add (.add eqOriginBand (.mul (.pow (.atom 0) 2) eqBand)) (.mul (.pow (.atom 0) 4) eqTailBand))
theorem checkBand : equal68 secondSrc mainR packBand=true := by decide +kernel

theorem actualPackBand (s : Site h r O χ) :
    mainR.read (inputs h r (eps h))=
      eqOriginBand.read (secondSlots h r χ)+(eps h)^2*eqBand.read (secondSlots h r χ)+(eps h)^4*eqTailBand.read (secondSlots h r χ) := by
  rw [secondMatch s,expr_equal68 _ _ _ _ checkBand]
  rfl

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
