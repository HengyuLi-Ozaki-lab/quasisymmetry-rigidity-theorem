import Gate1F
import TermR1F
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1
noncomputable def muR : Term55 := (.mul (.atom 3) (.pow (.atom 0) 2))
noncomputable def shiftR0 : Term55 := (.mul (.atom 3) (.add (.sub (.add (.sub (.mul (.neg (.lit 3)) (.pow (.atom 2) 2)) (.mul (.mul (.mul (.lit 2) (.atom 2)) (.atom 3)) (.pow (.atom 0) 4))) (.mul (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 0) 2)) (.atom 4))) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.pow (.atom 0) 2)) (.atom 52))) (.mul (.pow (.atom 0) 4) (.pow (.atom 41) 2))))
noncomputable def shiftR1 : Term55 := (.mul (.mul (.mul (.lit 6) (.atom 2)) (.atom 3)) (.sub (.add (.sub (.mul (.mul (.neg (.lit 2)) (.atom 2)) (.atom 42)) (.mul (.mul (.atom 3) (.pow (.atom 0) 4)) (.atom 41))) (.mul (.mul (.pow (.atom 0) 2) (.atom 4)) (.atom 41))) (.mul (.mul (.mul (.lit 2) (.pow (.atom 0) 2)) (.atom 52)) (.atom 41))))
noncomputable def shiftR3 : Term55 := (.mul (.mul (.neg (.lit 2)) (.atom 2)) (.pow (.atom 0) 2))
noncomputable def shiftR5 : Term55 := (.mul (.atom 2) (.sub (.sub (.add (.sub (.add (.mul (.mul (.lit 6) (.pow (.atom 2) 2)) (.atom 3)) (.mul (.mul (.atom 2) (.pow (.atom 3) 2)) (.pow (.atom 0) 4))) (.mul (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 4))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 52))) (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.lit 2) (.atom 3)) (.pow (.atom 0) 4)) (.pow (.atom 41) 2))))
noncomputable def shiftR6 : Term55 := (.mul (.mul (.lit 4) (.pow (.atom 0) 2)) (.sub (.add (.sub (.mul (.mul (.atom 2) (.atom 3)) (.atom 4)) (.mul (.mul (.mul (.lit 2) (.atom 2)) (.atom 3)) (.atom 52))) (.mul (.atom 4) (.pow (.atom 41) 2))) (.mul (.mul (.lit 2) (.atom 52)) (.pow (.atom 41) 2))))
noncomputable def smallR0 : Term55 := (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 3)) (.sub (.add (.add (.sub (.add (.add (.sub (.sub (.mul (.mul (.mul (.mul (.lit 7) (.atom 2)) (.atom 3)) (.pow (.atom 52) 2)) (.atom 41)) (.mul (.mul (.lit 18) (.atom 2)) (.atom 53))) (.mul (.mul (.mul (.lit 11) (.atom 2)) (.atom 4)) (.atom 41))) (.mul (.mul (.atom 2) (.atom 4)) (.atom 42))) (.mul (.mul (.mul (.lit 26) (.atom 2)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.lit 6) (.atom 2)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.lit 8) (.atom 43)) (.pow (.atom 52) 2)) (.atom 41))) (.mul (.mul (.lit 10) (.pow (.atom 52) 2)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.lit 2) (.pow (.atom 52) 2)) (.pow (.atom 41) 2)) (.atom 42))))
noncomputable def smallR1 : Term55 := (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 3)) (.add (.add (.sub (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 3)) (.pow (.atom 52) 2)) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.lit 2) (.atom 2)) (.atom 52))) (.mul (.mul (.lit 10) (.pow (.atom 52) 2)) (.pow (.atom 41) 2))))
noncomputable def smallR2 : Term55 := (.mul (.mul (.mul (.mul (.neg (.lit 16)) (.atom 2)) (.atom 3)) (.pow (.atom 52) 2)) (.atom 41))
noncomputable def smallR8 : Term55 := (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 3)) (.atom 41)) (.add (.sub (.mul (.neg (.lit 7)) (.atom 2)) (.mul (.mul (.lit 2) (.atom 4)) (.pow (.atom 52) 2))) (.mul (.lit 4) (.pow (.atom 52) 3))))
noncomputable def smallR9 : Term55 := (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.atom 3))
noncomputable def smallR17 : Term55 := (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 3)) (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.add (.sub (.mul (.mul (.atom 2) (.atom 3)) (.atom 41)) (.mul (.mul (.mul (.lit 7) (.atom 2)) (.atom 3)) (.atom 42))) (.mul (.mul (.lit 10) (.atom 43)) (.atom 41))) (.mul (.mul (.lit 8) (.atom 43)) (.atom 42))) (.mul (.lit 4) (.atom 44))) (.mul (.mul (.lit 4) (.atom 53)) (.atom 4))) (.mul (.mul (.lit 8) (.atom 53)) (.atom 52))) (.mul (.mul (.mul (.lit 2) (.atom 4)) (.atom 52)) (.atom 41))) (.mul (.mul (.lit 2) (.pow (.atom 52) 2)) (.atom 41))) (.mul (.lit 4) (.pow (.atom 41) 3))) (.mul (.mul (.lit 12) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.lit 2) (.atom 41)) (.pow (.atom 42) 2))))
noncomputable def smallR18 : Term55 := (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 3)) (.add (.add (.mul (.atom 2) (.atom 3)) (.atom 43)) (.pow (.atom 41) 2)))
noncomputable def smallR21 : Term55 := (.mul (.mul (.lit 4) (.atom 2)) (.add (.neg (.atom 4)) (.mul (.lit 2) (.atom 52))))

noncomputable def packedR : PackT.Data := (((((((runCode muR).mul lowerR).plus ((runCode shiftR0).mul (runCode tag0)).neg).plus ((runCode shiftR1).mul (runCode tag1)).neg).plus ((runCode shiftR3).mul (runCode tag3)).neg).plus ((runCode shiftR5).mul (runCode tag5)).neg).plus ((runCode shiftR6).mul (runCode flatF)).neg)

theorem certR : SmallAB.test 0 0 80 ((runCode (.add epR (.add (.add (.add (.add (.add (.add (.add (.mul tag6 smallR0) (.mul tag7 smallR1)) (.mul tag8 smallR2)) (.mul (.atom 53) smallR8)) (.mul (.atom 54) smallR9)) (.mul xp0 smallR17)) (.mul xp1 smallR18)) (.mul hp smallR21)))).plus packedR.neg) = true :=
  by decide +kernel

theorem faceR {T : ℂ} (r : Remaining) (rows : FieldRows h r)
    (p : Profile m r T) (g : Good h O r) (v : Hot h O r) (hp0 : Small h O r hp) :
    Small h O r epR := by
  have a : PackT.Correct (symbolW0q h r) 0 packedR := by
    have w := (((((((runCode_spec h r muR).mul (correctLower r rows)).plus (((runCode_spec h r shiftR0).mul (p.toSolo.zero0 h)).neg)).plus (((runCode_spec h r shiftR1).mul (p.toSolo.zero1 h)).neg)).plus (((runCode_spec h r shiftR3).mul (p.toSolo.zero3 h)).neg)).plus (((runCode_spec h r shiftR5).mul (p.toSolo.zero5 h)).neg)).plus (((runCode_spec h r shiftR6).mul (flat h p)).neg))
    simp only [mul_zero,neg_zero,add_zero] at w
    exact w
  exact (pullHead (E:=packedR) (.add epR (.add (.add (.add (.add (.add (.add (.add (.mul tag6 smallR0) (.mul tag7 smallR1)) (.mul tag8 smallR2)) (.mul (.atom 53) smallR8)) (.mul (.atom 54) smallR9)) (.mul xp0 smallR17)) (.mul xp1 smallR18)) (.mul hp smallR21))) g a certR).minus ((((((((v.v6.mult g smallR0 (by decide +kernel)).more (v.v7.mult g smallR1 (by decide +kernel))).more (v.v8.mult g smallR2 (by decide +kernel))).more (v.spin1.mult g smallR8 (by decide +kernel))).more (v.spin2.mult g smallR9 (by decide +kernel))).more (v.xpzero.mult g smallR17 (by decide +kernel))).more (v.xpone.mult g smallR18 (by decide +kernel))).more (hp0.mult g smallR21 (by decide +kernel)))

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
