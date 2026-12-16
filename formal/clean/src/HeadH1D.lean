import Tags1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

noncomputable def topH1 : Term55 := (.mul (.neg (.lit 4)) (.atom 2))

theorem readtopH1 (h : Ready u m) (r : Remaining) :
    readW0q h r topH1 = ((-4)*(realInclusion m.a)) := by
  have z : readW0q h r topH1 = ((-((4:ℕ):K))*(realInclusion m.a)) := rfl
  simpa only [Nat.cast_ofNat] using z
noncomputable def scaleH : Term55 := (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.atom 3))
noncomputable def qH0 : Term55 := (.mul (.mul (.lit 2) (.pow (.atom 0) 2)) (.add (.add (.sub (.sub (.add (.sub (.sub (.add (.mul (.mul (.mul (.lit 3) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.atom 4)) (.mul (.mul (.lit 6) (.pow (.atom 2) 2)) (.atom 3))) (.mul (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 3) 2)) (.atom 8))) (.mul (.mul (.mul (.mul (.lit 9) (.atom 2)) (.atom 3)) (.atom 7)) (.atom 41))) (.mul (.mul (.lit 2) (.atom 2)) (.atom 43))) (.mul (.mul (.mul (.lit 6) (.atom 2)) (.atom 6)) (.pow (.atom 41) 2))) (.mul (.mul (.lit 18) (.atom 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 6) (.atom 2)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 4) (.atom 3)) (.atom 8)) (.pow (.atom 41) 2))))
noncomputable def qH1 : Term55 := (.mul (.mul (.mul (.mul (.lit 2) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.sub (.sub (.add (.add (.add (.mul (.mul (.mul (.mul (.lit 3) (.atom 2)) (.atom 3)) (.atom 4)) (.atom 41)) (.mul (.mul (.mul (.lit 5) (.atom 2)) (.atom 3)) (.atom 7))) (.mul (.mul (.mul (.lit 6) (.atom 2)) (.atom 6)) (.atom 41))) (.mul (.mul (.lit 60) (.atom 2)) (.atom 41))) (.mul (.mul (.lit 6) (.atom 2)) (.atom 42))) (.mul (.atom 7) (.pow (.atom 41) 2))))
noncomputable def qH2 : Term55 := (.mul (.mul (.mul (.mul (.neg (.lit 24)) (.atom 2)) (.atom 3)) (.pow (.atom 0) 2)) (.atom 41))
noncomputable def qH3 : Term55 := (.mul (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 0) 2)) (.sub (.mul (.mul (.lit 3) (.atom 2)) (.atom 3)) (.pow (.atom 41) 2)))
noncomputable def qH4 : Term55 := (.mul (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 0) 2))
noncomputable def qH5 : Term55 := (.mul (.mul (.pow (.atom 2) 2) (.pow (.atom 0) 2)) (.add (.add (.add (.add (.mul (.mul (.mul (.neg (.lit 5)) (.atom 2)) (.pow (.atom 3) 2)) (.atom 4)) (.mul (.mul (.mul (.lit 6) (.atom 2)) (.atom 3)) (.atom 6))) (.mul (.mul (.lit 14) (.atom 2)) (.atom 3))) (.mul (.mul (.mul (.lit 4) (.atom 3)) (.atom 4)) (.pow (.atom 41) 2))) (.mul (.lit 22) (.pow (.atom 41) 2))))
noncomputable def qH6 : Term55 := (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.sub (.add (.sub (.sub (.mul (.atom 3) (.atom 53)) (.mul (.mul (.mul (.lit 2) (.atom 3)) (.atom 4)) (.atom 42))) (.mul (.mul (.mul (.lit 2) (.atom 3)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.lit 4) (.atom 3)) (.atom 52)) (.atom 42))) (.mul (.lit 3) (.atom 41))))
noncomputable def qH7 : Term55 := (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.sub (.add (.mul (.mul (.neg (.lit 3)) (.atom 3)) (.atom 4)) (.mul (.mul (.lit 2) (.atom 3)) (.atom 52))) (.lit 2)))

noncomputable def rawH1 : PackT.Data := ((((((((runCode scaleH).mul (shiftedH 3)).plus ((runCode qH0).mul (runCode tag0)).neg).plus ((runCode qH1).mul (runCode tag1)).neg).plus ((runCode qH2).mul (runCode tag2)).neg).plus ((runCode qH3).mul (runCode tag3)).neg).plus ((runCode qH4).mul (runCode tag4)).neg).plus ((runCode qH5).mul (runCode tag5)).neg)

theorem verifiedH : SmallAB.test 0 2 80 ((runCode (.mul (.pow (.atom 0) 2) (.add (.mul tag10 topH1) (.add (.mul tag6 qH6) (.mul tag7 qH7))))).plus rawH1.neg)=true := by
  decide +kernel

theorem obtainedH (r : Remaining) (rows : FieldRows h r) (s : Solo m r)
    (g : Good h O r) (v : Early h O r) :
    Small h O r (.mul tag10 topH1) := by
  have u : PackT.Correct (symbolW0q h r) 0 rawH1 := by
    have w := ((((((((runCode_spec h r scaleH).mul (correctShift r rows 3)).plus (((runCode_spec h r qH0).mul (s.zero0 h)).neg)).plus (((runCode_spec h r qH1).mul (s.zero1 h)).neg)).plus (((runCode_spec h r qH2).mul (s.zero2 h)).neg)).plus (((runCode_spec h r qH3).mul (s.zero3 h)).neg)).plus (((runCode_spec h r qH4).mul (s.zero4 h)).neg)).plus (((runCode_spec h r qH5).mul (s.zero5 h)).neg))
    simp only [mul_zero,neg_zero,add_zero] at w
    exact w
  exact (pullHeadH (.add (.mul tag10 topH1) (.add (.mul tag6 qH6) (.mul tag7 qH7))) g u verifiedH).minus ((v.v6.mult g qH6 (by decide +kernel)).more (v.v7.mult g qH7 (by decide +kernel)))

end QSR.Integration.Ord.AxisField.Lower.Bounded1
