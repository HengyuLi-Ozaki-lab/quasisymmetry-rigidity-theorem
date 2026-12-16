import PairGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

noncomputable def givenR0 : PackT.Data := (runCode (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.pow (.atom 0) 4))).mul (cacheV 4)
theorem givenR0_correct (r : Remaining) (rows : FieldRows h r) :
    Correct (symbolW0q h r) 0 givenR0 := by
  have c := (runCode_spec h r (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.pow (.atom 0) 4))).mul (cached r rows 4)
  simp only [mul_zero,add_zero] at c
  exact c

noncomputable def rawR0 : Term55 := (.add (.add (.add (.add (.add (.add (.mul (.atom 43) (.add (.add (.sub (.add (.mul (.lit 8) (.pow (.atom 2) 3)) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 43)) (.pow (.atom 0) 4))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 0) 4)) (.pow (.atom 41) 2))) (.mul (.pow (.atom 0) 2) (.add (.mul (.mul (.neg (.lit 20)) (.pow (.atom 2) 2)) (.atom 4)) (.mul (.pow (.atom 0) 2) (.add (.mul (.mul (.lit 32) (.pow (.atom 2) 2)) (.atom 3)) (.mul (.mul (.lit 4) (.atom 2)) (.pow (.atom 0) 2))))))) (.mul (.atom 42) (.sub (.mul (.mul (.mul (.lit 72) (.atom 2)) (.pow (.atom 0) 4)) (.atom 41)) (.mul (.mul (.mul (.lit 32) (.atom 2)) (.pow (.atom 0) 4)) (.atom 42)))))) (.mul (.atom 44) (.add (.mul (.mul (.mul (.neg (.lit 16)) (.atom 2)) (.pow (.atom 0) 4)) (.atom 41)) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 0) 4)) (.atom 42))))) (.mul (.atom 53) (.add (.add (.add (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 53)) (.pow (.atom 0) 4)) (.mul (.mul (.pow (.atom 0) 2) (.atom 41)) (.sub (.mul (.lit 16) (.pow (.atom 2) 2)) (.mul (.mul (.mul (.lit 20) (.atom 2)) (.pow (.atom 0) 2)) (.atom 4))))) (.mul (.mul (.pow (.atom 0) 2) (.atom 42)) (.add (.mul (.neg (.lit 72)) (.pow (.atom 2) 2)) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 0) 2)) (.atom 4))))) (.mul (.atom 52) (.sub (.mul (.mul (.mul (.lit 40) (.atom 2)) (.pow (.atom 0) 4)) (.atom 41)) (.mul (.mul (.mul (.lit 32) (.atom 2)) (.pow (.atom 0) 4)) (.atom 42))))))) (.mul (.atom 54) (.add (.mul (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 0) 4)) (.atom 52)) (.mul (.pow (.atom 0) 2) (.sub (.mul (.lit 16) (.pow (.atom 2) 2)) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 0) 2)) (.atom 4))))))) (.mul (.atom 52) (.add (.add (.add (.mul (.mul (.mul (.lit 40) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 2)) (.mul (.atom 52) (.add (.add (.sub (.sub (.mul (.lit 24) (.pow (.atom 2) 3)) (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.pow (.atom 0) 2)) (.atom 52))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 0) 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 0) 4)) (.atom 41)) (.atom 42))) (.mul (.pow (.atom 0) 2) (.add (.mul (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 0) 2)) (.mul (.mul (.lit 28) (.pow (.atom 2) 2)) (.atom 4))))))) (.mul (.atom 41) (.add (.mul (.mul (.mul (.neg (.lit 12)) (.atom 2)) (.pow (.atom 0) 4)) (.atom 7)) (.mul (.mul (.pow (.atom 0) 2) (.atom 41)) (.add (.mul (.lit 16) (.pow (.atom 2) 2)) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 0) 2)) (.atom 4))))))) (.mul (.atom 42) (.add (.mul (.mul (.mul (.neg (.lit 24)) (.pow (.atom 2) 2)) (.pow (.atom 0) 2)) (.atom 42)) (.mul (.mul (.pow (.atom 0) 2) (.atom 41)) (.sub (.mul (.lit 128) (.pow (.atom 2) 2)) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 0) 2)) (.atom 4))))))))) (.mul (.pow (.atom 41) 2) (.add (.mul (.lit 16) (.pow (.atom 2) 3)) (.mul (.pow (.atom 0) 2) (.add (.mul (.mul (.neg (.lit 16)) (.pow (.atom 2) 2)) (.atom 4)) (.mul (.pow (.atom 0) 2) (.add (.mul (.mul (.lit 28) (.pow (.atom 2) 2)) (.atom 3)) (.mul (.pow (.atom 0) 2) (.add (.mul (.atom 2) (.sub (.sub (.mul (.atom 3) (.atom 4)) (.mul (.lit 4) (.atom 6))) (.lit 4))) (.mul (.mul (.lit 2) (.atom 3)) (.atom 8))))))))))) (.mul (.atom 42) (.add (.mul (.atom 41) (.add (.add (.mul (.lit 32) (.pow (.atom 2) 3)) (.mul (.mul (.mul (.lit 64) (.atom 2)) (.pow (.atom 0) 4)) (.pow (.atom 41) 2))) (.mul (.pow (.atom 0) 2) (.add (.mul (.mul (.neg (.lit 48)) (.pow (.atom 2) 2)) (.atom 4)) (.mul (.pow (.atom 0) 2) (.add (.mul (.mul (.lit 32) (.pow (.atom 2) 2)) (.atom 3)) (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 2)))))))) (.mul (.atom 42) (.add (.add (.sub (.mul (.lit 104) (.pow (.atom 2) 3)) (.mul (.mul (.mul (.lit 56) (.atom 2)) (.pow (.atom 0) 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 0) 4)) (.atom 41)) (.atom 42))) (.mul (.pow (.atom 0) 2) (.add (.mul (.mul (.mul (.neg (.lit 28)) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 0) 2)) (.mul (.mul (.lit 4) (.pow (.atom 2) 2)) (.atom 4)))))))))
theorem rawR0_ring : Dual.goodExpr rawR0=true := by decide +kernel
theorem rawR0_check : ShearGc.test (1,1) (1,1) 2 2
    ((runCode rawR0).plus givenR0.neg)=true := by decide +kernel

theorem rawR0_small (r : Remaining) (rows : FieldRows h r)
    (g : Chart h O e κ) (mt : e*torque h ∈ O) :
    Reduces O (e^2*readW0q h r rawR0) 0 := by
  have frame := ShearGc.physical (t:=1) r g (1,1) (1,1) g.te (.inr ⟨rfl,rfl⟩)
    (mul_one _).symm (by simpa only [zpow_one,mul_one] using as_member g.hx)
    (by simpa only [zpow_one,mul_one] using mt)
  simpa only [one_pow,mul_one] using
    read_head r frame (givenR0_correct r rows) 2 2 rawR0 rawR0_check

end QSR.Integration.Ord.AxisField.Lower.ShearGd
