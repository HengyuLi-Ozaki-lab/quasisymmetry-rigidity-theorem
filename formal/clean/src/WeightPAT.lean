import RawPAT
import GradedAT
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAT
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

noncomputable def wtP : Expr :=
    (.add (.add (.add (.mul (.lit 120) (.mul (.pow (.atom 0) 4) (.pow (.atom 9) 2)))
    (.neg (.mul (.lit 8) (.mul (.pow (.atom 0) 4) (.atom 10)))))
    (.add (.neg (.mul (.mul (.lit 2) (.pow (.atom 0) 3)) (.mul (.atom 1) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2)))))
    (.add (.neg (.mul (.mul (.lit 20) (.pow (.atom 0) 3)) (.mul (.atom 1) (.mul (.atom 4) (.atom 13)))))
    (.mul (.mul (.lit 12) (.pow (.atom 0) 3)) (.mul (.atom 2) (.pow (.atom 4) 2))))))
    (.add (.add (.neg (.mul (.mul (.lit 4) (.pow (.atom 0) 3)) (.mul (.pow (.atom 4) 2) (.atom 5))))
    (.neg (.mul (.mul (.lit 24) (.pow (.atom 0) 3)) (.mul (.atom 4) (.mul (.atom 7) (.atom 9))))))
    (.add (.neg (.mul (.mul (.lit 2) (.pow (.atom 0) 2)) (.mul (.pow (.atom 2) 2) (.mul (.atom 4) (.atom 13)))))
    (.add (.neg (.mul (.mul (.lit 40) (.pow (.atom 0) 2)) (.mul (.pow (.atom 3) 2) (.mul (.atom 4) (.atom 13)))))
    (.mul (.lit 6) (.mul (.pow (.atom 0) 2) (.pow (.atom 13) 2)))))))

theorem gradedP : wtP.ok=true ∧ wtP.wt=2 := by decide +kernel

theorem weightP (a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 e : K) :
    e^2*lowP a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 =
    lowP a b lam w (e*t) r5 r6 r7 r8 (e^1*x) (e^2*p) (e^3*f) (e^4*j) (e^1*y) (e^2*v) (e^3*g) (e^4*i) r9 r10 r11 r12 r13 r14 r15 r16 := by
  have a := Expr.hom e (scaling_eq a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 e) _ gradedP.1
  rw [gradedP.2] at a
  exact a

end QSR.Integration.Ord.AxisField.Lower.FourthAT
