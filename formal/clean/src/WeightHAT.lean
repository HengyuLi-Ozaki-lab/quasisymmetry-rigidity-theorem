import RawHAT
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

noncomputable def wtH : Expr :=
    (.add (.add (.add (.add (.add (.neg (.mul (.mul (.lit 1040) (.pow (.atom 0) 5)) (.mul (.atom 1) (.mul (.atom 4) (.pow (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 48) (.pow (.atom 0) 5)) (.mul (.atom 1) (.mul (.atom 4) (.atom 10))))
    (.neg (.mul (.mul (.lit 3) (.pow (.atom 0) 4)) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 3)))))))
    (.add (.add (.neg (.mul (.mul (.lit 72) (.mul (.pow (.atom 0) 4) (.atom 1))) (.mul (.mul (.atom 2) (.atom 3)) (.mul (.pow (.atom 4) 2) (.atom 9)))))
    (.neg (.mul (.mul (.lit 18) (.mul (.pow (.atom 0) 4) (.atom 1))) (.mul (.atom 2) (.mul (.pow (.atom 4) 3) (.atom 6))))))
    (.add (.neg (.mul (.mul (.lit 6) (.pow (.atom 0) 4)) (.mul (.atom 1) (.mul (.atom 2) (.pow (.atom 4) 3)))))
    (.neg (.mul (.mul (.lit 18) (.pow (.atom 0) 4)) (.mul (.atom 1) (.mul (.pow (.atom 4) 3) (.atom 5))))))))
    (.add (.add (.neg (.mul (.mul (.lit 144) (.mul (.pow (.atom 0) 4) (.atom 1))) (.mul (.pow (.atom 4) 2) (.mul (.atom 7) (.atom 9)))))
    (.add (.mul (.mul (.lit 120) (.pow (.atom 0) 4)) (.mul (.pow (.atom 2) 2) (.mul (.atom 4) (.pow (.atom 9) 2))))
    (.neg (.mul (.mul (.lit 36) (.pow (.atom 0) 4)) (.mul (.pow (.atom 2) 2) (.mul (.atom 4) (.atom 10)))))))
    (.add (.add (.neg (.mul (.mul (.lit 4488) (.pow (.atom 0) 4)) (.mul (.pow (.atom 3) 2) (.mul (.atom 4) (.pow (.atom 9) 2)))))
    (.mul (.mul (.lit 168) (.pow (.atom 0) 4)) (.mul (.pow (.atom 3) 2) (.mul (.atom 4) (.atom 10)))))
    (.add (.mul (.mul (.lit 288) (.mul (.pow (.atom 0) 4) (.atom 3))) (.mul (.pow (.atom 4) 2) (.mul (.atom 6) (.atom 9))))
    (.neg (.mul (.mul (.lit 120) (.pow (.atom 0) 4)) (.mul (.atom 3) (.mul (.pow (.atom 4) 2) (.atom 9)))))))))
    (.add (.add (.add (.mul (.mul (.lit 144) (.pow (.atom 0) 4)) (.mul (.pow (.atom 4) 3) (.atom 6)))
    (.add (.mul (.mul (.lit 192) (.pow (.atom 0) 4)) (.mul (.pow (.atom 4) 3) (.atom 17)))
    (.neg (.mul (.mul (.lit 72) (.pow (.atom 0) 4)) (.mul (.pow (.atom 4) 3) (.atom 20))))))
    (.add (.add (.neg (.mul (.lit 72) (.mul (.pow (.atom 0) 4) (.pow (.atom 4) 3))))
    (.mul (.mul (.lit 4096) (.pow (.atom 0) 4)) (.mul (.pow (.atom 9) 2) (.atom 13))))
    (.add (.neg (.mul (.mul (.lit 968) (.pow (.atom 0) 4)) (.mul (.atom 9) (.atom 14))))
    (.neg (.mul (.mul (.lit 656) (.pow (.atom 0) 4)) (.mul (.atom 10) (.atom 13)))))))
    (.add (.add (.add (.mul (.lit 164) (.mul (.pow (.atom 0) 4) (.atom 15)))
    (.mul (.mul (.lit 18) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2))) (.mul (.atom 2) (.mul (.pow (.atom 4) 3) (.atom 8)))))
    (.add (.neg (.mul (.mul (.lit 3) (.mul (.pow (.atom 0) 3) (.atom 1))) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 3) 2) (.pow (.atom 4) 3)))))
    (.neg (.mul (.mul (.lit 18) (.mul (.pow (.atom 0) 3) (.atom 1))) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 4) 2) (.atom 13)))))))
    (.add (.add (.mul (.mul (.lit 18) (.mul (.pow (.atom 0) 3) (.atom 1))) (.mul (.mul (.atom 2) (.atom 3)) (.mul (.pow (.atom 4) 3) (.atom 7))))
    (.neg (.mul (.mul (.lit 144) (.mul (.pow (.atom 0) 3) (.atom 1))) (.mul (.mul (.atom 3) (.pow (.atom 4) 2)) (.mul (.atom 8) (.atom 9))))))
    (.add (.mul (.mul (.lit 12) (.mul (.pow (.atom 0) 3) (.atom 1))) (.mul (.pow (.atom 4) 3) (.mul (.atom 6) (.atom 8))))
    (.neg (.mul (.mul (.lit 30) (.pow (.atom 0) 3)) (.mul (.atom 1) (.mul (.pow (.atom 4) 3) (.pow (.atom 7) 2))))))))))
    (.add (.add (.add (.add (.neg (.mul (.mul (.lit 48) (.pow (.atom 0) 3)) (.mul (.atom 1) (.mul (.pow (.atom 4) 3) (.atom 8)))))
    (.add (.neg (.mul (.mul (.lit 48) (.pow (.atom 0) 3)) (.mul (.atom 1) (.mul (.pow (.atom 4) 3) (.atom 19)))))
    (.mul (.mul (.lit 24) (.pow (.atom 0) 3)) (.mul (.atom 1) (.mul (.pow (.atom 4) 3) (.atom 22))))))
    (.add (.add (.neg (.mul (.mul (.lit 128) (.pow (.atom 0) 3)) (.mul (.atom 1) (.mul (.atom 4) (.pow (.atom 13) 2)))))
    (.neg (.mul (.mul (.lit 66) (.pow (.atom 0) 3)) (.mul (.atom 2) (.mul (.pow (.atom 3) 2) (.pow (.atom 4) 3))))))
    (.add (.neg (.mul (.mul (.lit 192) (.mul (.pow (.atom 0) 3) (.atom 2))) (.mul (.mul (.atom 3) (.atom 4)) (.mul (.atom 9) (.atom 13)))))
    (.mul (.mul (.lit 96) (.mul (.pow (.atom 0) 3) (.atom 2))) (.mul (.atom 3) (.mul (.atom 4) (.atom 14)))))))
    (.add (.add (.neg (.mul (.mul (.lit 120) (.pow (.atom 0) 3)) (.mul (.atom 2) (.mul (.pow (.atom 4) 2) (.atom 13)))))
    (.add (.mul (.mul (.lit 6) (.pow (.atom 0) 3)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.atom 4) 3) (.atom 5))))
    (.neg (.mul (.mul (.lit 360) (.mul (.pow (.atom 0) 3) (.pow (.atom 3) 2))) (.mul (.pow (.atom 4) 2) (.mul (.atom 7) (.atom 9)))))))
    (.add (.add (.neg (.mul (.mul (.lit 36) (.mul (.pow (.atom 0) 3) (.atom 3))) (.mul (.pow (.atom 4) 3) (.mul (.atom 6) (.atom 7)))))
    (.neg (.mul (.mul (.lit 108) (.pow (.atom 0) 3)) (.mul (.atom 3) (.mul (.pow (.atom 4) 3) (.atom 7))))))
    (.add (.neg (.mul (.mul (.lit 216) (.pow (.atom 0) 3)) (.mul (.atom 3) (.mul (.pow (.atom 4) 3) (.atom 18)))))
    (.mul (.mul (.lit 72) (.pow (.atom 0) 3)) (.mul (.atom 3) (.mul (.pow (.atom 4) 3) (.atom 21))))))))
    (.add (.add (.add (.mul (.mul (.lit 24) (.pow (.atom 0) 3)) (.mul (.pow (.atom 4) 2) (.mul (.atom 5) (.atom 13))))
    (.add (.mul (.mul (.lit 72) (.mul (.pow (.atom 0) 3) (.atom 4))) (.mul (.atom 7) (.mul (.atom 9) (.atom 13))))
    (.mul (.mul (.lit 72) (.pow (.atom 0) 3)) (.mul (.atom 4) (.mul (.atom 7) (.atom 14))))))
    (.add (.add (.mul (.mul (.lit 72) (.mul (.pow (.atom 0) 2) (.atom 1))) (.mul (.mul (.atom 3) (.pow (.atom 4) 3)) (.mul (.atom 7) (.atom 8))))
    (.neg (.mul (.mul (.lit 72) (.mul (.pow (.atom 0) 2) (.atom 1))) (.mul (.atom 3) (.mul (.pow (.atom 4) 3) (.atom 23))))))
    (.add (.neg (.mul (.mul (.lit 30) (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2))) (.mul (.pow (.atom 3) 2) (.mul (.pow (.atom 4) 2) (.atom 13)))))
    (.mul (.mul (.lit 30) (.pow (.atom 0) 2)) (.mul (.pow (.atom 2) 2) (.mul (.atom 4) (.pow (.atom 13) 2)))))))
    (.add (.add (.add (.mul (.mul (.lit 48) (.mul (.pow (.atom 0) 2) (.pow (.atom 3) 2))) (.mul (.pow (.atom 4) 3) (.mul (.atom 6) (.atom 8))))
    (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.atom 4) 3) (.pow (.atom 7) 2)))))
    (.add (.mul (.mul (.lit 96) (.pow (.atom 0) 2)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.atom 4) 3) (.atom 8))))
    (.mul (.mul (.lit 192) (.pow (.atom 0) 2)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.atom 4) 3) (.atom 19))))))
    (.add (.add (.neg (.mul (.mul (.lit 48) (.pow (.atom 0) 2)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.atom 4) 3) (.atom 22)))))
    (.neg (.mul (.mul (.lit 402) (.pow (.atom 0) 2)) (.mul (.pow (.atom 3) 2) (.mul (.atom 4) (.pow (.atom 13) 2))))))
    (.add (.mul (.lit 192) (.mul (.pow (.atom 0) 2) (.pow (.atom 13) 3)))
    (.neg (.mul (.mul (.lit 36) (.mul (.atom 0) (.atom 1))) (.mul (.pow (.atom 3) 2) (.mul (.pow (.atom 4) 3) (.pow (.atom 8) 2)))))))))))

theorem gradedH : wtH.ok=true ∧ wtH.wt=3 := by decide +kernel

theorem weightH (a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 e : K) :
    e^3*lowH a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 =
    lowH a b lam w (e*t) r5 r6 r7 r8 (e^1*x) (e^2*p) (e^3*f) (e^4*j) (e^1*y) (e^2*v) (e^3*g) (e^4*i) r9 r10 r11 r12 r13 r14 r15 r16 := by
  have a := Expr.hom e (scaling_eq a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 e) _ gradedH.1
  rw [gradedH.2] at a
  exact a

end QSR.Integration.Ord.AxisField.Lower.FourthAT
