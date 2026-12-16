import Flat1F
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

noncomputable def pBal : Term55 := (.add (.mul (.mul (.neg (.atom 2)) (.atom 3)) (.sub (.add (.add (.mul (.mul (.mul (.neg (.atom 2)) (.atom 3)) (.atom 4)) (.atom 52)) (.mul (.mul (.mul (.lit 2) (.atom 2)) (.atom 3)) (.pow (.atom 52) 2))) (.mul (.mul (.lit 2) (.atom 2)) (.atom 4))) (.mul (.mul (.lit 2) (.atom 2)) (.atom 52)))) (.mul (.atom 2) (.add (.mul (.atom 2) (.sub (.atom 9) (.lit 2))) (.mul (.atom 3) (.atom 11)))))

theorem readpBal (h : Ready u m) (r : Remaining) :
    readW0q h r pBal = ((((-(realInclusion m.a))*(realInclusion m.b))*(((((((-(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*(torque h))+(((2*(realInclusion m.a))*(realInclusion m.b))*((torque h)^2)))+((2*(realInclusion m.a))*(realInclusion m.lam)))-((2*(realInclusion m.a))*(torque h))))+((realInclusion m.a)*(((realInclusion m.a)*((realInclusion (r.m₂ 0))-2))+((realInclusion m.b)*(realInclusion (r.m₂ 2)))))) := by
  have z : readW0q h r pBal = ((((-(realInclusion m.a))*(realInclusion m.b))*(((((((-(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*(torque h))+(((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((torque h)^2)))+((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam)))-((((2:ℕ):K)*(realInclusion m.a))*(torque h))))+((realInclusion m.a)*(((realInclusion m.a)*((realInclusion (r.m₂ 0))-((2:ℕ):K)))+((realInclusion m.b)*(realInclusion (r.m₂ 2)))))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def polypBal {E : Type} [_root_.Field E] (a b l m0 m2 t : E) := -a*b*(-a*b*l*t + 2*a*b*t^2 + 2*a*l - 2*a*t) + a*(a*(m0 - 2) + b*m2)

theorem liftpBal (r : Remaining) (co : ConstantsIn O) {t : ResidueField O}
    (rt : Reduces O (torque h) t) : Reduces O (readW0q h r pBal)
      (polypBal (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) (putConstant co (r.m₂ 0:ℂ)) (putConstant co (r.m₂ 2:ℂ)) t) := by
  have ra := co.specialize (m.a:ℂ)
  have rb := co.specialize (m.b:ℂ)
  have rl := co.specialize (m.lam:ℂ)
  have rm0 := co.specialize (r.m₂ 0:ℂ)
  have rm2 := co.specialize (r.m₂ 2:ℂ)
  rw [readpBal]
  have z := ((((ra.neg).mul rb).mul (((((((ra.neg).mul rb).mul rl).mul rt).add ((((num O 2).mul ra).mul rb).mul (rt.pow 2))).add (((num O 2).mul ra).mul rl)).sub (((num O 2).mul ra).mul rt))).add (ra.mul ((ra.mul (rm0.sub (num O 2))).add (rb.mul rm2))))
  simp only [Nat.cast_ofNat] at z
  exact z

noncomputable def pAdj : Term55 := (.add (.add (.sub (.sub (.add (.mul (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.pow (.atom 4) 2)) (.mul (.mul (.pow (.atom 2) 2) (.pow (.atom 3) 2)) (.atom 16))) (.mul (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.atom 3)) (.atom 4))) (.mul (.mul (.mul (.mul (.lit 5) (.atom 2)) (.atom 3)) (.atom 4)) (.add (.mul (.atom 2) (.sub (.atom 9) (.lit 2))) (.mul (.atom 3) (.atom 11))))) (.mul (.mul (.mul (.lit 2) (.atom 2)) (.atom 3)) (.add (.add (.mul (.mul (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.atom 3)) (.atom 4)) (.atom 52)) (.mul (.mul (.mul (.lit 2) (.atom 2)) (.atom 3)) (.pow (.atom 52) 2))) (.mul (.atom 52) (.add (.mul (.mul (.lit 2) (.atom 2)) (.sub (.atom 9) (.lit 2))) (.mul (.mul (.lit 2) (.atom 3)) (.atom 11))))))) (.mul (.atom 2) (.add (.mul (.mul (.lit 6) (.atom 2)) (.sub (.atom 9) (.lit 2))) (.mul (.mul (.lit 6) (.atom 3)) (.atom 11)))))

theorem readpAdj (h : Ready u m) (r : Remaining) :
    readW0q h r pAdj = ((((((((2*((realInclusion m.a)^2))*((realInclusion m.b)^2))*((realInclusion m.lam)^2))+((((realInclusion m.a)^2)*((realInclusion m.b)^2))*(realInclusion r.n₂)))-(((2*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam)))-((((5*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*(((realInclusion m.a)*((realInclusion (r.m₂ 0))-2))+((realInclusion m.b)*(realInclusion (r.m₂ 2))))))+(((2*(realInclusion m.a))*(realInclusion m.b))*(((((((-4)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*(torque h))+(((2*(realInclusion m.a))*(realInclusion m.b))*((torque h)^2)))+((torque h)*(((2*(realInclusion m.a))*((realInclusion (r.m₂ 0))-2))+((2*(realInclusion m.b))*(realInclusion (r.m₂ 2))))))))+((realInclusion m.a)*(((6*(realInclusion m.a))*((realInclusion (r.m₂ 0))-2))+((6*(realInclusion m.b))*(realInclusion (r.m₂ 2)))))) := by
  have z : readW0q h r pAdj = ((((((((((2:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*((realInclusion m.lam)^2))+((((realInclusion m.a)^2)*((realInclusion m.b)^2))*(realInclusion r.n₂)))-(((((2:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam)))-((((((5:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*(((realInclusion m.a)*((realInclusion (r.m₂ 0))-((2:ℕ):K)))+((realInclusion m.b)*(realInclusion (r.m₂ 2))))))+(((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(((((((-((4:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*(torque h))+(((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((torque h)^2)))+((torque h)*(((((2:ℕ):K)*(realInclusion m.a))*((realInclusion (r.m₂ 0))-((2:ℕ):K)))+((((2:ℕ):K)*(realInclusion m.b))*(realInclusion (r.m₂ 2))))))))+((realInclusion m.a)*(((((6:ℕ):K)*(realInclusion m.a))*((realInclusion (r.m₂ 0))-((2:ℕ):K)))+((((6:ℕ):K)*(realInclusion m.b))*(realInclusion (r.m₂ 2)))))) := rfl
  simpa only [Nat.cast_ofNat] using z

noncomputable def polypAdj {E : Type} [_root_.Field E] (a b l m0 m2 n t : E) := 2*a^2*b^2*l^2 + a^2*b^2*n - 2*a^2*b*l - 5*a*b*l*(a*(m0 - 2) + b*m2) + 2*a*b*(-4*a*b*l*t + 2*a*b*t^2 + t*(2*a*(m0 - 2) + 2*b*m2)) + a*(6*a*(m0 - 2) + 6*b*m2)

theorem liftpAdj (r : Remaining) (co : ConstantsIn O) {t : ResidueField O}
    (rt : Reduces O (torque h) t) : Reduces O (readW0q h r pAdj)
      (polypAdj (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) (putConstant co (r.m₂ 0:ℂ)) (putConstant co (r.m₂ 2:ℂ)) (putConstant co (r.n₂:ℂ)) t) := by
  have ra := co.specialize (m.a:ℂ)
  have rb := co.specialize (m.b:ℂ)
  have rl := co.specialize (m.lam:ℂ)
  have rm0 := co.specialize (r.m₂ 0:ℂ)
  have rm2 := co.specialize (r.m₂ 2:ℂ)
  have rn := co.specialize (r.n₂:ℂ)
  rw [readpAdj]
  have z := (((((((((num O 2).mul (ra.pow 2)).mul (rb.pow 2)).mul (rl.pow 2)).add (((ra.pow 2).mul (rb.pow 2)).mul rn)).sub ((((num O 2).mul (ra.pow 2)).mul rb).mul rl)).sub (((((num O 5).mul ra).mul rb).mul rl).mul ((ra.mul (rm0.sub (num O 2))).add (rb.mul rm2)))).add ((((num O 2).mul ra).mul rb).mul ((((((((num O 4).neg).mul ra).mul rb).mul rl).mul rt).add ((((num O 2).mul ra).mul rb).mul (rt.pow 2))).add (rt.mul ((((num O 2).mul ra).mul (rm0.sub (num O 2))).add (((num O 2).mul rb).mul rm2)))))).add (ra.mul ((((num O 6).mul ra).mul (rm0.sub (num O 2))).add (((num O 6).mul rb).mul rm2))))
  simp only [Nat.cast_ofNat] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
