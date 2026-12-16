import ValueZ
import Phys0ac
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e V Z : K} {ν : ℚ}


noncomputable def headLead : Term55 := (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.add (.sub (.mul (.lit 8) (.pow (.atom 43) 2)) (.mul (.mul (.lit 4) (.atom 43)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 36) (.atom 43)) (.atom 41)) (.atom 42))) (.mul (.mul (.lit 16) (.atom 43)) (.pow (.atom 42) 2))) (.mul (.mul (.lit 8) (.atom 44)) (.atom 41))) (.mul (.mul (.lit 8) (.atom 44)) (.atom 42))) (.mul (.lit 8) (.pow (.atom 53) 2))) (.mul (.mul (.mul (.lit 20) (.atom 53)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.lit 16) (.atom 53)) (.atom 52)) (.atom 42))) (.mul (.mul (.lit 8) (.atom 54)) (.atom 52))) (.mul (.mul (.lit 4) (.pow (.atom 52) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 4) (.pow (.atom 52) 2)) (.atom 41)) (.atom 42))) (.mul (.mul (.lit 32) (.pow (.atom 41) 3)) (.atom 42))) (.mul (.mul (.lit 28) (.pow (.atom 41) 2)) (.pow (.atom 42) 2))) (.mul (.mul (.lit 4) (.atom 41)) (.pow (.atom 42) 3)))

noncomputable def curveLead {D : Type} [Field D] (w x d e t f j : D) : D := (((((((((((((((8*(d^2))-((4*d)*(w^2)))+(((36*d)*w)*x))-((16*d)*(x^2)))-((8*e)*w))+((8*e)*x))+(8*(f^2)))+(((20*f)*t)*w))-(((16*f)*t)*x))+((8*j)*t))-((4*(t^2))*(w^2)))+(((4*(t^2))*w)*x))+((32*(w^3))*x))-((28*(w^2))*(x^2)))+((4*w)*(x^3)))

theorem testLead : test (wt (-1) (2) (2)) (wt (0) (1) (1)) (wt (0) (0) (0)) 8 4 0
    ((runCode headLead).plus baseR.neg) = true := by decide +kernel

theorem curveLead_read (h : Ready u m) (r : Remaining) :
    readW0q h r headLead = curveLead (W h) (X h) (δ (X h)) (δ (δ (X h))) (torque h) (δ (torque h)) (δ (δ (torque h))) := by
  have eq : readW0q h r headLead = (((((((((((((((((8:ℕ):K)*((δ (X h))^2))-((((4:ℕ):K)*(δ (X h)))*((W h)^2)))+(((((36:ℕ):K)*(δ (X h)))*(W h))*(X h)))-((((16:ℕ):K)*(δ (X h)))*((X h)^2)))-((((8:ℕ):K)*(δ (δ (X h))))*(W h)))+((((8:ℕ):K)*(δ (δ (X h))))*(X h)))+(((8:ℕ):K)*((δ (torque h))^2)))+(((((20:ℕ):K)*(δ (torque h)))*(torque h))*(W h)))-(((((16:ℕ):K)*(δ (torque h)))*(torque h))*(X h)))+((((8:ℕ):K)*(δ (δ (torque h))))*(torque h)))-((((4:ℕ):K)*((torque h)^2))*((W h)^2)))+(((((4:ℕ):K)*((torque h)^2))*(W h))*(X h)))+((((32:ℕ):K)*((W h)^3))*(X h)))-((((28:ℕ):K)*((W h)^2))*((X h)^2)))+((((4:ℕ):K)*(W h))*((X h)^3))) := rfl
  rw [eq]
  simp only [Nat.cast_ofNat]
  rfl

theorem scaleLead {D : Type} [Field D] (e uw ux ud ue ut uf uj : D) :
    e^4*curveLead uw ux ud ue ut uf uj =
    curveLead (e*uw) (e*ux) (e*e^1*ud) (e*e^2*ue) (e*ut) (e*e^1*uf) (e*e^2*uj) := by
  unfold curveLead
  ring

theorem reduceLead {uw ux ud ue ut uf uj : ResidueField O} 
    (hw : Reduces O (e*W h) uw)
    (hx : Reduces O (e*X h) ux)
    (hd : Reduces O (e*e^1*δ (X h)) ud)
    (he : Reduces O (e*e^2*δ (δ (X h))) ue)
    (ht : Reduces O (e*torque h) ut)
    (hf : Reduces O (e*e^1*δ (torque h)) uf)
    (hj : Reduces O (e*e^2*δ (δ (torque h))) uj) :
    Reduces O (e^4*curveLead (W h) (X h) (δ (X h)) (δ (δ (X h))) (torque h) (δ (torque h)) (δ (δ (torque h)))) (curveLead uw ux ud ue ut uf uj) := by
  rw [scaleLead]
  have z₀ := ((((((((((((((((num O 8).mul (hd.pow 2)).sub (((num O 4).mul hd).mul (hw.pow 2))).add ((((num O 36).mul hd).mul hw).mul hx)).sub (((num O 16).mul hd).mul (hx.pow 2))).sub (((num O 8).mul he).mul hw)).add (((num O 8).mul he).mul hx)).add ((num O 8).mul (hf.pow 2))).add ((((num O 20).mul hf).mul ht).mul hw)).sub ((((num O 16).mul hf).mul ht).mul hx)).add (((num O 8).mul hj).mul ht)).sub (((num O 4).mul (ht.pow 2)).mul (hw.pow 2))).add ((((num O 4).mul (ht.pow 2)).mul hw).mul hx)).add (((num O 32).mul (hw.pow 3)).mul hx)).sub (((num O 28).mul (hw.pow 2)).mul (hx.pow 2))).add (((num O 4).mul hw).mul (hx.pow 3)))
  simp only [Nat.cast_ofNat] at z₀
  exact z₀

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
