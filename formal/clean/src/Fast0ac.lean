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


noncomputable def headFast : Term55 := (.add (.sub (.add (.sub (.add (.mul (.lit 8) (.pow (.atom 53) 2)) (.mul (.mul (.mul (.lit 20) (.atom 53)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.lit 16) (.atom 53)) (.atom 52)) (.atom 42))) (.mul (.mul (.lit 8) (.atom 54)) (.atom 52))) (.mul (.mul (.lit 4) (.pow (.atom 52) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 4) (.pow (.atom 52) 2)) (.atom 41)) (.atom 42)))

noncomputable def curveFast {D : Type} [Field D] (w x t f j : D) : D := ((((((8*(f^2))+(((20*f)*t)*w))-(((16*f)*t)*x))+((8*j)*t))-((4*(t^2))*(w^2)))+(((4*(t^2))*w)*x))

theorem testFast : test (wt (-1) (2) (2)) (wt (0) (1) (1)) (wt (0) (1) (2)) 8 4 6
    ((runCode headFast).plus baseR.neg) = true := by decide +kernel

theorem curveFast_read (h : Ready u m) (r : Remaining) :
    readW0q h r headFast = curveFast (W h) (X h) (torque h) (δ (torque h)) (δ (δ (torque h))) := by
  have eq : readW0q h r headFast = ((((((((8:ℕ):K)*((δ (torque h))^2))+(((((20:ℕ):K)*(δ (torque h)))*(torque h))*(W h)))-(((((16:ℕ):K)*(δ (torque h)))*(torque h))*(X h)))+((((8:ℕ):K)*(δ (δ (torque h))))*(torque h)))-((((4:ℕ):K)*((torque h)^2))*((W h)^2)))+(((((4:ℕ):K)*((torque h)^2))*(W h))*(X h))) := rfl
  rw [eq]
  simp only [Nat.cast_ofNat]
  rfl

theorem scaleFast {D : Type} [Field D] (e γ uw ux ut uf uj : D) :
    e^2*γ^2*curveFast uw ux ut uf uj =
    curveFast (e*uw) (e*ux) (γ*ut) (γ*e^1*uf) (γ*e^2*uj) := by
  unfold curveFast
  ring

theorem reduceFast {γ : K} {uw ux ut uf uj : ResidueField O} 
    (hw : Reduces O (e*W h) uw)
    (hx : Reduces O (e*X h) ux)
    (ht : Reduces O (γ*torque h) ut)
    (hf : Reduces O (γ*e^1*δ (torque h)) uf)
    (hj : Reduces O (γ*e^2*δ (δ (torque h))) uj) :
    Reduces O (e^2*γ^2*curveFast (W h) (X h) (torque h) (δ (torque h)) (δ (δ (torque h)))) (curveFast uw ux ut uf uj) := by
  rw [scaleFast]
  have z₀ := (((((((num O 8).mul (hf.pow 2)).add ((((num O 20).mul hf).mul ht).mul hw)).sub ((((num O 16).mul hf).mul ht).mul hx)).add (((num O 8).mul hj).mul ht)).sub (((num O 4).mul (ht.pow 2)).mul (hw.pow 2))).add ((((num O 4).mul (ht.pow 2)).mul hw).mul hx))
  simp only [Nat.cast_ofNat] at z₀
  exact z₀

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
