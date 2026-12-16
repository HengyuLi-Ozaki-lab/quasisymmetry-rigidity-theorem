import CoreAL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TestAL
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]
theorem flat_zero {σ : ℕ → K} {v : K} {p : PackT.Data} (e : Env O σ)
    (c : Correct σ v p) (b : zeroCheck (squash p) = true) : v = 0 := by
  apply zero_spec (p:=squash p) _ e.nz b
  intro ok
  obtain ⟨ns,cap,eq⟩ := c ok
  obtain ⟨d,g⟩ := flat_spec e _ _ cap
  exact ⟨ns,d,g.trans eq⟩

noncomputable def pC0 : Term55 := (.add (.add (.add (.add (.mul (.neg (.lit 640)) (.pow (.atom 11) 3)) (.mul (.neg (.lit 288)) (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11))))) (.add (.mul (.lit 56) (.pow (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11))) 2)) (.mul (.lit 128) (.pow (.atom 11) 4)))) (.add (.add (.mul (.lit 544) (.pow (.atom 11) 2)) (.mul (.lit 576) (.atom 11))) (.add (.mul (.lit 1728) (.add (.atom 6) (.atom 11))) (.mul (.neg (.lit 1600)) (.mul (.add (.atom 6) (.atom 11)) (.atom 11)))))) (.add (.add (.add (.mul (.neg (.lit 384)) (.mul (.atom 11) (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11))))) (.mul (.neg (.lit 288)) (.mul (.atom 11) (.pow (.add (.atom 6) (.atom 11)) 2)))) (.add (.mul (.neg (.lit 96)) (.mul (.add (.atom 6) (.atom 11)) (.pow (.atom 11) 3))) (.mul (.lit 96) (.mul (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11))) (.pow (.add (.atom 6) (.atom 11)) 2))))) (.add (.add (.mul (.lit 96) (.mul (.pow (.add (.atom 6) (.atom 11)) 2) (.pow (.atom 11) 2))) (.mul (.lit 128) (.mul (.add (.atom 6) (.atom 11)) (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11)))))) (.add (.mul (.lit 176) (.mul (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11))) (.pow (.atom 11) 2))) (.add (.mul (.lit 672) (.mul (.add (.atom 6) (.atom 11)) (.pow (.atom 11) 2))) (.mul (.mul (.neg (.lit 96)) (.add (.atom 6) (.atom 11))) (.mul (.atom 11) (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11))))))))))
noncomputable def pC1 : Term55 := (.add (.add (.add (.neg (.lit 432)) (.mul (.neg (.lit 64)) (.pow (.atom 11) 2))) (.add (.mul (.lit 4) (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11)))) (.mul (.lit 4) (.pow (.atom 11) 3)))) (.add (.add (.mul (.lit 256) (.atom 11)) (.mul (.neg (.lit 20)) (.mul (.add (.atom 6) (.atom 11)) (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11)))))) (.add (.mul (.neg (.lit 20)) (.mul (.add (.atom 6) (.atom 11)) (.pow (.atom 11) 2))) (.add (.mul (.lit 6) (.mul (.atom 11) (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11))))) (.mul (.lit 72) (.mul (.add (.atom 6) (.atom 11)) (.atom 11)))))))
noncomputable def pC2 : Term55 := (.add (.sub (.atom 5) (.mul (.sub (.atom 11) (.lit 2)) (.atom 11))) (.add (.pow (.atom 11) 2) (.mul (.neg (.lit 4)) (.atom 11))))
noncomputable def left0 : Term55 := (.lit 1)
noncomputable def right0 : Term55 := (.mul (.mul (.mul (.mul (.neg (.lit 12288)) (.atom 1)) (.pow (.atom 0) 5)) (.pow (.atom 2) 2)) (.add (.add (.mul (.mul pC0 (.pow (.atom 4) 6)) (.pow (.mul (.mul (.lit 2) (.atom 2)) (.atom 0)) 0)) (.mul (.mul pC1 (.pow (.atom 4) 5)) (.pow (.mul (.mul (.lit 2) (.atom 2)) (.atom 0)) 1))) (.mul (.mul pC2 (.pow (.atom 4) 4)) (.pow (.mul (.mul (.lit 2) (.atom 2)) (.atom 0)) 2))))
theorem same0 : zeroCheck (squash ((((runCode left0).mul strip3AI).plus (runCode right0).neg))) = true := by
  decide +kernel

theorem clear0 (x y z V Z VU : F) (eq : VU = V*Z) :
    (((((((-640)*(x^3))+((-288)*y))+((56*(y^2))+(128*(x^4))))+(((544*(x^2))+(576*x))+((1728*z)+((-1600)*(z*x)))))+(((((-384)*(x*y))+((-288)*(x*(z^2))))+(((-96)*(z*(x^3)))+(96*(y*(z^2)))))+(((96*((z^2)*(x^2)))+(128*(z*y)))+((176*(y*(x^2)))+((672*(z*(x^2)))+(((-96)*z)*(x*y)))))))*Z^6*VU^0)+(((((-432)+((-64)*(x^2)))+((4*y)+(4*(x^3))))+(((256*x)+((-20)*(z*y)))+(((-20)*(z*(x^2)))+((6*(x*y))+(72*(z*x))))))*Z^5*VU^1)+((y+((x^2)+((-4)*x)))*Z^4*VU^2) = Z^6*pC x y z V := by
  rw [eq]
  unfold pC
  ring

theorem decode0 {σ : ℕ → K} (e : Env O σ) {a E : K}
    (eq : 2*σ 2*σ 0 = E*σ 4) (h : Correct σ a strip3AI) :
    1*a =
      -12288*σ 1*σ 0^5*σ 2^2*(σ 4^6*pC (σ 11) (σ 5-(σ 11-2)*σ 11) (σ 6+σ 11) E) := by
  have z := flat_zero e (((pval_spec σ e.nz left0).mul h).plus (pval_spec σ e.nz right0).neg) same0
  rw [←sub_eq_add_neg,sub_eq_zero] at z
  rw [←clear0 (σ 11) (σ 5-(σ 11-2)*σ 11) (σ 6+σ 11) E _ _ eq]
  change ((1:ℕ):K)*a = _ at z
  rw [Nat.cast_one] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.TestAL
