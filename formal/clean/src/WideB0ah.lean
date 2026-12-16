import PackB0ah
import Top0ah
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 840000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

noncomputable def termBW : Term55 := (.mul (.atom 15) (.add (.add (.mul (.atom 15) (.add (.mul (.mul (.mul (.lit 5184) (.atom 16)) (.pow (.atom 2) 4)) (.atom 17)) (.mul (.mul (.mul (.lit 4992) (.pow (.atom 2) 4)) (.atom 17)) (.atom 14)))) (.mul (.atom 16) (.add (.add (.sub (.mul (.atom 16) (.add (.sub (.mul (.mul (.mul (.neg (.lit 576)) (.atom 16)) (.pow (.atom 2) 3)) (.atom 17)) (.mul (.mul (.mul (.lit 1728) (.pow (.atom 2) 3)) (.atom 17)) (.atom 12))) (.mul (.mul (.mul (.lit 768) (.pow (.atom 2) 3)) (.atom 17)) (.atom 14)))) (.mul (.mul (.mul (.lit 1152) (.pow (.atom 2) 3)) (.atom 17)) (.pow (.atom 12) 2))) (.mul (.atom 13) (.sub (.mul (.mul (.mul (.lit 288) (.pow (.atom 2) 3)) (.atom 13)) (.atom 17)) (.mul (.mul (.mul (.lit 288) (.pow (.atom 2) 3)) (.atom 17)) (.atom 12))))) (.mul (.atom 14) (.add (.add (.mul (.mul (.mul (.neg (.lit 576)) (.pow (.atom 2) 3)) (.atom 13)) (.atom 17)) (.mul (.mul (.mul (.lit 768) (.pow (.atom 2) 3)) (.atom 17)) (.atom 12))) (.mul (.mul (.mul (.lit 2112) (.pow (.atom 2) 3)) (.atom 17)) (.atom 14))))))) (.mul (.atom 14) (.add (.mul (.atom 13) (.add (.mul (.mul (.mul (.neg (.lit 96)) (.pow (.atom 2) 3)) (.atom 13)) (.atom 17)) (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 3)) (.atom 17)) (.atom 12)))) (.mul (.atom 14) (.add (.mul (.mul (.mul (.lit 192) (.pow (.atom 2) 3)) (.atom 13)) (.atom 17)) (.mul (.mul (.mul (.lit 2496) (.pow (.atom 2) 3)) (.atom 17)) (.atom 14))))))))
noncomputable def formBW {F : Type} [Field F] (ρ : ℕ → F) : F := ((ρ 15)*((((ρ 15)*((((5184*(ρ 16))*((ρ 2)^4))*(ρ 17))+(((4992*((ρ 2)^4))*(ρ 17))*(ρ 14))))+((ρ 16)*(((((ρ 16)*((((((-576)*(ρ 16))*((ρ 2)^3))*(ρ 17))-(((1728*((ρ 2)^3))*(ρ 17))*(ρ 12)))+(((768*((ρ 2)^3))*(ρ 17))*(ρ 14))))-(((1152*((ρ 2)^3))*(ρ 17))*((ρ 12)^2)))+((ρ 13)*((((288*((ρ 2)^3))*(ρ 13))*(ρ 17))-(((288*((ρ 2)^3))*(ρ 17))*(ρ 12)))))+((ρ 14)*((((((-576)*((ρ 2)^3))*(ρ 13))*(ρ 17))+(((768*((ρ 2)^3))*(ρ 17))*(ρ 12)))+(((2112*((ρ 2)^3))*(ρ 17))*(ρ 14)))))))+((ρ 14)*(((ρ 13)*(((((-96)*((ρ 2)^3))*(ρ 13))*(ρ 17))+(((96*((ρ 2)^3))*(ρ 17))*(ρ 12))))+((ρ 14)*((((192*((ρ 2)^3))*(ρ 13))*(ρ 17))+(((2496*((ρ 2)^3))*(ρ 17))*(ρ 14))))))))

theorem reBW : topMark (-10) 5 cleanB.re=true := by decide +kernel
theorem imBW : topMark (-10) 5 cleanB.im=true := by decide +kernel
theorem evalBW :
    zeroCheck ((runCode termBW).plus (head (-10) 5 cleanB).neg)=true :=
  by decide +kernel

theorem sourceBW (r : Remaining) (rows : FieldRows h r) {J d v C D : ResidueField O}
    (g : Strip h O e i 1 0 ι 0 0 J d v C D) :
    formBW (values g r)=0 := by
  let ρ := values g r
  have v0 := mask_valid (h:=checkB r rows g.toRotation)
    (p:=basicBR) (q:=basicBI) (σ:=shifted h r i) (basis_ne h r)
    (by decide +kernel) (by decide +kernel)
  have z0 := routeWide (g.top r) g.ri v0 reBW imBW termBW evalBW
  change ((ρ 15)*((((ρ 15)*((((((5184:ℕ):ResidueField O)*(ρ 16))*((ρ 2)^4))*(ρ 17))+(((((4992:ℕ):ResidueField O)*((ρ 2)^4))*(ρ 17))*(ρ 14))))+((ρ 16)*(((((ρ 16)*((((((-((576:ℕ):ResidueField O))*(ρ 16))*((ρ 2)^3))*(ρ 17))-(((((1728:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 17))*(ρ 12)))+(((((768:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 17))*(ρ 14))))-(((((1152:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 17))*((ρ 12)^2)))+((ρ 13)*((((((288:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 13))*(ρ 17))-(((((288:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 17))*(ρ 12)))))+((ρ 14)*((((((-((576:ℕ):ResidueField O))*((ρ 2)^3))*(ρ 13))*(ρ 17))+(((((768:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 17))*(ρ 12)))+(((((2112:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 17))*(ρ 14)))))))+((ρ 14)*(((ρ 13)*(((((-((96:ℕ):ResidueField O))*((ρ 2)^3))*(ρ 13))*(ρ 17))+(((((96:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 17))*(ρ 12))))+((ρ 14)*((((((192:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 13))*(ρ 17))+(((((2496:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 17))*(ρ 14))))))))=0 at z0
  simpa only [formBW,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z0

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
