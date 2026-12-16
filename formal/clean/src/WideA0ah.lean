import PackA0ah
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

noncomputable def termAW : Term55 := (.mul (.atom 15) (.add (.mul (.mul (.mul (.neg (.lit 48)) (.atom 16)) (.pow (.atom 2) 3)) (.atom 17)) (.mul (.mul (.mul (.lit 16) (.pow (.atom 2) 3)) (.atom 17)) (.atom 14))))
noncomputable def formAW {F : Type} [Field F] (ρ : ℕ → F) : F := ((ρ 15)*(((((-48)*(ρ 16))*((ρ 2)^3))*(ρ 17))+(((16*((ρ 2)^3))*(ρ 17))*(ρ 14))))

theorem reAW : topMark (-6) 3 cleanA.re=true := by decide +kernel
theorem imAW : topMark (-6) 3 cleanA.im=true := by decide +kernel
theorem evalAW :
    zeroCheck ((runCode termAW).plus (head (-6) 3 cleanA).neg)=true :=
  by decide +kernel

theorem sourceAW (r : Remaining) (rows : FieldRows h r) {J d v C D : ResidueField O}
    (g : Strip h O e i 1 0 ι 0 0 J d v C D) :
    formAW (values g r)=0 := by
  let ρ := values g r
  have v0 := mask_valid (h:=checkA r rows g.toRotation)
    (p:=basicAR) (q:=basicAI) (σ:=shifted h r i) (basis_ne h r)
    (by decide +kernel) (by decide +kernel)
  have z0 := routeWide (g.top r) g.ri v0 reAW imAW termAW evalAW
  change ((ρ 15)*(((((-((48:ℕ):ResidueField O))*(ρ 16))*((ρ 2)^3))*(ρ 17))+(((((16:ℕ):ResidueField O)*((ρ 2)^3))*(ρ 17))*(ρ 14))))=0 at z0
  simpa only [formAW,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z0

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
