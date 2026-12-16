import ActualTR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTR
open FaceZ





open CommonTQ Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

noncomputable def plain : Term55→Bool :=
  @Term55.rec (fun _ => Bool) (fun i => decide (i<15 ∨ i=16)) (fun _ => true)
    (fun _ _ x y => x && y) (fun _ _ x y => x && y) (fun _ x => x)
    (fun _ x => x) (fun _ _ => false) (fun _ _ x y => x && y) (fun _ _ x y => x && y)
    (fun _ _ x => x)

noncomputable def hit : Term55 := (.mul (.pow (.atom 0) 2) (.add (.mul (.atom 0) (.add (.mul (.atom 5) (.add (.neg (.lit 108)) (.add (.mul (.neg (.lit 72)) (.atom 4)) (.mul (.neg (.lit 9)) (.mul (.atom 1) (.atom 2)))))) (.add (.mul (.neg (.lit 216)) (.atom 8)) (.mul (.lit 72) (.atom 11))))) (.add (.mul (.neg (.lit 72)) (.mul (.atom 2) (.atom 13))) (.mul (.mul (.lit 90) (.atom 2)) (.mul (.atom 5) (.atom 6))))))
noncomputable def quad : Term55 := (.div (.add (.mul (.lit 3711) (.pow (.atom 15) 2)) (.lit 119795)) (.lit 3711))

structure Facts (σ : ℕ→F) : Prop where
  nz : basis σ≠0
  row : Rows σ PackT.Data.atom
  force : ev σ hit=0
  cycle : ev σ quad=0
  split : ∀ p q, plain p=true → plain q=true → ev σ p+σ 15*ev σ q=0 →
    ev σ p=0 ∧ ev σ q=0

theorem certify (f : Facts σ) {d : PackT.Data} {g : Term55}
    (c : PackT.Correct σ 0 d)
    (e : zeroCheck ((run PackT.Data.atom g).plus d.neg)=true) :
    ev σ g=0 := by
  have h := (run_correct (τ:=σ) f.nz (base σ) g).plus c.neg
  rw [neg_zero,add_zero] at h
  exact zero_spec h f.nz e


end CommonTR
end QSR.Integration.Ord.AxisField.Lower
