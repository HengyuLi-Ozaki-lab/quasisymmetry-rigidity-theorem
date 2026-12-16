import SolveDTT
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
namespace CommonTT
open FaceZ





open Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

theorem group0 (f : Facts σ) (p : Marks0 σ) : SlowUa.Rows0 (σ 3) (σ 11) (σ 24) :=
  ⟨get0A f p,get0B f p,get0C f p,get0D f p⟩
theorem rows0 {L w x t : ℕ→F} {H J : F} (e : Slow0bc.Enhanced L w x t)
    (g : Labels L SlowUa.X0 H SlowUa.L0 (SlowUa.D0 H J) (SlowUa.M0 J) (SlowUa.N0 H J)) :
    SlowUa.Rows0 H (L 3*t 0) J := by
  have f := facts (J:=J) e g
  have p : Marks0 (slot L w x t SlowUa.X0 H SlowUa.L0 (SlowUa.D0 H J)
      (SlowUa.M0 J) (SlowUa.N0 H J) J) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have z := group0 f p
  exact z

theorem group1 (f : Facts σ) (p : Marks1 σ) : SlowUa.Rows1 (σ 3) (σ 11) (σ 24) :=
  ⟨get1A f p,get1B f p,get1C f p,get1D f p⟩
theorem rows1 {L w x t : ℕ→F} {H J : F} (e : Slow0bc.Enhanced L w x t)
    (g : Labels L SlowUa.X1 H SlowUa.L1 (SlowUa.D1 H J) (SlowUa.M1 J) (SlowUa.N1 H J)) :
    SlowUa.Rows1 H (L 3*t 0) J := by
  have f := facts (J:=J) e g
  have p : Marks1 (slot L w x t SlowUa.X1 H SlowUa.L1 (SlowUa.D1 H J)
      (SlowUa.M1 J) (SlowUa.N1 H J) J) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have z := group1 f p
  exact z

end CommonTT
end QSR.Integration.Ord.AxisField.Lower
