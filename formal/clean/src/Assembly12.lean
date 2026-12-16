import FifthBridge
import FifthRad5
import FifthVol4
import FifthFieldSlots

/-! This interface deliberately retains the twenty open scalar checks.
It does not assume an extra property of the field or the mark. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Target QSR.LocalJet

def Remaining20 : Prop :=
  ∀ (p : AtPoint) (z : High) (e : Extra) (g : ℕ → ℝ),
    (∀ j, j < 5 → rad5 p z e g j = 0) ∧
    (∀ j, j ≤ 5 → lon5 p z e g j = 0) ∧
    (∀ j, j < 4 → vol5 p z e g j = 0) ∧
    (∀ j, j ≤ 4 → (p.x^2)^5 * rot5 p z e g j = row p.c p.M p.t z e (p.x^2) p.y j)

theorem sums_iff : Sums ↔ Remaining20 := by
  constructor
  · intro h p z e g
    obtain ⟨a,b,c,d⟩ := h p z e g
    exact ⟨fun j hj => a j hj.le,b,fun j hj => c j hj.le,d⟩
  · intro h p z e g
    obtain ⟨a,b,c,d⟩ := h p z e g
    refine ⟨?_,b,?_,d⟩
    · intro j hj
      rcases hj.eq_or_lt with rfl | lt
      · exact checkRad5 p z e g
      · exact a j lt
    · intro j hj
      rcases hj.eq_or_lt with rfl | lt
      · exact checkVol4 p z e g
      · exact c j lt

theorem projection_of_twenty (a : Remaining20) : ProjectionFive :=
  (sums_iff.mpr a).projection

theorem no_permanent_of_twenty (a : Remaining20)
    {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
    (h : Ready u m) (pin : Pivot.PinneyCase m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) : False :=
  (sums_iff.mpr a).impossible h pin ho he hq

theorem conjectureA_iff_of_twenty (a : Remaining20) : QSR.Target.ConjectureA ↔
    Ord.NoFreeOrbit Ord.Lead.system ∧ QSR.Source.SourceWitnesses := (sums_iff.mpr a).reduction

theorem conjectureA_of_twenty (a : Remaining20) (closed : Ord.NoFreeOrbit Ord.Lead.system)
    (geometry : DC.GeometryInput) : QSR.Target.ConjectureA :=
  conjectureA_of_projection_five closed (projection_of_twenty a) geometry

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
