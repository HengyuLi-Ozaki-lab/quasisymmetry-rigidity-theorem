import Assembly2
import PinAspect

/-! Apply the characteristic-zero exclusion at the true normalized aspect.
The remaining projection must be supplied by the actual fifth-order
calculation, including its fourth-order consequences and both elimination steps. -/
namespace QSR.Integration
open QSR.Target QSR.LocalJet Polynomial Set
noncomputable section

def PinneyProjection : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r → m.CorrectRows r →
    Pivot.PinneyCase m →
    let h := 1 - 4*(Pivot.c m)^2/(Pivot.M m)^2
    aeval h (Pin.integral Pin.rawFirst) = 0 ∧
    aeval h (Pin.integral Pin.rawSecond) = 0

theorem excludePinney_of_projection (pr : PinneyProjection) : ExcludePinney := by
  intro Ω B p Ψ u ho he hq m r ready sec rows pin
  have hz := pr Ω B p Ψ u ho he hq m r ready sec rows pin
  have box := Pivot.fifth_box ready ho he hq pin.singular
  exact Pin.no_aspect box.1 box.2.1 hz.1 hz.2

end
end QSR.Integration
