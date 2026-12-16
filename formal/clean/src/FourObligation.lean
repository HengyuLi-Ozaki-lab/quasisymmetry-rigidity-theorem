import FourBridge
import FourConsequences

/-! The remaining five rows must use the same nine measured constants. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Source Set
open Ord.Lead.Perm Ord.Lead.Perm.Body Ord.Lead.Perm.Body.Step

namespace Ord.Lead.Perm.Body.Four
open QSR.PinCert

def Five (c M t : ℝ) (z : High) : Prop :=
  ∃ q : Free, let f := z.free q
    num7 c M t f = 0 ∧ num8 c M t f = 0 ∧ num9 c M t f = 0 ∧
    num10 c M t f = 0 ∧ num11 c M t f = 0

theorem together {c M t : ℝ} {z : High} (s : Seven c M t z) (f : Five c M t z) :
    ∃ q : Free, Laurent c M t q := by
  obtain ⟨q,k⟩ := f
  obtain ⟨a,b,d,e,g,h,i⟩ := s q
  exact ⟨z.free q,a,b,d,e,g,h,i,k⟩

def ThroughSeven {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) : Prop :=
  ThroughFour h pin r ∧ Seven (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r)) ∧
  Pivot.quartic (Pivot.M m) (Pivot.c m) (Pivot.t₀ m) = 0 ∧ m.lam ≠ 0

end Ord.Lead.Perm.Body.Four

open Ord.Lead.Perm.Body.Four

def FifthOnly : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r → m.CorrectRows r →
    ∀ pin : Pivot.PinneyCase m, Entry m r → Normal m r → ThroughSeven h pin r →
    Five (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r))

/-- Necessity by impossibility. This direction does not compute a fifth jet. -/
theorem fifth_of_after_fourth (a : LaurentAfterFourth) : FifthOnly := by
  intro Ω B p Ψ u ho he hq m r h sec rows pin ent n t
  obtain ⟨v,w⟩ := a Ω B p Ψ u ho he hq m r h sec rows pin ent n t.1
  exact (PinCert.no_modes pin.signs.1 pin.signs.2 w).elim

end QSR.Integration
