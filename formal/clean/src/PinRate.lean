import PinEval
import PinLow
import PinScaleData

/-! In raw arclength the differentiated scalar is affine in U and V₁,
with fixed energy. There is no need to divide by the curvature derivative. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm
open QSR.Target QSR.LocalJet

def slopeV (c : Coeff) := (3-2*c.p 0)/c.a+2*c.b*c.p 2/c.a^2
def slopeU (c : Coeff) := -2*c.b*c.p 1/c.a

theorem affine_tr (c : Coeff) (k d : ℝ) (ha : c.a ≠ 0) (hk : k ≠ 0) :
    tr c k d = c.p 1 * en c k d / c.a^2 + slopeU c * k^2 + slopeV c * (k*d) := by
  unfold tr slopeU slopeV en
  field_simp
  ring

set_option maxHeartbeats 900000 in
theorem combine (c : Coeff) (k d : ℝ) (ha : c.a ≠ 0) (hk : k ≠ 0) :
    rem c k d + (slopeU c * (2*(k*d)) + slopeV c * (en c k d - 2*(c.a*c.b)*k^2)) =
    rawR c k d := by
  unfold rem slopeU slopeV rawR en
  field_simp
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem along (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) (s : ℝ) :
    let c := par m r
    total c (low m s) = c.p 1 * Pivot.energy m 0 / c.a^2 +
      slopeU c * Pivot.U m s + slopeV c * Pivot.V₁ m s := by
  have ha : (par m r).a ≠ 0 := m.a_ne
  have hk := (Pivot.positive h s).ne'
  dsimp only
  rw [low_eq h pin r s,total_eq _ _ _ ha hk,affine_tr _ _ _ ha hk,
    ← Pivot.conserved h pin.singular s]
  rfl

theorem raw_row (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) (s : ℝ) :
    R m r s = rawR (par m r) (Pivot.k m s) (deriv (Pivot.k m) s) := by
  let c := par m r
  have ha : c.a ≠ 0 := m.a_ne
  have hk := (Pivot.positive h s).ne'
  have sm := rate h s (sm_total (c:=c) ha (show k (low m s) ≠ 0 from hk))
  have eq : (fun t => total c (low m t)) = fun t =>
      c.p 1 * Pivot.energy m 0 / c.a^2 + slopeU c * Pivot.U m t +
        slopeV c * Pivot.V₁ m t := funext (along h pin r)
  rw [eq] at sm
  obtain ⟨du,dv⟩ := Pivot.conic_deriv h pin.singular s
  have dr := sm.unique (((du.const_mul (slopeU c)).const_add
    (c.p 1 * Pivot.energy m 0 / c.a^2)).add (dv.const_mul (slopeV c)))
  have mem : s ∈ m.interval := by simp [Mark.interval,h.full]
  have step : R m r s = remainder c (low m s) + vel m (total c) s :=
    (actual_R m r ⟨s,mem⟩).trans (scalar_derivative r h ⟨s,mem⟩)
  rw [step,dr,low_eq h pin r s,remainder_eq _ _ _ ha hk,← Pivot.conserved h pin.singular s]
  exact combine c _ _ ha hk

end QSR.Integration.Ord.Lead.Perm
