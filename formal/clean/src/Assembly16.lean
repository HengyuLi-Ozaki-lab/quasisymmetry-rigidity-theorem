import Apply16
import Contract16
import Series16

/-! Both lower terms belong to the actual jet fields. Only one ordinary
point is needed to invert the principal determinant as a field element. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Lead JetRat
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem second_mem (h : Ready u m) (r : Remaining) :
    Tracks (L h 3) (fun s => lowerH (par m r) r (jet m s)) := by
  have ha : (par m r).a ≠ 0 := m.a_ne
  exact (JetRat.contract (c:=par m r) (r:=r) ha (rat_cg ha) (rat_cy ha)).2.tracks h

theorem seven (h : Ready u m) {r : Remaining} (rows : m.CorrectRows r)
    (ord : ∃ s, Pivot.Ordinary m s) :
    intrinsic h = L h 3 ∧ ∃ b : Bool, intrinsic h =
      Principal.chart δ (inc (curvature h)) (inc (shear h)) b :=
  seven_of_second h rows ord (second_mem h r)

end QSR.Integration.Ord.AxisField
