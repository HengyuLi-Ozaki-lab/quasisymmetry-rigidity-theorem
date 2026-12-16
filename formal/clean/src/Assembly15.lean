import First15

/-! A15 leaves only the membership of the second lower-order row. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Lead
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem first_mem (h : Ready u m) (r : Remaining) :
    Tracks (L h 2) (fun s => (system m.a m.b m.lam r).lowR (low m s)) := by
  change Tracks _ (fun s => measuredR (par m r) (low m s))
  have ha : (par m r).a ≠ 0 := m.a_ne
  simp only [measuredR,if_neg ha]
  exact LowJet.first_remainder h _ ha

theorem lower_of_second (h : Ready u m) (r : Remaining)
    (mem : Tracks (L h 3) (fun s => lowerH (par m r) r (jet m s))) :
    LowerMembership h (system m.a m.b m.lam r) := by
  refine ⟨first_mem h r,?_⟩
  simp only [system,model,canonical,dif_neg m.a_ne]
  exact mem

theorem seven_of_second (h : Ready u m) {r : Remaining} (rows : m.CorrectRows r)
    (ord : ∃ s, Pivot.Ordinary m s)
    (mem : Tracks (L h 3) (fun s => lowerH (par m r) r (jet m s))) :
    intrinsic h = L h 3 ∧ ∃ b : Bool, intrinsic h =
      Principal.chart δ (inc (curvature h)) (inc (shear h)) b :=
  physical_seven h rows ord (lower_of_second h r mem)

end QSR.Integration.Ord.AxisField
