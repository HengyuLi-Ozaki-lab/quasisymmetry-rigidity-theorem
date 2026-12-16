import SecondRow

/-! The extracted ordinary ODE and the three remaining obligations. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Source Set

namespace Ord.Lead
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}

theorem necessary (h : Ready u m) {r : Remaining} (rows : m.CorrectRows r) (s : ℝ) :
    let A := system m.a m.b m.lam r
    A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0 := by
  obtain ⟨a,b⟩ := corrected_zero m rows
  obtain ⟨v,w⟩ := both_rows h r s
  exact ⟨v.trans (congrFun a s),w.trans (congrFun b s)⟩

theorem nonround_orbit (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (nr : ¬ Round Ω Ψ) :
    ∃ (m : Mark Ω B Ψ) (r : Remaining), Ready u m ∧ m.Sections u p r ∧ m.CorrectRows r ∧
      let A := system m.a m.b m.lam r
      (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
      ((Orbit m A ∧ (FreeArc (Pivot.k m) ∨ FreeArc (S m))) ∨ Pivot.PinneyCase m) := by
  obtain ⟨m,r,h,sec,rows,alt⟩ := nonround_six ho he hq nr
  refine ⟨m,r,h,sec,rows,necessary h rows,?_⟩
  rcases alt with ⟨ord,_⟩|pin
  · have orbit := orbit_of_rows h ho he hq (identify h r) rows ord
    exact Or.inl ⟨orbit,orbit.generator h⟩
  · exact Or.inr pin

theorem ordinary_iff : ExcludeOrdinary ↔ NoFreeOrbit system := by
  constructor
  · intro ex O B p f u ho he hq m r h sec rows A _ orb _
    exact ex O B p f u ho he hq m r h sec rows orb.hasRegular orb.singular
  · intro no
    exact exclude_of_model (model:=system)
      (fun _ _ _ _ _ _ _ _ _ r h _ _ => identify h r) (noOrbit_of_free no)

end Ord.Lead

/-- In the forward direction, an excluded mark has no obligations.
The reverse direction really uses the Laurent contradiction. -/
theorem permanent_iff : ExcludePinney ↔ PinneyLaurent := by
  constructor
  · intro ex O B p f u ho he hq m r h sec rows pin
    exact (ex O B p f u ho he hq m r h sec rows pin).elim
  · intro h
    exact excludePinney_of_projection (pinneyProjection_of_laurent h)

theorem conjectureA_iff_three : QSR.Target.ConjectureA ↔
    (Ord.NoFreeOrbit Ord.Lead.system ∧ PinneyLaurent) ∧ SourceWitnesses := by
  rw [conjectureA_iff_exclusions_sources,Ord.Lead.ordinary_iff,permanent_iff]

theorem conjectureA_of_three (closed : Ord.NoFreeOrbit Ord.Lead.system)
    (permanent : PinneyLaurent) (geometry : DC.GeometryInput) : QSR.Target.ConjectureA :=
  conjectureA_of_four Ord.Lead.fourthRep closed permanent geometry

end QSR.Integration
