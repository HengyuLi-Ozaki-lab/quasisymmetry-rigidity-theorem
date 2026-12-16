import DiskFinish
import LeadRegular
import Arc
import PinEntry
import PinResidual
import DCTie

/-! Five remaining statements. The same model occurs in the two ordinary
premises. The original target is unchanged. -/
namespace QSR.Integration
open QSR.Target QSR.LocalJet Set

namespace Ord.Lead

def FourthRep (choice : SecondModel) : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r →
    (∃ s, Pivot.Ordinary m s) →
    ∀ s, Pivot.Ordinary m s →
      (model choice m.a m.b m.lam r).rowH (jet m s) (top m s) = noFifth h r s

theorem second_of_fourth {choice : SecondModel} (rep : FourthRep choice) :
    SecondRep choice := by
  intro O F P Ψ u hd he hq m r ready sec ord s reg
  exact (rep O F P Ψ u hd he hq m r ready sec ord s reg).trans
    (actual_H ready r s choice).symm

end Ord.Lead

theorem conjectureA_of_morse {choice : Ord.Lead.SecondModel} (plate : MorseLift)
    (fourth : Ord.Lead.FourthRep choice)
    (closed : Ord.NoFreeOrbit (Ord.Lead.model choice))
    (permanent : PinneyLaurent) (geometry : DC.GeometryInput) :
    QSR.Target.ConjectureA :=
  conjectureA_of_disk (diskLift_of_morse plate)
    (Ord.Lead.scalarRep_of_second (Ord.Lead.second_of_fourth fourth))
    (Ord.noOrbit_of_free closed) (pinneyProjection_of_laurent permanent)
    (DC.sliceInput_of_geometry geometry)

end QSR.Integration
