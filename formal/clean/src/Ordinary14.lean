import Return14
import Torsion14
import DCPairTransport
import Assembly12

/-! A physical candidate for a failure of the axis conclusion. Preserve the
same marked curve, the same constants and the same measured six equations. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData
namespace Ord
open AxisField Set

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {A : Data}

structure Obstruction (h : Ready u m) (A : Data) (P : ℝ) : Prop where
  trajectory : Orbit m A
  period : Primitive m P
  frenet : IsLeast {d | (Function.Periodic (Pivot.k m) d ∧ Function.Periodic (Pivot.T m) d) ∧
    0 < d} P
  exceptional : ∀ a : ℝ, {s ∈ Ico a (a+P) | ¬Pivot.Ordinary m s}.Finite
  embedded : ∀ a : ℝ, InjOn (jet m) {s ∈ Ico a (a+P) | Pivot.Ordinary m s}
  free : FreeArc (Pivot.k m) ∨ FreeArc (S m)
  returns : ∀ z ∈ intrinsic h, Returns P z
  notSimple : ∀ (f : ℝ → ℝ) (hf : ∀ x, AnalyticAt ℝ f x),
    intrinsic h ≠ IntermediateField.adjoin ℂ {inc (AxisField.lift f hf)}
  transcendental : ∃ z : intrinsic h, Transcendental ℂ z

theorem Orbit.obstruction (orb : Orbit m A) (h : Ready u m) :
    ∃! P, Obstruction h A P := by
  obtain ⟨P,pr,uniq⟩ := orb.primitive h
  refine ⟨P,⟨orb,pr,pr.least_frenet h,?_,orb.jet_simple pr,orb.generator h,
    fun _ hz => intrinsic_returns h pr.least.1.1 hz,
    fun _ hf => intrinsic_not_real_simple h orb hf,intrinsic_free h orb⟩,
    fun _ t => uniq _ t.period⟩
  intro a
  exact (orb.singular _ (isCompact_Icc (a:=a) (b:=a+P))).subset
    fun _ hs => ⟨Ico_subset_Icc_self hs.1,hs.2⟩

def NoObstruction : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r → m.CorrectRows r →
    let A := Lead.system m.a m.b m.lam r
    Identification m r A →
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) →
    ∀ P : ℝ, Obstruction h A P → False

theorem no_obstruction_iff : NoObstruction ↔ NoFreeOrbit Lead.system := by
  constructor
  · intro no Ω B p Ψ u ho he hq m r ready sec rows A ident orb _
    obtain ⟨P,ex,_⟩ := orb.obstruction ready
    exact no Ω B p Ψ u ho he hq m r ready sec rows ident (Lead.necessary ready rows) P ex
  · intro no Ω B p Ψ u ho he hq m r ready sec rows A ident _ P ex
    exact no Ω B p Ψ u ho he hq m r ready sec rows ident ex.trajectory ex.free

end Ord

theorem conjectureA_iff_obstruction_five : QSR.Target.ConjectureA ↔
    (Ord.NoObstruction ∧ ProjectionFive) ∧ QSR.Source.SourceWitnesses := by
  rw [Ord.no_obstruction_iff,conjectureA_iff_projection_five]

theorem conjectureA_of_pair_five (ordinary : Ord.NoObstruction) (slot : ProjectionFive)
    (transport : DC.PairTransport) : QSR.Target.ConjectureA :=
  conjectureA_of_projection_five (Ord.no_obstruction_iff.mp ordinary)
    slot (DC.geometry_of_pair transport)

end QSR.Integration
