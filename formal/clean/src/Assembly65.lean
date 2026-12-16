import Transfer65
import Check65P0
import Check65P1
import Check65P2
import Check65P3
import Check65P4
import Check65H0
import Check65H1
import Check65H2
import Check65H3
import Check65G0
import Check65G1
import Check65G2
import Check65G3
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))


include p in
theorem first_variations65 (cen : GeneralCenter h O) (e : residue O c.e = 1)
    (rows : FieldRows h r) : FirstVariations64 h p c :=
  transfer65 h r p c cen e rows
    tested65p0 tested65p1 tested65p2 tested65p3 tested65p4 tested65h0 tested65h1 tested65h2 tested65h3 tested65g0 tested65g1 tested65g2 tested65g3

theorem finite_impossible65 (cen : GeneralCenter h O) (rows : FieldRows h r) :
    residue O c.e ≠ 1 := by
  intro e
  have pc : FirstCenter h O := ⟨cen.base,cen.nonzero,cen.curv,cen.shear,cen.small,cen.rate⟩
  exact not_finite_of_variations h r pc c rows (first_variations65 h r pc c cen e rows) e

theorem infinite65 (cen : GeneralCenter h O) (rows : FieldRows h r) :
    residue O c.e = 0 ∧ residue O c.U ≠ 0 ∧
    residue O c.V ^ 2 = -4 * residue O c.U ^ 2 ∧
    Reduces O (seed58 h c 3 (k h)) 0 ∧ Reduces O (seed58 h c 3 (j h)) 0 := by
  have pc : FirstCenter h O := ⟨cen.base,cen.nonzero,cen.curv,cen.shear,cen.small,cen.rate⟩
  obtain ⟨d⟩ := jerk_chart O ((c.e:K)^2*fastT h)
  obtain ⟨_,_,_,_,i,a,b,g,_,_,_,alt⟩ := measured_at63 h r pc c d rows
  rcases alt with f|⟨z,nz,q,t,l⟩
  · exact (finite_impossible65 h r c cen rows f.1).elim
  have ik := g.k3
  have ij := g.j3
  rw [l] at ik
  rw [t] at ij
  exact ⟨z,nz,q,ik,ij⟩

def General65 : Prop :=
  ∃ O : ValuationSubring K, GeneralCenter h O ∧
    ∀ (c : FastChart O (fastU h) (fastV h)),
      residue O c.e = 0 ∧ residue O c.U ≠ 0 ∧
      residue O c.V ^ 2 = -4 * residue O c.U ^ 2 ∧
      Reduces O (seed58 h c 3 (k h)) 0 ∧ Reduces O (seed58 h c 3 (j h)) 0 ∧
      ∀ d : JerkChart O ((c.e:K)^2*fastT h), At63 h r c d

theorem general_four65 (f : Fiber δ (k h) (j h)) (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (four : Algebra.trdeg ℂ (intrinsic h) = 4) : General65 h r := by
  obtain ⟨O,cen⟩ := measured_general h r f rows mf four.ge
  have pc : FirstCenter h O := ⟨cen.base,cen.nonzero,cen.curv,cen.shear,cen.small,cen.rate⟩
  refine ⟨O,cen,fun c => ?_⟩
  obtain ⟨e,nz,v,i,t⟩ := infinite65 h r c cen rows
  exact ⟨e,nz,v,i,t,fun d => measured_at63 h r pc c d rows⟩

end QSR.Integration.Ord.AxisField.Fast
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def CenterFailure65 (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ FieldRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      ¬ Lower.VelocityThree h ∧
      (Algebra.trdeg ℂ (intrinsic h) = 3 → Lower.CurvatureThree h) ∧
      f.AlgebraicPair ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 4 ∧ intrinsic h = L h 2 ∧
      (Algebra.trdeg ℂ (intrinsic h) = 4 → Fast.General65 h r)

theorem field_iff_general65 : FieldFailure Ω B p Ψ u ↔ CenterFailure65 Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩
    obtain ⟨pair,bound,stable⟩ := Fast.measured_four_bound h r f rows mf
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,Lower.no_velocity h r rows,
      Lower.curvature_three h r rows f mf,pair,bound,stable,Fast.general_four65 h r f rows mf⟩
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,_⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩

theorem counterexample_iff_general65 : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ CenterFailure65 Ω B p ψ u := by
  rw [counterexample_iff_field]
  simp only [field_iff_general65]

end QSR.Integration

