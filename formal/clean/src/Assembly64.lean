import Defect64
/-! Retain a real finite direction failing the proposed tangent system.
The transfer condition is a separate, still open hypothesis. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

def FirstVariations64 : Prop :=
  ∀ (Q : ℂ) (s : K) (y : Fin 13 → ResidueField O),
    Q^2=8 → Reduces O (algebraMap ℂ K Q) (residue O c.V) →
    Direction64 O (deviation64 h c Q) s y →
    Linear64 (putConstant p.base (m.a:ℂ)) (putConstant p.base (m.b:ℂ))
      (putConstant p.base (m.lam:ℂ)) y

theorem not_finite_of_variations (rows : FieldRows h r) (v : FirstVariations64 h p c) :
    residue O c.e ≠ 1 := by
  intro e
  obtain ⟨Q,s,y,hQ,rQ,dir,fail⟩ := finite_defect64 h r p c rows e
  exact fail (v Q s y hQ rQ dir)

def General64 : Prop :=
  ∃ O : ValuationSubring K, GeneralCenter h O ∧ ∃ p : FirstCenter h O,
    ∀ (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h)),
      At63 h r c d ∧ (residue O c.e = 1 → TangentDefect64 h p c)

theorem general_four64 (f : Fiber δ (k h) (j h)) (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (four : Algebra.trdeg ℂ (intrinsic h) = 4) : General64 h r := by
  obtain ⟨O,cen⟩ := measured_general h r f rows mf four.ge
  let s : FirstCenter h O := ⟨cen.base,cen.nonzero,cen.curv,cen.shear,cen.small,cen.rate⟩
  exact ⟨O,cen,s,fun c d => ⟨measured_at63 h r s c d rows,finite_defect64 h r s c rows⟩⟩


end QSR.Integration.Ord.AxisField.Fast
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def CenterFailure64 (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ FieldRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      ¬ Lower.VelocityThree h ∧
      (Algebra.trdeg ℂ (intrinsic h) = 3 → Lower.CurvatureThree h) ∧
      f.AlgebraicPair ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 4 ∧ intrinsic h = L h 2 ∧
      (Algebra.trdeg ℂ (intrinsic h) = 4 → Fast.General64 h r)

theorem field_iff_general64 : FieldFailure Ω B p Ψ u ↔ CenterFailure64 Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩
    obtain ⟨pair,bound,stable⟩ := Fast.measured_four_bound h r f rows mf
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,Lower.no_velocity h r rows,
      Lower.curvature_three h r rows f mf,pair,bound,stable,Fast.general_four64 h r f rows mf⟩
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,_⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩

theorem counterexample_iff_general64 : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ CenterFailure64 Ω B p ψ u := by
  rw [counterexample_iff_field]
  simp only [field_iff_general64]

end QSR.Integration
