import Measured127
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 15000000

/-- A genuine field, with all observations at one selected pole of case four. -/
def TransportWitness127 : Prop :=
  ∃ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p Ψ u ∧
    ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ FieldRows h r ∧
      let A := Lead.system m.a m.b m.lam r
      Identification m r A ∧
      (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
      (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
        ¬ VelocityThree h ∧ ¬ BaseIndependent h ∧
        f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ L h 2 = f.radialField ∧ f.ell ∈ L h 2 ∧
        Algebra.trdeg ℂ (intrinsic h) = Algebra.trdeg ℂ (L h 1) ∧
        Algebra.trdeg ℂ (intrinsic h) ≤ 3 ∧
        (Algebra.trdeg ℂ (intrinsic h) = 3 → CurvatureThree h ∧ Pole67 h ∧ SingularPole68 h ∧ ScaledPole69 h ∧ Projected70 h ∧ Constrained71 h ∧ Ends72 h ∧ Reduced73 h ∧ Quadratic74 h ∧ Restricted75 h ∧ Moving76 h ∧ Growth77 h ∧ FastLimit78 h ∧ Split79 h) ∧
        (Algebra.trdeg ℂ (intrinsic h) = 2 →
          CurvatureTwo h ∨
          (Transcendental ℂ (Third.k h) ∧
            IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧ FastTwo h (Third.k h) (X h)) ∨
          (IsAlgebraic ℂ (Third.k h) ∧ FastTwo h (W h) (U h))) ∧ Selected80 h 4 ∧ Transport127 h r

theorem fourth_iff_transport127 : Witness80 4 ↔ TransportWitness127 := by
  constructor
  · rintro ⟨Ω,B,p,Ψ,u,ho,he,hs,m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,nv,ni,ap,
      st,rf,el,di,bd,c3,c2,sel⟩
    exact ⟨Ω,B,p,Ψ,u,ho,he,hs,m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,nv,ni,ap,
      st,rf,el,di,bd,c3,c2,sel,measured_transport127 h r rows sel⟩
  · rintro ⟨Ω,B,p,Ψ,u,ho,he,hs,m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,nv,ni,ap,
      st,rf,el,di,bd,c3,c2,sel,_⟩
    exact ⟨Ω,B,p,Ψ,u,ho,he,hs,m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,nv,ni,ap,
      st,rf,el,di,bd,c3,c2,sel⟩

theorem conjectureA_iff_exclusions127 :
    QSR.Target.ConjectureA ↔
      ¬ Witness80 0 ∧ ¬ Witness80 1 ∧ ¬ Witness80 2 ∧ ¬ TransportWitness127 := by
  rw [conjectureA_iff_exclusions93,Exclusions93,fourth_iff_transport127]

theorem counterexample_iff_general127 :
    (¬ QSR.Target.ConjectureA) ↔
      Witness80 0 ∨ Witness80 1 ∨ Witness80 2 ∨ TransportWitness127 := by
  rw [← fourth_iff_transport127,counterexample_iff_general93]
  constructor
  · rintro ⟨i,(rfl|rfl|rfl|rfl),wi⟩
    · exact .inl wi
    · exact .inr (.inl wi)
    · exact .inr (.inr (.inl wi))
    · exact .inr (.inr (.inr wi))
  · rintro (wi|wi|wi|wi)
    · exact ⟨0,by decide,wi⟩
    · exact ⟨1,by decide,wi⟩
    · exact ⟨2,by decide,wi⟩
    · exact ⟨4,by decide,wi⟩

end QSR.Integration

