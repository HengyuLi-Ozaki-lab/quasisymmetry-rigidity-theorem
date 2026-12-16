import Pivot49
import GeneralRows49

/-! The physical first pivot restricts the residual curvature jerk
in both charts of the general four polynomial test. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))
  {O : ValuationSubring K} (c : FastChart O (fastU h) (fastV h))
  (d : JerkChart O ((c.e:K)^2*fastT h))

def Candidates {F : Type} [Field F] (E R V T I : F) : Prop :=
  (E = 1 ∧ R = 1 ∧ V^2 = 8 ∧ T = -6*V ∧ I = -1) ∨
  (E = 0 ∧ R ≠ 0 ∧ V^2 = -4*R^2 ∧ T = 0 ∧ I = 0)

theorem general_case [CharZero (ResidueField O)] {I : ResidueField O}
    (row : FirstRow (residue O c.e) (residue O d.w) (residue O c.U) (residue O c.V) I)
    (four : FourRows (residue O c.e) (residue O d.w) (residue O c.U)
      (residue O c.V) (residue O d.T)) :
    d.w = 1 ∧ Candidates (residue O c.e) (residue O c.U) (residue O c.V) (residue O d.T) I := by
  rcases d.chart with q|⟨small,top⟩
  · refine ⟨q,?_⟩
    unfold FirstRow at row
    rw [q,map_one] at row four
    rcases c.chart with e|⟨e,p⟩
    · have e1 : residue O c.e = 1 := by rw [e,map_one]
      rw [e1] at four row ⊢
      obtain ⟨a,b,g⟩ := four_finite four
      refine .inl ⟨rfl,a,b,g,?_⟩
      rw [a,b] at row
      linear_combination row/8
    · rw [e] at four row ⊢
      have chart : residue O c.U = 1 ∨ residue O c.V = 1 := by
        rcases p with a|a
        · left; rw [a,map_one]
        · right; rw [a,map_one]
      obtain ⟨a,b,g⟩ := four_infinite chart four
      refine .inr ⟨rfl,a,b,g,?_⟩
      rw [b] at row
      linear_combination row/8
  · rw [small,top,map_one] at four
    exact (four_wzero four).elim

def GeneralTest : Prop :=
  ∃ O : ValuationSubring K, GeneralCenter h O ∧
    ∀ (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h)),
      ∃ I : ResidueField O, Reduces O (scaledJet h c.e d.w 3 (k h)) I ∧
        FirstRow (residue O c.e) (residue O d.w) (residue O c.U) (residue O c.V) I ∧
        (FourRows (residue O c.e) (residue O d.w) (residue O c.U) (residue O c.V) (residue O d.T) →
          d.w = 1 ∧ Candidates (residue O c.e) (residue O c.U) (residue O c.V) (residue O d.T) I)

theorem general_test (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 4 ≤ Algebra.trdeg ℂ (intrinsic h)) : GeneralTest h := by
  obtain ⟨O,center⟩ := measured_general h r f rows mf high
  letI : CharZero (ResidueField O) := center.base.characteristic
  have pc : FirstCenter h O :=
    ⟨center.base,center.nonzero,center.curv,center.shear,center.small,center.rate⟩
  refine ⟨O,center,?_⟩
  intro c d
  obtain ⟨I,hi,row⟩ := first_pivot h r pc c d rows
  exact ⟨I,hi,row,general_case h c d row⟩

end QSR.Integration.Ord.AxisField.Fast
