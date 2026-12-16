import Finite57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable (f : Fiber δ (k h) (j h))

def TwoTests : Prop :=
  ∀ (O : ValuationSubring K), FastCenter h f O →
    ∀ c : FastChart O (fastU h) (fastV h), FastRest c (fastT h)

theorem pair_of_two (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tests : TwoTests h f) :
    f.AlgebraicPair ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 4 ∧ intrinsic h = L h 2 := by
  refine pair_of_fast h r f rows mf ?_
  intro O p c _
  exact ⟨fast_monic h r f c rows mf p,tests O p c⟩

def MissingTwo : Prop :=
  ∃ (O : ValuationSubring K) (_ : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h)) (w : O),
    let E := residue O c.e
    let V := residue O c.V
    let T := residue O w
    residue O c.U = 0 ∧ (E=1 ∨ E=0 ∧ V=1) ∧
    (w:K) = (c.e:K)^2*fastT h ∧
    T^2 + 11*T*V*E + 27*V^2*E^2 - 100*E^4 = 0 ∧
    ¬ (-28*T*V*E + V^4 - 92*V^2*E^2 + 2560*E^4 = 0 ∧
      12*T*V^3+796*T*V*E^2+73*V^4*E+5380*V^2*E^3+16960*E^5=0)

theorem missing_two (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 5 ≤ Algebra.trdeg ℂ (intrinsic h)) : MissingTwo h f := by
  obtain ⟨O,p⟩ := measured_center h r f rows mf high
  obtain ⟨c⟩ := choose_fast_chart O (fastU h) (fastV h)
  obtain ⟨d⟩ := jerk_chart O ((c.e:K)^2*fastT h)
  have ru := measured_fast_zero h r f mf p c
  have eq := (finite_center_data h r f c d rows mf p).2.1
  have rt := measured_t h r f c d rows mf p
  letI : CharZero (ResidueField O) := p.base.characteristic
  exact ⟨O,p,c,d.T,ru,c.alternatives ru,rt,eq,fun rest =>
    no_limit (c.alternatives ru) (t:=residue O d.T) ⟨eq,rest⟩⟩

end QSR.Integration.Ord.AxisField.Fast
