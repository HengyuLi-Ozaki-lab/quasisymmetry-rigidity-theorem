import Pivot50
import YEquation50
import Det50

/-! Couple the fourth derivatives without assuming either is integral. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
  (p : FirstCenter h O) (c : FastChart O (fastU h) (fastV h))
  (d : JerkChart O ((c.e:K)^2*fastT h))

noncomputable def yError : K :=
  ((δ (k h))⁻¹)^5 * (c.e:K)^3 * (d.w:K) *
    ((δ (δ (GY h r)) + δ (middleY h r) + Cubic.Y0 δ (fr h r) (g h r) (Third.p h r)) -
      δ (angularA h r))

include p in
theorem pair_with_error (rows : FieldRows h r) {I Z : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (bound : Reduces O (yError h r c d) Z) :
    ∃ A B' : ResidueField O,
      Reduces O (scaledJet h c.e d.w 4 (k h)) A ∧
      Reduces O (scaledJet h c.e d.w 4 (j h)) B' ∧
      SecondRow (residue O c.e) (residue O d.w) (residue O c.U) (residue O c.V)
        I (residue O d.T) 1 A ∧
      2*((residue O c.e + residue O c.U)*residue O d.T - residue O c.V*I+B')+Z = 0 := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨b⟩ := choose_fast_chart O (scaledJet h c.e d.w 4 (k h)) (scaledJet h c.e d.w 4 (j h))
  have da := angular_rate h r p c d hi b
  have t := da.add ((Reduces.self b.e).mul bound)
  have zero := (measured_no_fifth h r rows).2.2.2
  have eq : 2*(residue O b.e*((residue O c.e + residue O c.U)*residue O d.T -
      residue O c.V*I)+residue O b.V)+residue O b.e*Z=0 := by
    refine t.unique ?_
    unfold yError
    rw [zero]
    convert Reduces.zero O using 1
    ring
  obtain ⟨second,one|⟨small,_,top⟩⟩ := fourth_pair h r p c d rows hi b
  · have r1 : residue O b.e = 1 := by rw [one,map_one]
    rw [r1] at eq second
    exact ⟨_,_,⟨b.U,by rw [b.first,one];simp,rfl⟩,⟨b.V,by rw [b.second,one];simp,rfl⟩,
      second,by simpa using eq⟩
  · rw [small,top,map_one] at eq
    norm_num at eq

theorem fast_pair (f : Fiber δ (k h) (j h)) (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (place : FastCenter h f O) {I : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (bound : Reduces O (yError h r c d)
      (12*(residue O c.e)^2*residue O d.w*residue O c.V+12*residue O c.e*residue O d.T)) :
    ∃ A B' : ResidueField O,
      Reduces O (scaledJet h c.e d.w 4 (k h)) A ∧
      Reduces O (scaledJet h c.e d.w 4 (j h)) B' ∧
      (-72*I*residue O c.e + 8*A + 6*residue O d.T*residue O c.V +
        20*residue O d.w*(residue O c.V)^2*residue O c.e -
        160*residue O d.w*(residue O c.e)^3 = 0) ∧
      -2*I*residue O c.V + 2*B' + 14*residue O d.T*residue O c.e +
        12*residue O d.w*residue O c.V*(residue O c.e)^2 = 0 := by
  have pc : FirstCenter h O :=
    ⟨place.base,place.nonzero,place.curv,place.shear,place.small,place.rate⟩
  obtain ⟨A,J,hA,hJ,q,t⟩ := pair_with_error h r pc c d rows hi bound
  unfold SecondRow at q
  rw [measured_fast_zero h r f mf place c] at q t
  exact ⟨A,J,hA,hJ,by linear_combination q,by linear_combination t⟩

end QSR.Integration.Ord.AxisField.Fast
