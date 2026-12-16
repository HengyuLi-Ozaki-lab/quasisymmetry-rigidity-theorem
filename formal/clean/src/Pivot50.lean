import Start50
import Expand50

/-! The fourth curvature derivative at the chosen place. -/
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

def SecondRow {F : Type} [Field F] (E W U V I T X A : F) : Prop :=
  8*A + X*(-160*E^3*W + 328*E^2*U*W - 72*E*I - 128*E*U^2*W +
    20*E*V^2*W + 24*I*U + 6*T*V) = 0

theorem second_row (rows : FieldRows h r) {s : Scale O} {ξ : O}
    {U V' I T A B' : ResidueField O} (seed : SecondSeed h s ξ U V' I T A B') :
    SecondRow (residue O s.e) (residue O s.w) U V' I T (residue O ξ) A := by
  letI : CharZero (ResidueField O) := seed.base.characteristic
  let z := Lead.par m r
  have ha : z.a ≠ 0 := m.a_ne
  have hn := (map_ne_zero (putConstant seed.base)).mpr (Complex.ofReal_ne_zero.mpr ha)
  have eq := Double.derivative_zero rows (second_total seed z ha) (second_remainder seed z ha)
  field_simp [hn] at eq
  unfold SecondRow
  linear_combination eq

include p in
theorem fourth_pair (rows : FieldRows h r) {I : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (b : FastChart O (scaledJet h c.e d.w 4 (k h)) (scaledJet h c.e d.w 4 (j h))) :
    SecondRow (residue O c.e) (residue O d.w) (residue O c.U) (residue O c.V)
      I (residue O d.T) (residue O b.e) (residue O b.U) ∧
    (b.e = 1 ∨ residue O b.e = 0 ∧ residue O b.U = 0 ∧ b.V = 1) := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  have row := second_row h r rows (second_start h p c d hi b)
  refine ⟨row,?_⟩
  rcases b.chart with one|⟨small,either⟩
  · exact .inl one
  · unfold SecondRow at row
    have zero : residue O b.U = 0 := by
      rw [small,zero_mul,add_zero] at row
      exact (mul_eq_zero.mp row).resolve_left (by norm_num)
    refine .inr ⟨small,zero,either.resolve_left ?_⟩
    intro eq
    rw [eq,map_one] at zero
    exact one_ne_zero zero

include p in
theorem fourth_pivot (rows : FieldRows h r) {I : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (hj : scaledJet h c.e d.w 4 (j h) ∈ O) :
    ∃ A : ResidueField O, Reduces O (scaledJet h c.e d.w 4 (k h)) A ∧
      SecondRow (residue O c.e) (residue O d.w) (residue O c.U) (residue O c.V)
        I (residue O d.T) 1 A := by
  obtain ⟨b⟩ := choose_fast_chart O (scaledJet h c.e d.w 4 (k h)) (scaledJet h c.e d.w 4 (j h))
  obtain ⟨row,one|⟨small,_,eq⟩⟩ := fourth_pair h r p c d rows hi b
  · have r1 : residue O b.e = 1 := by rw [one,map_one]
    rw [r1] at row
    exact ⟨_,⟨b.U,by rw [b.first,one];simp,rfl⟩,row⟩
  · let y : O := ⟨_,hj⟩
    have vb : b.V = b.e * y := Subtype.ext b.second
    have e := congrArg (residue O) (eq.symm.trans vb)
    rw [map_mul,small,zero_mul,map_one] at e
    exact (one_ne_zero e).elim

theorem fast_second (f : Fiber δ (k h) (j h)) (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (place : FastCenter h f O) {I : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (hj : scaledJet h c.e d.w 4 (j h) ∈ O) :
    ∃ A : ResidueField O, Reduces O (scaledJet h c.e d.w 4 (k h)) A ∧
      -72*I*residue O c.e + 8*A + 6*residue O d.T*residue O c.V +
        20*residue O d.w*(residue O c.V)^2*residue O c.e -
        160*residue O d.w*(residue O c.e)^3 = 0 := by
  have pc : FirstCenter h O :=
    ⟨place.base,place.nonzero,place.curv,place.shear,place.small,place.rate⟩
  obtain ⟨A,hA,row⟩ := fourth_pivot h r pc c d rows hi hj
  refine ⟨A,hA,?_⟩
  unfold SecondRow at row
  rw [measured_fast_zero h r f mf place c] at row
  linear_combination row

end QSR.Integration.Ord.AxisField.Fast
