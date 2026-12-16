import Start49
import Expand49
import General49

/-! The first row at the free center. No bound on the unmeasured
third curvature derivative is assumed. -/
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

def FirstRow {F : Type} [Field F] (E W U V I : F) : Prop :=
  8*I + W*(8*U^2 - 56*U*E + 2*V^2 + 40*E^2) = 0

theorem seed_row (rows : FieldRows h r) {s : Scale O} {U V' I T : ResidueField O}
    (seed : Seed h s U V' I T) :
    FirstRow (residue O s.e) (residue O s.w) U V' I := by
  letI : CharZero (ResidueField O) := seed.base.characteristic
  let a := Lead.par m r
  have ha : a.a ≠ 0 := m.a_ne
  have hn := (map_ne_zero (putConstant seed.base)).mpr (Complex.ofReal_ne_zero.mpr ha)
  have eq := Fit.scalar_zero rows (fit_total seed a ha) (fit_remainder seed a ha)
  field_simp [hn] at eq
  unfold FirstRow
  linear_combination eq

include p in
theorem first_pivot (rows : FieldRows h r) :
    ∃ I : ResidueField O, Reduces O (scaledJet h c.e d.w 3 (k h)) I ∧
      FirstRow (residue O c.e) (residue O d.w) (residue O c.U) (residue O c.V) I := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨z⟩ := jerk_chart O (scaledJet h c.e d.w 3 (k h))
  have eq := seed_row h r rows (start h p c d z)
  change FirstRow (residue O c.e) (residue O (d.w*z.w)) _ _ _ at eq
  rcases z.chart with one|⟨zero,top⟩
  · rw [one,mul_one] at eq
    exact ⟨_,⟨z.T,by rw [z.scaled,one];simp,rfl⟩,eq⟩
  · unfold FirstRow at eq
    rw [map_mul,zero,mul_zero,top,map_one] at eq
    norm_num at eq

theorem fast_first (f : Fiber δ (k h) (j h)) (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (place : FastCenter h f O) :
    ∃ I : ResidueField O, Reduces O (scaledJet h c.e d.w 3 (k h)) I ∧
      8*I + 2*residue O d.w*(residue O c.V)^2 +
        40*residue O d.w*(residue O c.e)^2 = 0 := by
  have pc : FirstCenter h O :=
    ⟨place.base,place.nonzero,place.curv,place.shear,place.small,place.rate⟩
  obtain ⟨I,hi,eq⟩ := first_pivot h r pc c d rows
  refine ⟨I,hi,?_⟩
  unfold FirstRow at eq
  rw [measured_fast_zero h r f mf place c] at eq
  linear_combination eq

end QSR.Integration.Ord.AxisField.Fast
