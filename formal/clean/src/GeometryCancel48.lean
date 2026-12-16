import GeometryTerms48

/-! A free polynomial identity, independent of the closure or solvability
of any jet. All numerators are the integer polynomials from GeometryTerms48. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5000

theorem geometric_numerators {F : Type} [CommRing F]
    (k k1 k2 k3 k4 k5 j1 j2 j3 j4 j5 : F) :
    2*k^2*geomJ0N k k1 k2 k3 k4 k5 j1 j2 j3 j4 j5 =
    geomC2N k j1 * geomDDR0N k k1 k2 k3 k4 k5 j1 j2 j3 j4 j5 +
    6*k * geomC1N k k1 j1 j2 * geomDR0N k k1 k2 k3 k4 j1 j2 j3 j4 +
    6*k^2 * geomC0N k k1 k2 j1 j2 j3 * geomR0N k k1 k2 k3 j1 j2 j3 := by
  unfold geomJ0N geomC2N geomC1N geomC0N geomDDR0N geomDR0N geomR0N
  ring

theorem geometric_cancel {F : Type} [Field F] [CharZero F]
    (k k1 k2 k3 k4 k5 j1 j2 j3 j4 j5 a : F) (hk : k ≠ 0) (ha : a ≠ 0) :
    geomJ0 k k1 k2 k3 k4 k5 j1 j2 j3 j4 j5 a =
    geomC2 k j1 a * geomDDR0 k k1 k2 k3 k4 k5 j1 j2 j3 j4 j5 a +
    geomC1 k k1 j1 j2 a * geomDR0 k k1 k2 k3 k4 j1 j2 j3 j4 a +
    geomC0 k k1 k2 j1 j2 j3 a * geomR0 k k1 k2 k3 j1 j2 j3 a := by
  unfold geomJ0 geomC2 geomC1 geomC0 geomDDR0 geomDR0 geomR0
  have eq := geometric_numerators k k1 k2 k3 k4 k5 j1 j2 j3 j4 j5
  have den : 6*a^2*k^6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) (pow_ne_zero 6 hk)
  apply (mul_left_cancel₀ den)
  calc
    _ = 2*k^2*geomJ0N k k1 k2 k3 k4 k5 j1 j2 j3 j4 j5 := by
      field_simp
      ring
    _ = _ := eq.trans (by
      field_simp (config := {maxDischargeDepth := 45})
      ring)

end QSR.Integration.Ord.AxisField.Fast
