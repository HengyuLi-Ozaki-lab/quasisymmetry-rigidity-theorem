import Poly86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ σ : K} {n j : ℕ}


theorem read86P0 : read55 h r face86P0 = raw86P0 (realInclusion m.a) (hor81 h 0) (hor81 h 1) (Delta82 h) (hor81 h 2) ((k h)^2) := by
  rfl

theorem read86P1 : read55 h r face86P1 = raw86P1 (realInclusion m.a) (hor81 h 0) (hor81 h 1) (ver81 h 1) (hor81 h 2) (ver81 h 2) (hor81 h 3) ((k h)^2) := by
  rfl

theorem read86P2 : read55 h r face86P2 = raw86P2 (realInclusion m.a) (hor81 h 0) (hor81 h 1) (ver81 h 1) (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) ((k h)^2) := by
  rfl

theorem read86P3 : read55 h r face86P3 = raw86P3 (realInclusion m.a) (hor81 h 0) (hor81 h 1) (ver81 h 1) (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) (hor81 h 5) := by
  rfl

theorem read86H0 : read55 h r face86H0 = raw86H0 (realInclusion m.a) (hor81 h 0) (hor81 h 1) (ver81 h 1) (hor81 h 2) (ver81 h 2) (ver81 h 3) ((k h)^2) := by
  rfl

theorem read86H1 : read55 h r face86H1 = raw86H1 (realInclusion m.a) (hor81 h 0) (hor81 h 1) (ver81 h 1) (hor81 h 3) (ver81 h 3) (ver81 h 4) ((k h)^2) := by
  rfl

theorem read86H2 : read55 h r face86H2 = raw86H2 (realInclusion m.a) (hor81 h 0) (hor81 h 1) (ver81 h 1) (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) (ver81 h 5) := by
  rfl

theorem read86G0 : read55 h r face86G0 = raw86G0 (realInclusion m.a) (hor81 h 1) (ver81 h 1) (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) ((k h)^2) := by
  rfl

theorem read86G1 : read55 h r face86G1 = raw86G1 (realInclusion m.a) (hor81 h 1) (ver81 h 1) (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) := by
  rfl

theorem read86B0 : read55 h r face86B0 = raw86B0 (realInclusion m.a) (realInclusion m.b) (W h) (k h)⁻¹ (hor81 h 0) (ver81 h 0) (hor81 h 1) (ver81 h 1) (Delta82 h) (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) ((k h)^2) := by
  rw [← (readS74 h r).2.2.1]
  rfl

theorem read86B1 : read55 h r face86B1 = raw86B1 (realInclusion m.a) (hor81 h 0) (hor81 h 1) (ver81 h 1) (Delta82 h) (hor81 h 2) (ver81 h 2) (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) (hor81 h 5) ((k h)^2) := by
  rfl

end QSR.Integration.Ord.AxisField.Lower
