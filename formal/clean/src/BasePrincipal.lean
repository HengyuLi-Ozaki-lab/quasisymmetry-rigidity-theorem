import BaseChange
import RegBase

/-! Principal row of the second differentiated obstruction. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Var

variable (c : Coeff) (y : Low) (z : Pair)

theorem dbaseG (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    fderiv ℝ (baseG c) y (0,0,z) = baseDelta c y z :=
  primitive y z (sm_baseG hk) (fun t => up_baseG c y z t ha hk)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 25000 in
theorem principalH (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    fderiv ℝ (baseG c) y (0,0,z) + 2*k y*d y*pr c y z/3 + dg3 c y z + dy3 c y z =
    target c y z := by
  rw [dbaseG c y z ha hk]
  unfold baseDelta target dg3 dy3 db1 db2 db3 dC dE dL dx0 cov dwCoeff dwPos
    L1 L2 L3 lng B0 B1 B2 U0 U1 U2 U3 T0 T1 T2 T3 vh v0 v1 u0 u1 u2 pr
    V₁ W₁ Z₁ U₀ V₀ W₀ tau Q P g
  field_simp
  ring

end QSR.Integration.Ord.Lead.Var
