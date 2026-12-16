import WeightsW1m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}

theorem posPowerW1m (s : Reduces O x 0) {j : ℕ} (p : j≠0) :
    Reduces O (x^j) 0 := by simpa only [zero_pow p] using s.pow j

theorem largeW1m (sx : Reduces O x 0) (sy : Reduces O y 0) (sz : Reduces O z 0)
    (sl : Reduces O l 0) (nz : z≠0) (nl : l≠0) (hx : x/l∈O) (hy : y/l∈O)
    (hz : Reduces O (l^4/z) 0) (s : OrderW1m O x y z 5 a) :
    Reduces O (a/z) 0 := by
  induction s with
  | add _ _ h₁ h₂ => exact smallSumW1m h₁ h₂
  | term i j k c mc wt =>
    cases k with
    | zero =>
      have iq : x^i*y^j*c/l^4∈O := by
        have m := O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem hx i) (O.pow_mem hy j)) mc
        have v := O.toSubring.mul_mem m (O.pow_mem (as_member sl) (i+j-4))
        rw [div_pow,div_pow,div_mul_div_comm,← pow_add,div_mul_eq_mul_div,div_mul_eq_mul_div,
          show l^(i+j)=l^4*l^(i+j-4) by rw [←pow_add,Nat.add_sub_of_le (by omega)],
          mul_div_mul_right _ _ (pow_ne_zero _ nl)] at v
        exact v
      rw [pow_zero,mul_one]
      convert smulW1f hz iq using 1
      field_simp
      ring
    | succ k =>
      rw [pow_succ,←mul_assoc,mul_right_comm _ z c, mul_div_cancel_right₀ _ nz]
      have mx := O.pow_mem (as_member sx) i
      have my := O.pow_mem (as_member sy) j
      have mz := O.pow_mem (as_member sz) k
      by_cases ei : i=0
      · by_cases ej : j=0
        · rw [ei,ej,pow_zero,pow_zero,one_mul,one_mul]
          exact smulW1f (posPowerW1m sz (by omega)) mc
        rw [ei,pow_zero,one_mul]
        exact smulW1f (smulW1f (posPowerW1m sy ej) mz) mc
      exact smulW1f (smulW1f (smulW1f (posPowerW1m sx ei) my) mz) mc

end QSR.Integration.Ord.AxisField.Lower
