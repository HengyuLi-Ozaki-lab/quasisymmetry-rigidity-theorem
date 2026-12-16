import TopAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.EulerAV
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k l : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

theorem Eigen.div (hx : Eigen h O η i x) (hy : Eigen h O η j y) :
    Eigen h O η (i-j) (x/y) := by
  rw [div_eq_mul_inv,sub_eq_add_neg];exact hx.mul hy.inv

theorem Eigen.lit (h : Ready u m) (O : ValuationSubring K) (η : K) (n : ℕ) [n.AtLeastTwo] :
    Eigen h O η 0 (OfNat.ofNat n : ResidueField O) := Eigen.nat _ _ _ _

theorem Eigen.one (h : Ready u m) (O : ValuationSubring K) (η : K) :
    Eigen h O η 0 1 := by simpa using Eigen.nat h O η 1

theorem Eigen.sub (hx : Eigen h O η i x) (hy : Eigen h O η i y) :
    Eigen h O η i (x-y) := by rw [sub_eq_add_neg];exact hx.add hy.neg

theorem Top.down (hx : Top h O η i x 0 b) :
    Low h O η i x := by
  have h := hx.rem.extend (by omega : i-1 ≤ i)
  rw [sub_zero] at h
  have c := h.add (hx.lo.low (by omega))
  rwa [sub_add_cancel] at c

theorem Top.upOne (hx : Top h O η i x a b) (k : ℤ) (eq : i+1=k) :
    Top h O η k x 0 a := eq ▸ hx.up

end QSR.Integration.Ord.AxisField.Lower.EulerAV
