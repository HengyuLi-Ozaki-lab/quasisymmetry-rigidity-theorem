import CappedW1m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}
variable {η w : K}
noncomputable def speedXW1m (x y : K) := 6*x^2-7*x*y+8*y^2
noncomputable def speedYW1m (x y : K) := 4*x*y-3*y^2
noncomputable def errorXW1m (x y η : K) := timeW1m η x - speedXW1m x y
noncomputable def errorYW1m (x y η : K) := timeW1m η y - speedYW1m x y
noncomputable def markW1m (x y z w : K) := face0W1l x y z + 13*w*y*z

theorem xmemW1m (O : ValuationSubring K) (x y z : K) : OrderW1m O x y z 1 x := by
  simpa using OrderW1m.term (O:=O) (x:=x) (y:=y) (z:=z) (n:=1) 1 0 0 1 O.one_mem (by decide)

theorem ymemW1m (O : ValuationSubring K) (x y z : K) : OrderW1m O x y z 1 y := by
  simpa using OrderW1m.term (O:=O) (x:=x) (y:=y) (z:=z) (n:=1) 0 1 0 1 O.one_mem (by decide)

theorem zmemW1m (O : ValuationSubring K) (x y z : K) : OrderW1m O x y z 4 z := by
  simpa using OrderW1m.term (O:=O) (x:=x) (y:=y) (z:=z) (n:=4) 0 0 1 1 O.one_mem (by decide)

theorem timeHW1m (η : K) (j : ℕ) : timeW1m η (j:K)=0 := by
  rw [timeW1m,Derivation.map_natCast,mul_zero]

theorem timeSubW1m (η a b : K) : timeW1m η (a-b)=timeW1m η a-timeW1m η b := by
  simp only [timeW1m,map_sub,mul_sub]

theorem timeNegW1m (η a : K) : timeW1m η (-a)= -timeW1m η a := by
  simp only [timeW1m,map_neg,mul_neg]

theorem timePowW1m (η a : K) (j : ℕ) :
    timeW1m η (a^j) = (j:K)*a^(j-1)*timeW1m η a := by
  simp only [timeW1m,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
  ring

theorem litW1m (η : K) (n : ℕ) [n.AtLeastTwo] : timeW1m η (OfNat.ofNat n)=0 := by
  rw [timeW1m,derivative_numeral δ n,mul_zero]

end QSR.Integration.Ord.AxisField.Lower
