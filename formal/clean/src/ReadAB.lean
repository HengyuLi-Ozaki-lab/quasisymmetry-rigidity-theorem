import SweepAB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAB
open FaceZ



noncomputable def pol0 {F : Type} [Field F] (a : F) :=
  (144*(a^2))
noncomputable def co0 (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  pol0 (m.a:ℂ)

theorem red0 (h : Ready u m) (r : Remaining) (co : ConstantsIn O) :
    Reduces O (readW0q h r c0) (putConstant co (co0 m r)) := by
  have val : readW0q h r c0 = (((144:ℕ):K)*((realInclusion m.a)^2)) := rfl
  rw [val]
  simpa only [co0,pol0,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] using co.specialize (co0 m r)

noncomputable def pol1 {F : Type} [Field F] (a b q : F) :=
  ((((-108)*(a^2))*b)*q)
noncomputable def co1 (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  pol1 (m.a:ℂ) (m.b:ℂ) ((r.p₂ 1):ℂ)

theorem red1 (h : Ready u m) (r : Remaining) (co : ConstantsIn O) :
    Reduces O (readW0q h r c1) (putConstant co (co1 m r)) := by
  have val : readW0q h r c1 = ((((-((108:ℕ):K))*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.p₂ 1))) := rfl
  rw [val]
  simpa only [co1,pol1,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] using co.specialize (co1 m r)

noncomputable def pol2 {F : Type} [Field F] (a b l p r₂ : F) :=
  ((((((36*(a^2))*b)*l)-((144*(a^2))*p))-(192*(a^2)))+(((72*a)*b)*r₂))
noncomputable def co2 (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  pol2 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) ((r.p₂ 0):ℂ) ((r.p₂ 2):ℂ)

theorem red2 (h : Ready u m) (r : Remaining) (co : ConstantsIn O) :
    Reduces O (readW0q h r c2) (putConstant co (co2 m r)) := by
  have val : readW0q h r c2 = ((((((((36:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam))-((((144:ℕ):K)*((realInclusion m.a)^2))*(realInclusion (r.p₂ 0))))-(((192:ℕ):K)*((realInclusion m.a)^2)))+(((((72:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 2)))) := rfl
  rw [val]
  simpa only [co2,pol2,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] using co.specialize (co2 m r)

noncomputable def pol3 {F : Type} [Field F] (a b l Kp p q r₂ m0 m2 f0 f2 : F) :=
  ((((((((((((((((72*Kp)*(a^3))*(b^2))+(((9*(a^3))*(b^3))*(l^2)))-(((24*(a^3))*(b^2))*l))+(((72*(a^3))*b)*f0))-(((288*(a^3))*b)*m0))-(((36*(a^3))*b)*(p^2)))-(((192*(a^3))*b)*p))+((168*(a^3))*b))-((((36*(a^2))*(b^3))*l)*r₂))-(((72*(a^2))*(b^2))*f2))+(((144*(a^2))*(b^2))*m2))+((((72*(a^2))*(b^2))*p)*r₂))+(((54*(a^2))*(b^2))*(q^2)))+(((168*(a^2))*(b^2))*r₂))
noncomputable def co3 (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  pol3 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.K₀:ℂ) ((r.p₂ 0):ℂ) ((r.p₂ 1):ℂ) ((r.p₂ 2):ℂ) ((r.m₂ 0):ℂ) ((r.m₂ 2):ℂ) ((r.f₃ 0):ℂ) ((r.f₃ 2):ℂ)

theorem red3 (h : Ready u m) (r : Remaining) (co : ConstantsIn O) :
    Reduces O (readW0q h r c3) (putConstant co (co3 m r)) := by
  have val : readW0q h r c3 = ((((((((((((((((((72:ℕ):K)*(realInclusion r.K₀))*((realInclusion m.a)^3))*((realInclusion m.b)^2))+(((((9:ℕ):K)*((realInclusion m.a)^3))*((realInclusion m.b)^3))*((realInclusion m.lam)^2)))-(((((24:ℕ):K)*((realInclusion m.a)^3))*((realInclusion m.b)^2))*(realInclusion m.lam)))+(((((72:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*(realInclusion (r.f₃ 0))))-(((((288:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*(realInclusion (r.m₂ 0))))-(((((36:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*((realInclusion (r.p₂ 0))^2)))-(((((192:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*(realInclusion (r.p₂ 0))))+((((168:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b)))-((((((36:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^3))*(realInclusion m.lam))*(realInclusion (r.p₂ 2))))-(((((72:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion (r.f₃ 2))))+(((((144:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion (r.m₂ 2))))+((((((72:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 2))))+(((((54:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*((realInclusion (r.p₂ 1))^2)))+(((((168:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion (r.p₂ 2)))) := rfl
  rw [val]
  simpa only [co3,pol3,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] using co.specialize (co3 m r)

noncomputable def pol4 {F : Type} [Field F] (a b l p q r₂ m1 f1 f3 : F) :=
  (((((((((((-27)*(a^2))*(b^2))*l)*q)-(((216*(a^2))*b)*f1))+(((648*(a^2))*b)*m1))+((((270*(a^2))*b)*p)*q))+(((468*(a^2))*b)*q))+(((216*a)*(b^2))*f3))-((((216*a)*(b^2))*q)*r₂))
noncomputable def co4 (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  pol4 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) ((r.p₂ 0):ℂ) ((r.p₂ 1):ℂ) ((r.p₂ 2):ℂ) ((r.m₂ 1):ℂ) ((r.f₃ 1):ℂ) ((r.f₃ 3):ℂ)

theorem red4 (h : Ready u m) (r : Remaining) (co : ConstantsIn O) :
    Reduces O (readW0q h r c4) (putConstant co (co4 m r)) := by
  have val : readW0q h r c4 = (((((((((((-((27:ℕ):K))*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion m.lam))*(realInclusion (r.p₂ 1)))-(((((216:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.f₃ 1))))+(((((648:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.m₂ 1))))+((((((270:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 1))))+(((((468:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.p₂ 1))))+(((((216:ℕ):K)*(realInclusion m.a))*((realInclusion m.b)^2))*(realInclusion (r.f₃ 3))))-((((((216:ℕ):K)*(realInclusion m.a))*((realInclusion m.b)^2))*(realInclusion (r.p₂ 1)))*(realInclusion (r.p₂ 2)))) := rfl
  rw [val]
  simpa only [co4,pol4,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] using co.specialize (co4 m r)

noncomputable def pol5 {F : Type} [Field F] (a b l Kp p q r₂ m0 m2 f0 f2 : F) :=
  (((((((((((((((((((-72)*Kp)*(a^2))*b)+(((9*(a^2))*(b^2))*(l^2)))-((((18*(a^2))*b)*l)*p))-(((24*(a^2))*b)*l))-((216*(a^2))*f0))+((576*(a^2))*m0))+((144*(a^2))*(p^2)))+((384*(a^2))*p))-(120*(a^2)))-((((18*a)*(b^2))*l)*r₂))+(((216*a)*b)*f2))-(((720*a)*b)*m2))-((((252*a)*b)*p)*r₂))-(((108*a)*b)*(q^2)))-(((408*a)*b)*r₂))+((144*(b^2))*(r₂^2)))
noncomputable def co5 (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  pol5 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.K₀:ℂ) ((r.p₂ 0):ℂ) ((r.p₂ 1):ℂ) ((r.p₂ 2):ℂ) ((r.m₂ 0):ℂ) ((r.m₂ 2):ℂ) ((r.f₃ 0):ℂ) ((r.f₃ 2):ℂ)

theorem red5 (h : Ready u m) (r : Remaining) (co : ConstantsIn O) :
    Reduces O (readW0q h r c5) (putConstant co (co5 m r)) := by
  have val : readW0q h r c5 = (((((((((((((((((((-((72:ℕ):K))*(realInclusion r.K₀))*((realInclusion m.a)^2))*(realInclusion m.b))+(((((9:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*((realInclusion m.lam)^2)))-((((((18:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam))*(realInclusion (r.p₂ 0))))-(((((24:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam)))-((((216:ℕ):K)*((realInclusion m.a)^2))*(realInclusion (r.f₃ 0))))+((((576:ℕ):K)*((realInclusion m.a)^2))*(realInclusion (r.m₂ 0))))+((((144:ℕ):K)*((realInclusion m.a)^2))*((realInclusion (r.p₂ 0))^2)))+((((384:ℕ):K)*((realInclusion m.a)^2))*(realInclusion (r.p₂ 0))))-(((120:ℕ):K)*((realInclusion m.a)^2)))-((((((18:ℕ):K)*(realInclusion m.a))*((realInclusion m.b)^2))*(realInclusion m.lam))*(realInclusion (r.p₂ 2))))+(((((216:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.f₃ 2))))-(((((720:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.m₂ 2))))-((((((252:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 2))))-(((((108:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((realInclusion (r.p₂ 1))^2)))-(((((408:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 2))))+((((144:ℕ):K)*((realInclusion m.b)^2))*((realInclusion (r.p₂ 2))^2))) := rfl
  rw [val]
  simpa only [co5,pol5,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] using co.specialize (co5 m r)

noncomputable def pol6 {F : Type} [Field F] (a b l p q r₂ m1 f1 f3 : F) :=
  (((((((((((-9)*a)*b)*l)*q)+((72*a)*f1))-((216*a)*m1))-(((72*a)*p)*q))-((108*a)*q))-((72*b)*f3))+(((90*b)*q)*r₂))
noncomputable def co6 (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  pol6 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) ((r.p₂ 0):ℂ) ((r.p₂ 1):ℂ) ((r.p₂ 2):ℂ) ((r.m₂ 1):ℂ) ((r.f₃ 1):ℂ) ((r.f₃ 3):ℂ)

theorem red6 (h : Ready u m) (r : Remaining) (co : ConstantsIn O) :
    Reduces O (readW0q h r c6) (putConstant co (co6 m r)) := by
  have val : readW0q h r c6 = (((((((((((-((9:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*(realInclusion (r.p₂ 1)))+((((72:ℕ):K)*(realInclusion m.a))*(realInclusion (r.f₃ 1))))-((((216:ℕ):K)*(realInclusion m.a))*(realInclusion (r.m₂ 1))))-(((((72:ℕ):K)*(realInclusion m.a))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 1))))-((((108:ℕ):K)*(realInclusion m.a))*(realInclusion (r.p₂ 1))))-((((72:ℕ):K)*(realInclusion m.b))*(realInclusion (r.f₃ 3))))+(((((90:ℕ):K)*(realInclusion m.b))*(realInclusion (r.p₂ 1)))*(realInclusion (r.p₂ 2)))) := rfl
  rw [val]
  simpa only [co6,pol6,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] using co.specialize (co6 m r)

noncomputable def residual {F : Type} [Field F] (a b c d f g j x w : F) :=
  a*x^2+(b+c*w)*x+(d+f*w+g*w^2+j*w^3)
noncomputable def expr (h : Ready u m) (r : Remaining) : K :=
  residual (readW0q h r c0) (readW0q h r c1) (readW0q h r c2) (readW0q h r c3)
    (readW0q h r c4) (readW0q h r c5) (readW0q h r c6) (X h) (W h)
theorem topRead (h : Ready u m) (r : Remaining) :
    readW0q h r topAB = k h^2 * expr h r := rfl

theorem exprRed (r : Remaining) (co : ConstantsIn O) {x w : ResidueField O}
   (rx : Reduces O (X h) x) (rw : Reduces O (W h) w) :
   Reduces O (expr h r) (residual (putConstant co (co0 m r)) (putConstant co (co1 m r))
    (putConstant co (co2 m r)) (putConstant co (co3 m r)) (putConstant co (co4 m r))
    (putConstant co (co5 m r)) (putConstant co (co6 m r)) x w) :=
  (((red0 h r co).mul (rx.pow 2)).add
    (((red1 h r co).add ((red2 h r co).mul rw)).mul rx)).add
   ((((red3 h r co).add ((red4 h r co).mul rw)).add ((red5 h r co).mul (rw.pow 2))).add
     ((red6 h r co).mul (rw.pow 3)))

end SmallAB
end QSR.Integration.Ord.AxisField.Lower
