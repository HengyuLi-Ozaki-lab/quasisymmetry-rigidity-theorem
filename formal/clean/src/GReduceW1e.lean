import FormsW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

theorem reduceGW1e {O : ValuationSubring K}
    {ε X Y Z T U L M N a₀ : K} {y z t u d f n a : ResidueField O}
    (co : ConstantsIn O) (rx : Reduces O (ε*X) 1)
    (ry : Reduces O (ε^2*Y) y) (rz : Reduces O (ε^3*Z) z)
    (rt : Reduces O (ε^4*T) t) (ru : Reduces O (ε*U) u)
    (rV : Reduces O (ε^2*L) (u*y+d)) (rW : Reduces O (ε^3*M) (u*z+3*d*y+f))
    (rR : Reduces O (ε^4*N) (u*t+4*d*z+3*d*y^2+6*f*y+n))
    (ra : Reduces O a₀ a) (na : a ≠ 0)
    (p : Reduces O (ε^5*(2*(((((((((((((((U*N)+((4*T)*X))+(((10*(U^2))*Y)*X))+((2*(U^2))*Z))+((4*(U^2))*(X^3)))+(((10*U)*L)*Y))+(((22*U)*L)*(X^2)))+(((10*U)*M)*X))+((10*(L^2))*X))+((3*L)*M))-((64*(Y^2))*X))+((12*Y)*Z))+((164*Y)*(X^3)))-((36*Z)*(X^2)))-(80*(X^5))))) 0)
    (g : Reduces O (ε^6*(a₀*(((((((((((((((((((((((((((((((132*(U^4))*Y)+((288*(U^4))*(X^2)))+(((570*(U^3))*L)*X))+((69*(U^3))*M))+((117*(U^2))*(L^2)))+((372*(U^2))*(Y^2)))-(((316*(U^2))*Y)*(X^2)))+(((556*(U^2))*Z)*X))-((48*(U^2))*T))+((668*(U^2))*(X^4)))+((((1796*U)*L)*Y)*X))-(((108*U)*L)*Z))+(((944*U)*L)*(X^3)))+(((24*U)*M)*Y))+(((956*U)*M)*(X^2)))+(((128*U)*N)*X))+((12*(L^2))*Y))+((872*(L^2))*(X^2)))+(((348*L)*M)*X))+((12*L)*N))+(12*(M^2)))-(384*(Y^3)))+((640*(Y^2))*(X^2)))-(((384*Y)*Z)*X))+((48*Y)*T))+((4672*Y)*(X^4)))+(48*(Z^2)))-((1200*Z)*(X^3)))+((176*T)*(X^2)))-(4000*(X^6))))) 0) :
    rW1e u d f n y z t = 0 ∧ gW1e u d f n y z t = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have n10 : Reduces O 10 10 := by simpa only [map_ofNat] using co.specialize (10:ℂ)
  have n12 : Reduces O 12 12 := by simpa only [map_ofNat] using co.specialize (12:ℂ)
  have n22 : Reduces O 22 22 := by simpa only [map_ofNat] using co.specialize (22:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using co.specialize (24:ℂ)
  have n36 : Reduces O 36 36 := by simpa only [map_ofNat] using co.specialize (36:ℂ)
  have n48 : Reduces O 48 48 := by simpa only [map_ofNat] using co.specialize (48:ℂ)
  have n64 : Reduces O 64 64 := by simpa only [map_ofNat] using co.specialize (64:ℂ)
  have n69 : Reduces O 69 69 := by simpa only [map_ofNat] using co.specialize (69:ℂ)
  have n80 : Reduces O 80 80 := by simpa only [map_ofNat] using co.specialize (80:ℂ)
  have n108 : Reduces O 108 108 := by simpa only [map_ofNat] using co.specialize (108:ℂ)
  have n117 : Reduces O 117 117 := by simpa only [map_ofNat] using co.specialize (117:ℂ)
  have n128 : Reduces O 128 128 := by simpa only [map_ofNat] using co.specialize (128:ℂ)
  have n132 : Reduces O 132 132 := by simpa only [map_ofNat] using co.specialize (132:ℂ)
  have n164 : Reduces O 164 164 := by simpa only [map_ofNat] using co.specialize (164:ℂ)
  have n176 : Reduces O 176 176 := by simpa only [map_ofNat] using co.specialize (176:ℂ)
  have n288 : Reduces O 288 288 := by simpa only [map_ofNat] using co.specialize (288:ℂ)
  have n316 : Reduces O 316 316 := by simpa only [map_ofNat] using co.specialize (316:ℂ)
  have n348 : Reduces O 348 348 := by simpa only [map_ofNat] using co.specialize (348:ℂ)
  have n372 : Reduces O 372 372 := by simpa only [map_ofNat] using co.specialize (372:ℂ)
  have n384 : Reduces O 384 384 := by simpa only [map_ofNat] using co.specialize (384:ℂ)
  have n556 : Reduces O 556 556 := by simpa only [map_ofNat] using co.specialize (556:ℂ)
  have n570 : Reduces O 570 570 := by simpa only [map_ofNat] using co.specialize (570:ℂ)
  have n640 : Reduces O 640 640 := by simpa only [map_ofNat] using co.specialize (640:ℂ)
  have n668 : Reduces O 668 668 := by simpa only [map_ofNat] using co.specialize (668:ℂ)
  have n872 : Reduces O 872 872 := by simpa only [map_ofNat] using co.specialize (872:ℂ)
  have n944 : Reduces O 944 944 := by simpa only [map_ofNat] using co.specialize (944:ℂ)
  have n956 : Reduces O 956 956 := by simpa only [map_ofNat] using co.specialize (956:ℂ)
  have n1200 : Reduces O 1200 1200 := by simpa only [map_ofNat] using co.specialize (1200:ℂ)
  have n1796 : Reduces O 1796 1796 := by simpa only [map_ofNat] using co.specialize (1796:ℂ)
  have n4000 : Reduces O 4000 4000 := by simpa only [map_ofNat] using co.specialize (4000:ℂ)
  have n4672 : Reduces O 4672 4672 := by simpa only [map_ofNat] using co.specialize (4672:ℂ)
  constructor
  · have aq := (n2.mul (((((((((((((((ru.mul rR).add ((n4.mul rt).mul rx)).add (((n10.mul (ru.pow 2)).mul ry).mul rx)).add ((n2.mul (ru.pow 2)).mul rz)).add ((n4.mul (ru.pow 2)).mul (rx.pow 3))).add (((n10.mul ru).mul rV).mul ry)).add (((n22.mul ru).mul rV).mul (rx.pow 2))).add (((n10.mul ru).mul rW).mul rx)).add ((n10.mul (rV.pow 2)).mul rx)).add ((n3.mul rV).mul rW)).sub ((n64.mul (ry.pow 2)).mul rx)).add ((n12.mul ry).mul rz)).add ((n164.mul ry).mul (rx.pow 3))).sub ((n36.mul rz).mul (rx.pow 2))).sub (n80.mul (rx.pow 5))))
    have eq := aq.unique (v:=0) (by convert p using 1; ring)
    unfold rW1e
    apply mul_left_cancel₀ (show (2:ResidueField O) ≠ 0 by norm_num)
    linear_combination eq
  · have aq := (ra.mul (((((((((((((((((((((((((((((((n132.mul (ru.pow 4)).mul ry).add ((n288.mul (ru.pow 4)).mul (rx.pow 2))).add (((n570.mul (ru.pow 3)).mul rV).mul rx)).add ((n69.mul (ru.pow 3)).mul rW)).add ((n117.mul (ru.pow 2)).mul (rV.pow 2))).add ((n372.mul (ru.pow 2)).mul (ry.pow 2))).sub (((n316.mul (ru.pow 2)).mul ry).mul (rx.pow 2))).add (((n556.mul (ru.pow 2)).mul rz).mul rx)).sub ((n48.mul (ru.pow 2)).mul rt)).add ((n668.mul (ru.pow 2)).mul (rx.pow 4))).add ((((n1796.mul ru).mul rV).mul ry).mul rx)).sub (((n108.mul ru).mul rV).mul rz)).add (((n944.mul ru).mul rV).mul (rx.pow 3))).add (((n24.mul ru).mul rW).mul ry)).add (((n956.mul ru).mul rW).mul (rx.pow 2))).add (((n128.mul ru).mul rR).mul rx)).add ((n12.mul (rV.pow 2)).mul ry)).add ((n872.mul (rV.pow 2)).mul (rx.pow 2))).add (((n348.mul rV).mul rW).mul rx)).add ((n12.mul rV).mul rR)).add (n12.mul (rW.pow 2))).sub (n384.mul (ry.pow 3))).add ((n640.mul (ry.pow 2)).mul (rx.pow 2))).sub (((n384.mul ry).mul rz).mul rx)).add ((n48.mul ry).mul rt)).add ((n4672.mul ry).mul (rx.pow 4))).add (n48.mul (rz.pow 2))).sub ((n1200.mul rz).mul (rx.pow 3))).add ((n176.mul rt).mul (rx.pow 2))).sub (n4000.mul (rx.pow 6))))
    have eq := aq.unique (v:=0) (by convert g using 1; ring)
    unfold gW1e
    apply mul_left_cancel₀ na
    linear_combination eq
end QSR.Integration.Ord.AxisField.Lower
