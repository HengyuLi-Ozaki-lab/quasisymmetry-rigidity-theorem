import SlopeW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

theorem finiteRedW1c {O : ValuationSubring K}
    {ε k x y z t X Y Z T : K} {v w tp u V W R : ResidueField O}
    (co : ConstantsIn O) (rx : Reduces O (ε*x) 1)
    (rv : Reduces O (ε^2*(k*y)) v) (rw : Reduces O (ε^3*(k^2*z)) w)
    (rtp : Reduces O (ε^4*(k^3*t)) tp) (ru : Reduces O (ε*(k^3*X)) u)
    (rV : Reduces O (ε^2*(k^4*Y)) V) (rW : Reduces O (ε^3*(k^5*Z)) W)
    (rR : Reduces O (ε^4*(k^6*T)) R)
    (p : Reduces O (ε^4*(2*((((((((((2*((k^3*X)^2))*(k*y))+((2*((k^3*X)^2))*((x)^2)))+(((6*(k^3*X))*(k^4*Y))*(x)))+((k^3*X)*(k^5*Z)))+((k^4*Y)^2))+(4*((k*y)^2)))-((28*((x)^2))*(k*y)))+((4*(x))*(k^2*z)))+(20*((x)^4))))) 0)
    (h : Reduces O (ε^5*(2*((((((((((((x)*(k^6*T))-((k^3*t)*(k^3*X)))+((3*(k^3*X))*((k*y)^2)))+(((18*(k^3*X))*(k*y))*((x)^2)))+(((2*(k^3*X))*(k^2*z))*(x)))-((6*(k^3*X))*((x)^4)))+(((15*(k^4*Y))*(k*y))*(x)))-((k^4*Y)*(k^2*z)))+((6*(k^4*Y))*((x)^3)))+((k^5*Z)*(k*y)))+((7*(k^5*Z))*((x)^2))))) 0) :
    2*u^2*v+2*u^2+6*u*V+u*W+V^2+4*v^2-28*v+4*w+20 = 0 ∧
    R-tp*u+3*u*v^2+18*u*v+2*u*w-6*u+15*V*v-V*w+6*V+W*v+7*W = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have n6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have n7 : Reduces O 7 7 := by simpa only [map_ofNat] using co.specialize (7:ℂ)
  have n15 : Reduces O 15 15 := by simpa only [map_ofNat] using co.specialize (15:ℂ)
  have n18 : Reduces O 18 18 := by simpa only [map_ofNat] using co.specialize (18:ℂ)
  have n20 : Reduces O 20 20 := by simpa only [map_ofNat] using co.specialize (20:ℂ)
  have n28 : Reduces O 28 28 := by simpa only [map_ofNat] using co.specialize (28:ℂ)
  constructor
  · have a := (n2.mul ((((((((((n2.mul (ru.pow 2)).mul rv).add ((n2.mul (ru.pow 2)).mul (rx.pow 2))).add (((n6.mul ru).mul rV).mul rx)).add (ru.mul rW)).add (rV.pow 2)).add (n4.mul (rv.pow 2))).sub ((n28.mul (rx.pow 2)).mul rv)).add ((n4.mul rx).mul rw)).add (n20.mul (rx.pow 4))))
    have eq := a.unique (v:=0) (by convert p using 1; ring)
    apply mul_left_cancel₀ (show (2:ResidueField O) ≠ 0 from two_ne_zero)
    linear_combination eq
  · have a := (n2.mul (((((((((((rx.mul rR).sub (rtp.mul ru)).add ((n3.mul ru).mul (rv.pow 2))).add (((n18.mul ru).mul rv).mul (rx.pow 2))).add (((n2.mul ru).mul rw).mul rx)).sub ((n6.mul ru).mul (rx.pow 4))).add (((n15.mul rV).mul rv).mul rx)).sub (rV.mul rw)).add ((n6.mul rV).mul (rx.pow 3))).add (rW.mul rv)).add ((n7.mul rW).mul (rx.pow 2))))
    have eq := a.unique (v:=0) (by convert h using 1; ring)
    apply mul_left_cancel₀ (show (2:ResidueField O) ≠ 0 from two_ne_zero)
    linear_combination eq
end QSR.Integration.Ord.AxisField.Lower
