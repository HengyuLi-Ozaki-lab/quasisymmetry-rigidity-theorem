import ReflectW1c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

theorem redW1d {O : ValuationSubring K}
    {ε X Y Z T U L M N a₀ b₀ k₀ j₀ : K} {y z t u V W R a b k j : ResidueField O}
    (co : ConstantsIn O) (rx : Reduces O (ε*X) 1)
    (ry : Reduces O (ε^2*Y) y) (rz : Reduces O (ε^3*Z) z)
    (rt : Reduces O (ε^4*T) t) (ru : Reduces O (ε*U) u)
    (rV : Reduces O (ε^2*L) V) (rW : Reduces O (ε^3*M) W)
    (rR : Reduces O (ε^4*N) R) (ra : Reduces O a₀ a) (rb : Reduces O b₀ b)
    (rk : Reduces O k₀ k) (rj : Reduces O j₀ j)
    (p : Reduces O (ε^5*(2*(((((((((((((((U*N)+((4*T)*X))+(((10*(U^2))*Y)*X))+((2*(U^2))*Z))+((4*(U^2))*(X^3)))+(((10*U)*L)*Y))+(((22*U)*L)*(X^2)))+(((10*U)*M)*X))+((10*(L^2))*X))+((3*L)*M))-((64*(Y^2))*X))+((12*Y)*Z))+((164*Y)*(X^3)))-((36*Z)*(X^2)))-(80*(X^5))))) 0)
    (h : Reduces O (ε^4*(((((((a₀^2)*(j₀^2))+(a₀*b₀))*(k₀^4))*((((((-24)*T)+(72*(Y^2)))+((432*Y)*(X^2)))+((48*Z)*X))-(144*(X^4))))+((((a₀^2)*j₀)*(k₀^2))*((((((((((-24)*N)-((78*(U^3))*X))-((39*(U^2))*L))-(((228*U)*Y)*X))+((12*U)*Z))+((192*U)*(X^3)))-((144*L)*Y))-((468*L)*(X^2)))-((252*M)*X))))+((a₀^2)*(((((((((((24*T)-(15*(U^4)))+((278*(U^2))*Y))+((2*(U^2))*(X^2)))+(((396*U)*L)*X))+((82*U)*M))+(94*(L^2)))+(304*(Y^2)))-((2944*Y)*(X^2)))+((280*Z)*X))+(2960*(X^4)))))) 0) :
    (2*(((((((((((((((u*R)+((4*t)*1))+(((10*(u^2))*y)*1))+((2*(u^2))*z))+((4*(u^2))*(1^3)))+(((10*u)*V)*y))+(((22*u)*V)*(1^2)))+(((10*u)*W)*1))+((10*(V^2))*1))+((3*V)*W))-((64*(y^2))*1))+((12*y)*z))+((164*y)*(1^3)))-((36*z)*(1^2)))-(80*(1^5))))=0 ∧
    (((((((a^2)*(j^2))+(a*b))*(k^4))*((((((-24)*t)+(72*(y^2)))+((432*y)*(1^2)))+((48*z)*1))-(144*(1^4))))+((((a^2)*j)*(k^2))*((((((((((-24)*R)-((78*(u^3))*1))-((39*(u^2))*V))-(((228*u)*y)*1))+((12*u)*z))+((192*u)*(1^3)))-((144*V)*y))-((468*V)*(1^2)))-((252*W)*1))))+((a^2)*(((((((((((24*t)-(15*(u^4)))+((278*(u^2))*y))+((2*(u^2))*(1^2)))+(((396*u)*V)*1))+((82*u)*W))+(94*(V^2)))+(304*(y^2)))-((2944*y)*(1^2)))+((280*z)*1))+(2960*(1^4)))))=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have n10 : Reduces O 10 10 := by simpa only [map_ofNat] using co.specialize (10:ℂ)
  have n12 : Reduces O 12 12 := by simpa only [map_ofNat] using co.specialize (12:ℂ)
  have n15 : Reduces O 15 15 := by simpa only [map_ofNat] using co.specialize (15:ℂ)
  have n22 : Reduces O 22 22 := by simpa only [map_ofNat] using co.specialize (22:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using co.specialize (24:ℂ)
  have n36 : Reduces O 36 36 := by simpa only [map_ofNat] using co.specialize (36:ℂ)
  have n39 : Reduces O 39 39 := by simpa only [map_ofNat] using co.specialize (39:ℂ)
  have n48 : Reduces O 48 48 := by simpa only [map_ofNat] using co.specialize (48:ℂ)
  have n64 : Reduces O 64 64 := by simpa only [map_ofNat] using co.specialize (64:ℂ)
  have n72 : Reduces O 72 72 := by simpa only [map_ofNat] using co.specialize (72:ℂ)
  have n78 : Reduces O 78 78 := by simpa only [map_ofNat] using co.specialize (78:ℂ)
  have n80 : Reduces O 80 80 := by simpa only [map_ofNat] using co.specialize (80:ℂ)
  have n82 : Reduces O 82 82 := by simpa only [map_ofNat] using co.specialize (82:ℂ)
  have n94 : Reduces O 94 94 := by simpa only [map_ofNat] using co.specialize (94:ℂ)
  have n144 : Reduces O 144 144 := by simpa only [map_ofNat] using co.specialize (144:ℂ)
  have n164 : Reduces O 164 164 := by simpa only [map_ofNat] using co.specialize (164:ℂ)
  have n192 : Reduces O 192 192 := by simpa only [map_ofNat] using co.specialize (192:ℂ)
  have n228 : Reduces O 228 228 := by simpa only [map_ofNat] using co.specialize (228:ℂ)
  have n252 : Reduces O 252 252 := by simpa only [map_ofNat] using co.specialize (252:ℂ)
  have n278 : Reduces O 278 278 := by simpa only [map_ofNat] using co.specialize (278:ℂ)
  have n280 : Reduces O 280 280 := by simpa only [map_ofNat] using co.specialize (280:ℂ)
  have n304 : Reduces O 304 304 := by simpa only [map_ofNat] using co.specialize (304:ℂ)
  have n396 : Reduces O 396 396 := by simpa only [map_ofNat] using co.specialize (396:ℂ)
  have n432 : Reduces O 432 432 := by simpa only [map_ofNat] using co.specialize (432:ℂ)
  have n468 : Reduces O 468 468 := by simpa only [map_ofNat] using co.specialize (468:ℂ)
  have n2944 : Reduces O 2944 2944 := by simpa only [map_ofNat] using co.specialize (2944:ℂ)
  have n2960 : Reduces O 2960 2960 := by simpa only [map_ofNat] using co.specialize (2960:ℂ)
  constructor
  · have aq := (n2.mul (((((((((((((((ru.mul rR).add ((n4.mul rt).mul rx)).add (((n10.mul (ru.pow 2)).mul ry).mul rx)).add ((n2.mul (ru.pow 2)).mul rz)).add ((n4.mul (ru.pow 2)).mul (rx.pow 3))).add (((n10.mul ru).mul rV).mul ry)).add (((n22.mul ru).mul rV).mul (rx.pow 2))).add (((n10.mul ru).mul rW).mul rx)).add ((n10.mul (rV.pow 2)).mul rx)).add ((n3.mul rV).mul rW)).sub ((n64.mul (ry.pow 2)).mul rx)).add ((n12.mul ry).mul rz)).add ((n164.mul ry).mul (rx.pow 3))).sub ((n36.mul rz).mul (rx.pow 2))).sub (n80.mul (rx.pow 5))))
    exact aq.unique (v:=0) (by convert p using 1; ring)
  · have aq := (((((((ra.pow 2).mul (rj.pow 2)).add (ra.mul rb)).mul (rk.pow 4)).mul ((((((n24.neg).mul rt).add (n72.mul (ry.pow 2))).add ((n432.mul ry).mul (rx.pow 2))).add ((n48.mul rz).mul rx)).sub (n144.mul (rx.pow 4)))).add ((((ra.pow 2).mul rj).mul (rk.pow 2)).mul ((((((((((n24.neg).mul rR).sub ((n78.mul (ru.pow 3)).mul rx)).sub ((n39.mul (ru.pow 2)).mul rV)).sub (((n228.mul ru).mul ry).mul rx)).add ((n12.mul ru).mul rz)).add ((n192.mul ru).mul (rx.pow 3))).sub ((n144.mul rV).mul ry)).sub ((n468.mul rV).mul (rx.pow 2))).sub ((n252.mul rW).mul rx)))).add ((ra.pow 2).mul (((((((((((n24.mul rt).sub (n15.mul (ru.pow 4))).add ((n278.mul (ru.pow 2)).mul ry)).add ((n2.mul (ru.pow 2)).mul (rx.pow 2))).add (((n396.mul ru).mul rV).mul rx)).add ((n82.mul ru).mul rW)).add (n94.mul (rV.pow 2))).add (n304.mul (ry.pow 2))).sub ((n2944.mul ry).mul (rx.pow 2))).add ((n280.mul rz).mul rx)).add (n2960.mul (rx.pow 4)))))
    exact aq.unique (v:=0) (by convert h using 1; ring)
end QSR.Integration.Ord.AxisField.Lower
