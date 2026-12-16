import Rate73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def K2_73 {F : Type} [Field F] (x y : F) := 5*x^2-6*x*y+8*y^2
noncomputable def K3_73 {F : Type} [Field F] (x y : F) := 45*x^3-102*x^2*y+168*x*y^2-80*y^3
noncomputable def K4_73 {F : Type} [Field F] (x y : F) :=
  585*x^4-1932*x^3*y+4020*x^2*y^2-3872*x*y^3+1824*y^4
noncomputable def W3_73 {F : Type} [Field F] (x y : F) := -4*x^2+10*x*y-17*y^2
noncomputable def W4_73 {F : Type} [Field F] (x y : F) :=
  -24*x^3+84*x^2*y-168*x*y^2+131*y^3
noncomputable def F73 {F : Type} [Field F] (x y : F) :=
  480*x^4-1680*x^3*y+3548*x^2*y^2-3529*x*y^3+1688*y^4
noncomputable def Q73 {F : Type} [Field F] (x y : F) :=
  1680*x^5-7920*x^4*y+21110*x^3*y^2-31330*x^2*y^3+27311*x*y^4-10434*y^5

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {x y s : ResidueField O}
variable (X : Rate73 h O η 1 x (4*x^2-6*x*y+8*y^2))
    (Y : Rate73 h O η 1 y (2*x*y-2*y^2))

include X Y in
theorem k2rate73 : Rate73 h O η 2 (K2_73 x y) (K3_73 x y - x * K2_73 x y) := by
  unfold K2_73 K3_73
  convert ((X.sq.mulN 5).sub ((X.mul Y).mulN 6)).add (Y.sq.mulN 8) using 1 <;> ring

include X Y in
theorem k3rate73 : Rate73 h O η 3 (K3_73 x y) (K4_73 x y - x * K3_73 x y) := by
  unfold K3_73 K4_73
  convert (((X.cube.mulN 45).sub ((X.sq.mul Y).mulN 102)).add
    ((X.mul Y.sq).mulN 168)).sub (Y.cube.mulN 80) using 1 <;> ring

include X Y in
theorem w3rate73 (S : Rate73 h O η 0 s (s*(y-2*x))) :
    Rate73 h O η 2 (s*W3_73 x y) (s*W4_73 x y) := by
  unfold W3_73 W4_73
  convert S.mul ((((X.mul Y).mulN 10).sub (X.sq.mulN 4)).sub
    (Y.sq.mulN 17)) using 1 <;> ring

include X Y in
theorem frate73 : Rate73 h O η 4 (F73 x y) (2*x*F73 x y + 4*Q73 x y) := by
  unfold F73 Q73
  convert ((((X.fourth.mulN 480).sub ((X.cube.mul Y).mulN 1680)).add
    ((X.sq.mul Y.sq).mulN 3548)).sub ((X.mul Y.cube).mulN 3529)).add
    (Y.fourth.mulN 1688) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
