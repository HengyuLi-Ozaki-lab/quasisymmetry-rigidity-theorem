import ToolsAV
import DefsAU
import DirsAW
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

open JointAR StationAV RawAP RawAU FourthAT ChainAW

theorem ofcurvedP {a b lam w t r5 r6 r7 r8 s z n dp dpH dpL df dfH dfL dj djH djL dz dzH dzL dz1 dz1H dz1L dz2 dz2H dz2L dz3 dz3H dz3L cp cpH cpL cf cfH cfL cj cjH cjL cz czH czL cz1 cz1H cz1L cz2 cz2H cz2L cz3 cz3H cz3L : ResidueField O}
    (ea : Eigen h O η 0 a)
    (eb : Eigen h O η 0 b)
    (elam : Eigen h O η 0 lam)
    (ew : Eigen h O η 0 w)
    (et : Eigen h O η 1 t)
    (er5 : Eigen h O η 0 r5)
    (er6 : Eigen h O η 0 r6)
    (er7 : Eigen h O η 0 r7)
    (er8 : Eigen h O η 0 r8)
    (es : Eigen h O η 0 s)
    (ez : Eigen h O η 1 z)
    (en : Eigen h O η 0 n)
    (pdp : Top h O η 1 dp dpH dpL)
    (pdf : Top h O η 1 df dfH dfL)
    (pdj : Top h O η 1 dj djH djL)
    (pdz : Top h O η 2 dz dzH dzL)
    (pdz1 : Top h O η 2 dz1 dz1H dz1L)
    (pdz2 : Top h O η 2 dz2 dz2H dz2L)
    (pdz3 : Top h O η 2 dz3 dz3H dz3L)
    (pcp : Top h O η 2 cp cpH cpL)
    (pcf : Top h O η 2 cf cfH cfL)
    (pcj : Top h O η 2 cj cjH cjL)
    (pcz : Top h O η 3 cz czH czL)
    (pcz1 : Top h O η 3 cz1 cz1H cz1L)
    (pcz2 : Top h O η 3 cz2 cz2H cz2L)
    (pcz3 : Top h O η 3 cz3 cz3H cz3L) :
    Top h O η 5 (curvedP a b lam w t r5 r6 r7 r8 s z n dp df dj dz dz1 dz2 dz3 cp cf cj cz cz1 cz2 cz3)
      (((((8*cz1H*n*t*z)+(8*cz1H*t*z))+((4*cz2H*t*z)+(8*czH*n*t*z)))+(((-16*czH*t*z)+(4*dz1H^2*t))+((-8*dz1H*dzH*t)+(4*dz2H*dzH*t)))))
      (((((10*cpH*s*t*w*z)+((18*cz1H*s*t*w)+(8*cz1L*n*t*z)))+(((8*cz1L*t*z)+(-4*cz2H*s*t*w))+((4*cz2L*t*z)+(-16*czH*s*t*w))))+((((8*czL*n*t*z)+(-16*czL*t*z))+((10*dpH*dzH*s*t*w)+(8*dz1H*dz1L*t)))+(((-8*dz1H*dzL*t)+(-8*dz1L*dzH*t))+((4*dz2H*dzL*t)+(4*dz2L*dzH*t)))))) := by
  convert ((((((((((((((((((((((Eigen.lit h O η 4).neg).mul (ea.pow 2)).top).mul pcf).mul (es.top)).add (((((Eigen.lit h O η 32).mul (ea.pow 2)).top).mul pcp).mul (es.top))).raise 4 (by decide)).add (((((((Eigen.lit h O η 10).top).mul pcp).mul (es.top)).mul (et.top)).mul (ew.top)).mul (ez.top))).up).add ((((((Eigen.lit h O η 8).top).mul pcz).mul (en.top)).mul (et.top)).mul (ez.top))).sub (((((((Eigen.lit h O η 16).top).mul pcz).mul (es.top)).mul (et.top)).mul (ew.top)).up)).sub (((((Eigen.lit h O η 16).top).mul pcz).mul (et.top)).mul (ez.top))).add ((((((Eigen.lit h O η 8).top).mul pcz1).mul (en.top)).mul (et.top)).mul (ez.top))).add (((((((Eigen.lit h O η 18).top).mul pcz1).mul (es.top)).mul (et.top)).mul (ew.top)).up)).add (((((Eigen.lit h O η 8).top).mul pcz1).mul (et.top)).mul (ez.top))).sub (((((((Eigen.lit h O η 4).top).mul pcz2).mul (es.top)).mul (et.top)).mul (ew.top)).up)).add (((((Eigen.lit h O η 4).top).mul pcz2).mul (et.top)).mul (ez.top))).add ((((((((Eigen.lit h O η 10).top).mul pdp).mul pdz).mul (es.top)).mul (et.top)).mul (ew.top)).up)).sub (((((Eigen.lit h O η 8).top).mul pdz).mul pdz1).mul (et.top))).add (((((Eigen.lit h O η 4).top).mul pdz).mul pdz2).mul (et.top))).add ((((Eigen.lit h O η 4).top).mul (pdz1.pow 2)).mul (et.top))) using 1 <;> try rfl
  all_goals ring

end QSR.Integration.Ord.AxisField.Lower.EulerAV
