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

theorem ofcurvedH {a b lam w t r5 r6 r7 r8 s z n dp dpH dpL df dfH dfL dj djH djL dz dzH dzL dz1 dz1H dz1L dz2 dz2H dz2L dz3 dz3H dz3L cp cpH cpL cf cfH cfL cj cjH cjL cz czH czL cz1 cz1H cz1L cz2 cz2H cz2L cz3 cz3H cz3L : ResidueField O}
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
    Top h O η 5 (curvedH a b lam w t r5 r6 r7 r8 s z n dp df dj dz dz1 dz2 dz3 cp cf cj cz cz1 cz2 cz3)
      ((((24*a^2*cpH*t^2*z)+(12*a^2*cz1H*t^2))+((-6*a^2*cz2H*t^2)+(24*a^2*dpH*dzH*t^2))))
      ((((((-108*a^2*cfH*t*w*z)+(48*a^2*cpH*n*t*w*z))+((-30*a^2*cpH*s*t^2*w)+(-144*a^2*cpH*t*w*z)))+(((24*a^2*cpL*t^2*z)+(-168*a^2*cz1H*t*w))+((12*a^2*cz1L*t^2)+(156*a^2*cz2H*t*w))))+((((-6*a^2*cz2L*t^2)+(24*a^2*cz3H*t*w))+((-384*a^2*czH*t*w)+(-108*a^2*dfH*dzH*t*w)))+(((48*a^2*dpH*dz1H*t*w)+(-240*a^2*dpH*dzH*t*w))+((24*a^2*dpH*dzL*t^2)+(24*a^2*dpL*dzH*t^2)))))) := by
  convert (((((((((((((((((((((((((Eigen.lit h O η 48).neg).mul (ea.pow 4)).top).mul pcf).sub ((((Eigen.lit h O η 24).mul (ea.pow 4)).top).mul pcj)).add ((((Eigen.lit h O η 576).mul (ea.pow 4)).top).mul pcp)).sub ((((Eigen.lit h O η 96).mul (ea.pow 4)).top).mul (pdp.pow 2))).raise 4 (by decide)).sub (((((((Eigen.lit h O η 108).mul (ea.pow 2)).top).mul pcf).mul (et.top)).mul (ew.top)).mul (ez.top))).add ((((((((Eigen.lit h O η 48).mul (ea.pow 2)).top).mul pcp).mul (en.top)).mul (et.top)).mul (ew.top)).mul (ez.top))).sub (((((((Eigen.lit h O η 30).mul (ea.pow 2)).top).mul pcp).mul (es.top)).mul ((et.pow 2).top)).mul (ew.top))).up).add ((((((Eigen.lit h O η 24).mul (ea.pow 2)).top).mul pcp).mul ((et.pow 2).top)).mul (ez.top))).sub ((((((((Eigen.lit h O η 144).mul (ea.pow 2)).top).mul pcp).mul (et.top)).mul (ew.top)).mul (ez.top)).up)).sub (((((((Eigen.lit h O η 384).mul (ea.pow 2)).top).mul pcz).mul (et.top)).mul (ew.top)).up)).add (((((Eigen.lit h O η 12).mul (ea.pow 2)).top).mul pcz1).mul ((et.pow 2).top))).sub (((((((Eigen.lit h O η 168).mul (ea.pow 2)).top).mul pcz1).mul (et.top)).mul (ew.top)).up)).sub (((((Eigen.lit h O η 6).mul (ea.pow 2)).top).mul pcz2).mul ((et.pow 2).top))).add (((((((Eigen.lit h O η 156).mul (ea.pow 2)).top).mul pcz2).mul (et.top)).mul (ew.top)).up)).add (((((((Eigen.lit h O η 24).mul (ea.pow 2)).top).mul pcz3).mul (et.top)).mul (ew.top)).up)).sub ((((((((Eigen.lit h O η 108).mul (ea.pow 2)).top).mul pdf).mul pdz).mul (et.top)).mul (ew.top)).up)).add ((((((Eigen.lit h O η 24).mul (ea.pow 2)).top).mul pdp).mul pdz).mul ((et.pow 2).top))).sub ((((((((Eigen.lit h O η 240).mul (ea.pow 2)).top).mul pdp).mul pdz).mul (et.top)).mul (ew.top)).up)).add ((((((((Eigen.lit h O η 48).mul (ea.pow 2)).top).mul pdp).mul pdz1).mul (et.top)).mul (ew.top)).up)) using 1 <;> try rfl
  all_goals ring

end QSR.Integration.Ord.AxisField.Lower.EulerAV
