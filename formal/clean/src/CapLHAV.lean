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

theorem oflinearH {a b lam w t r5 r6 r7 r8 s z n w1 w1H w1L w2 w3 dp dpH dpL df dfH dfL dj djH djL dz dzH dzL dz1 dz1H dz1L dz2 dz2H dz2L dz3 dz3H dz3L dw1 dw1H dw1L dw2 dw2H dw2L dw3 dw3H dw3L : ResidueField O}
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
    (pw1 : Top h O η 0 w1 w1H w1L)
    (ew2 : Eigen h O η (-1) w2)
    (ew3 : Eigen h O η (-1) w3)
    (pdp : Top h O η 1 dp dpH dpL)
    (pdf : Top h O η 1 df dfH dfL)
    (pdj : Top h O η 1 dj djH djL)
    (pdz : Top h O η 2 dz dzH dzL)
    (pdz1 : Top h O η 2 dz1 dz1H dz1L)
    (pdz2 : Top h O η 2 dz2 dz2H dz2L)
    (pdz3 : Top h O η 2 dz3 dz3H dz3L)
    (pdw1 : Top h O η 0 dw1 dw1H dw1L)
    (pdw2 : Top h O η 0 dw2 dw2H dw2L)
    (pdw3 : Top h O η 0 dw3 dw3H dw3L) :
    Top h O η 5 (linearH a b lam w t r5 r6 r7 r8 s z n w1 w2 w3 dp df dj dz dz1 dz2 dz3 dw1 dw2 dw3)
      ((0))
      ((((-12*a^2*dz1H*t^2*w)+(-72*a^2*dzH*t^2*w))+((78*dpH*s*t*w*z^2)+((156*dz1H*s*t*w*z)+(156*dzH*n*s*t*w*z))))) := by
  convert (((((((((((((((((((((((((((((((((((((((((((((((((((((((Eigen.lit h O η 72).mul (ea.pow 4)).mul eb).top).mul pdp).mul (elam.top)).mul (et.top)).add ((((((Eigen.lit h O η 312).mul (ea.pow 4)).top).mul pdf).mul (ew.top)).up)).sub ((((((Eigen.lit h O η 288).mul (ea.pow 4)).top).mul pdp).mul (er6.top)).mul (et.top))).add (((((Eigen.lit h O η 160).mul (ea.pow 4)).top).mul pdp).mul (et.top))).add ((((((Eigen.lit h O η 720).mul (ea.pow 4)).top).mul pdp).mul (ew.top)).up)).add (((((((Eigen.lit h O η 144).mul (ea.pow 3)).mul eb).top).mul pdp).mul (er8.top)).mul (et.top))).up).add (((((((Eigen.lit h O η 48).mul (ea.pow 3)).mul eb).top).mul pdp).mul (et.top)).mul (ez.top))).sub ((((((Eigen.lit h O η 48).mul (ea.pow 3)).mul eb).top).mul pdz).mul (et.top))).sub ((((((Eigen.lit h O η 48).mul (ea.pow 3)).mul eb).top).mul pdz1).mul (et.top))).add ((((((((Eigen.lit h O η 216).mul (ea.pow 3)).top).mul pdp).mul (er7.top)).mul (et.top)).mul (ew.top)).up)).sub (((((((Eigen.lit h O η 164).mul (ea.pow 2)).top).mul pdf).mul (es.top)).mul (ez.top)).up)).add (((((((((Eigen.lit h O η 18).mul (ea.pow 2)).top).mul pdp).mul ((elam.pow 2).top)).mul (es.top)).mul (et.top)).mul (ew.top)).up)).sub ((((((((Eigen.lit h O η 280).mul (ea.pow 2)).top).mul pdp).mul (en.top)).mul (es.top)).mul (ez.top)).up)).sub (((((((Eigen.lit h O η 16).mul (ea.pow 2)).top).mul pdp).mul (es.top)).mul (ez.top)).up)).add (((((((Eigen.lit h O η 600).mul (ea.pow 2)).top).mul pdp).mul (et.top)).mul ((ew.pow 2).top)).mul (ez.top))).sub (((((((Eigen.lit h O η 192).mul (ea.pow 2)).top).mul pdp).mul (et.top)).mul pw1).mul (ez.top))).add ((((((((Eigen.lit h O η 288).mul (ea.pow 2)).top).mul pdw1).mul (en.top)).mul (et.top)).mul (ez.top)).up)).sub (((((((Eigen.lit h O η 72).mul (ea.pow 2)).top).mul pdw1).mul (es.top)).mul ((et.pow 2).top)).up)).add (((((((Eigen.lit h O η 576).mul (ea.pow 2)).top).mul pdw1).mul (et.top)).mul (ez.top)).up)).sub ((((((((Eigen.lit h O η 48).mul (ea.pow 2)).top).mul pdw2).mul (en.top)).mul (et.top)).mul (ez.top)).up)).add (((((((Eigen.lit h O η 12).mul (ea.pow 2)).top).mul pdw2).mul (es.top)).mul ((et.pow 2).top)).up)).sub (((((((Eigen.lit h O η 192).mul (ea.pow 2)).top).mul pdw2).mul (et.top)).mul (ez.top)).up)).sub (((((((Eigen.lit h O η 48).mul (ea.pow 2)).top).mul pdw3).mul (et.top)).mul (ez.top)).up)).sub ((((((Eigen.lit h O η 3264).mul (ea.pow 2)).top).mul pdz).mul (es.top)).up)).up).sub ((((((Eigen.lit h O η 72).mul (ea.pow 2)).top).mul pdz).mul ((et.pow 2).top)).mul (ew.top))).sub (((((((Eigen.lit h O η 960).mul (ea.pow 2)).top).mul pdz).mul (et.top)).mul ((ew.pow 2).top)).up)).add (((((((Eigen.lit h O η 384).mul (ea.pow 2)).top).mul pdz).mul (et.top)).mul pw1).up)).sub (((((((Eigen.lit h O η 96).mul (ea.pow 2)).top).mul pdz).mul (et.top)).mul (ew2.top)).raise 4 (by decide))).sub (((((((Eigen.lit h O η 48).mul (ea.pow 2)).top).mul pdz).mul (et.top)).mul (ew3.top)).raise 4 (by decide))).add ((((((Eigen.lit h O η 1176).mul (ea.pow 2)).top).mul pdz1).mul (es.top)).raise 4 (by decide))).sub ((((((Eigen.lit h O η 12).mul (ea.pow 2)).top).mul pdz1).mul ((et.pow 2).top)).mul (ew.top))).add (((((((Eigen.lit h O η 168).mul (ea.pow 2)).top).mul pdz1).mul (et.top)).mul ((ew.pow 2).top)).up)).add (((((((Eigen.lit h O η 96).mul (ea.pow 2)).top).mul pdz1).mul (et.top)).mul pw1).up)).sub (((((((Eigen.lit h O η 48).mul (ea.pow 2)).top).mul pdz1).mul (et.top)).mul (ew2.top)).raise 4 (by decide))).sub ((((((Eigen.lit h O η 164).mul (ea.pow 2)).top).mul pdz2).mul (es.top)).raise 4 (by decide))).sub (((((((Eigen.lit h O η 216).mul (ea.pow 2)).top).mul pdz2).mul (et.top)).mul ((ew.pow 2).top)).up)).add (((((((Eigen.lit h O η 48).mul (ea.pow 2)).top).mul pdz2).mul (et.top)).mul pw1).up)).sub ((((((((((Eigen.lit h O η 96).mul ea).top).mul pdp).mul (elam.top)).mul (es.top)).mul (et.top)).mul (ew.top)).mul (ez.top)).up)).add (((((((((Eigen.lit h O η 36).mul ea).top).mul pdp).mul (er7.top)).mul (es.top)).mul (et.top)).mul (ez.top)).up)).add (((((((((Eigen.lit h O η 192).mul ea).top).mul pdz).mul (elam.top)).mul (es.top)).mul (et.top)).mul (ew.top)).up)).sub ((((((((Eigen.lit h O η 72).mul ea).top).mul pdz).mul (er7.top)).mul (es.top)).mul (et.top)).up)).sub (((((((((Eigen.lit h O η 96).mul ea).top).mul pdz1).mul (elam.top)).mul (es.top)).mul (et.top)).mul (ew.top)).up)).add ((((((((Eigen.lit h O η 36).mul ea).top).mul pdz1).mul (er7.top)).mul (es.top)).mul (et.top)).up)).add (((((((Eigen.lit h O η 78).top).mul pdp).mul (es.top)).mul (et.top)).mul (ew.top)).mul ((ez.pow 2).top))).add ((((((((Eigen.lit h O η 156).top).mul pdz).mul (en.top)).mul (es.top)).mul (et.top)).mul (ew.top)).mul (ez.top))).add (((((((Eigen.lit h O η 156).top).mul pdz1).mul (es.top)).mul (et.top)).mul (ew.top)).mul (ez.top))).up) using 1 <;> try rfl
  all_goals ring

end QSR.Integration.Ord.AxisField.Lower.EulerAV
