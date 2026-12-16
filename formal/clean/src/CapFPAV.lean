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

theorem offourthP {a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w1H w1L w2 w3 r9 r10 r11 r12 r13 r14 r15 r16 : ResidueField O}
    (ea : Eigen h O η 0 a)
    (eb : Eigen h O η 0 b)
    (elam : Eigen h O η 0 lam)
    (ew : Eigen h O η 0 w)
    (et : Eigen h O η 1 t)
    (er5 : Eigen h O η 0 r5)
    (er6 : Eigen h O η 0 r6)
    (er7 : Eigen h O η 0 r7)
    (er8 : Eigen h O η 0 r8)
    (ep : Eigen h O η 0 p)
    (ef : Eigen h O η 0 f)
    (ej : Eigen h O η 0 j)
    (es : Eigen h O η 0 s)
    (ez : Eigen h O η 1 z)
    (ez1 : Eigen h O η 1 z1)
    (ez2 : Eigen h O η 1 z2)
    (ez3 : Eigen h O η 1 z3)
    (pw1 : Top h O η 0 w1 w1H w1L)
    (ew2 : Eigen h O η (-1) w2)
    (ew3 : Eigen h O η (-1) w3)
    (er9 : Eigen h O η 0 r9)
    (er10 : Eigen h O η 0 r10)
    (er11 : Eigen h O η 0 r11)
    (er12 : Eigen h O η 0 r12)
    (er13 : Eigen h O η 0 r13)
    (er14 : Eigen h O η 0 r14)
    (er15 : Eigen h O η 0 r15)
    (er16 : Eigen h O η 0 r16) :
    Top h O η 6 (fourthP a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w2 w3 r9 r10 r11 r12 r13 r14 r15 r16)
      ((0))
      ((0)) := by
  convert ((((((((((((Eigen.lit h O η 8).mul ((ea.pow 4).mul ep)).neg).top).raise 2 (by decide)).add (((((Eigen.lit h O η 96).mul (ea.pow 4)).top).raise 2 (by decide)).add (((((Eigen.lit h O η 2).mul (ea.pow 3)).mul (eb.mul ((elam.pow 2).mul (et.pow 2)))).neg).top))).add ((((((((Eigen.lit h O η 20).mul (ea.pow 3)).mul (eb.mul (et.mul es))).neg).top).up).add ((((Eigen.lit h O η 12).mul (ea.pow 3)).mul (elam.mul (et.pow 2))).top)).add ((((((Eigen.lit h O η 4).mul (ea.pow 3)).mul ((et.pow 2).mul er5)).neg).top).add ((((((Eigen.lit h O η 24).mul (ea.pow 3)).mul (et.mul er7)).neg).top).up)))).up).add (((((((((Eigen.lit h O η 4).mul ((ea.pow 2).mul eb)).mul ((elam.mul ew).mul ((et.pow 2).mul es))).neg).top).up).add ((((Eigen.lit h O η 4).mul ((ea.pow 2).mul eb)).mul (elam.mul ((et.pow 2).mul ez))).top)).add ((((((Eigen.lit h O η 4).mul (ea.pow 2)).mul ((elam.pow 2).mul ((ew.pow 2).mul (et.pow 2)))).top).add ((((((Eigen.lit h O η 2).mul (ea.pow 2)).mul ((elam.pow 2).mul (et.mul es))).neg).top).up)).up)).add (((((((((Eigen.lit h O η 40).mul (ea.pow 2)).mul ((ew.pow 2).mul (et.mul es))).neg).top).up).add ((((Eigen.lit h O η 16).mul ((ea.pow 2).mul ew)).mul ((et.pow 2).mul (er6.mul es))).top)).add ((((((Eigen.lit h O η 24).mul (ea.pow 2)).mul (ew.mul ((et.pow 2).mul es))).neg).add (((Eigen.lit h O η 128).mul (ea.pow 2)).mul (ew.mul (et.mul ez)))).top)).up))).up).add (((((((((((Eigen.lit h O η 28).mul (ea.pow 2)).mul (ew.mul (et.mul ez1))).neg).top).up).add (((((Eigen.lit h O η 16).mul (ea.pow 2)).mul ((et.pow 2).mul (er6.mul ez))).neg).top)).add (((((Eigen.lit h O η 24).mul (ea.pow 2)).mul ((et.pow 2).mul ez)).top).add ((((((Eigen.lit h O η 64).mul (ea.pow 2)).top).mul ((et.top).mul ((es.top).mul pw1))).neg).raise 3 (by decide)))).add ((((((((Eigen.lit h O η 8).mul (ea.pow 2)).mul (et.mul (es.mul ew2))).top).raise 2 (by decide)).add (((((Eigen.lit h O η 8).mul (ea.mul eb)).mul ((ew.mul (et.pow 2)).mul (er8.mul es))).neg).top)).up).add ((((((Eigen.lit h O η 4).mul (ea.mul eb)).mul ((ew.mul (et.pow 2)).mul (es.mul ez))).neg).add (((Eigen.lit h O η 8).mul (ea.mul eb)).mul ((et.pow 2).mul (er8.mul ez)))).top))).up).add (((((((Eigen.lit h O η 2).mul ea).mul (eb.mul ((et.pow 2).mul (ez.pow 2)))).top).add ((((((Eigen.lit h O η 8).mul (ea.mul elam)).mul (et.mul (es.mul ez))).neg).top).raise 4 (by decide))).add ((((((((Eigen.lit h O η 12).mul (ea.mul (ew.pow 2))).mul ((et.pow 2).mul (er7.mul es))).neg).top).up).add ((((Eigen.lit h O η 12).mul (ea.mul ew)).mul ((et.pow 2).mul (er7.mul ez))).top)).up)).add (((((((Eigen.lit h O η 8).mul (ew.pow 3)).mul ((et.pow 2).mul (es.mul ez))).top).up).add (((((Eigen.lit h O η 4).mul (ew.pow 2)).mul ((et.pow 2).mul (ez.pow 2))).neg).top)).add (((((((Eigen.lit h O η 20).mul (ew.mul (et.pow 2))).top).mul ((es.top).mul ((ez.top).mul pw1))).neg).add ((((Eigen.lit h O η 18).mul et).mul (es.mul (ez.pow 2))).top)).up))))).raise 6 (by decide)) using 1 <;> try rfl
  all_goals ring

end QSR.Integration.Ord.AxisField.Lower.EulerAV
