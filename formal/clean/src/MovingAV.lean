import ProfileAV
import ReadAR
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


theorem capdotP {t w ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w) (pξ : Top h O η 1 ξ (t/8) (-w/2))
    (eL : Eigen h O η (-2) L) (eJ : Eigen h O η 0 J) (eH : Eigen h O η 0 H)
    (eA : Eigen h O η 0 A) (eC : Eigen h O η 0 C) (eD : Eigen h O η 0 D) :
    Top h O η 2 (dotP 2 t w ξ L J H A C D) ((-14*t^2)) (((-40*J*t)+(87*t*w))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  convert (((((((((((Eigen.lit h O η 3).mul eA).mul ((Eigen.lit h O η 2).pow 2)).add ((((Eigen.lit h O η 6).neg).mul eA).mul (Eigen.lit h O η 2))).top).add ((((eC.neg).mul ((Eigen.lit h O η 2).pow 2)).top).add (((((Eigen.lit h O η 2).mul eC).mul (Eigen.lit h O η 2)).top).add (((((eD.neg).mul ((Eigen.lit h O η 2).pow 2)).mul (et.inv)).top).up)))).up).add (((((((((Eigen.lit h O η 2).neg).mul eD).mul (Eigen.lit h O η 2)).mul (et.inv)).top).add ((((((Eigen.lit h O η 112).mul eJ).mul eL).mul ((Eigen.lit h O η 2).pow 2)).top).up)).raise 1 (by decide)).add (((((((Eigen.lit h O η 672).mul eJ).mul eL).mul (Eigen.lit h O η 2)).top).raise 1 (by decide)).add (((((((Eigen.lit h O η 16).neg).mul eJ).mul ((Eigen.lit h O η 2).inv)).mul et).top).add (((((((Eigen.lit h O η 8).neg).mul eJ).mul ((Eigen.lit h O η 2).pow 2)).mul ew).top).up))))).add (((((((((Eigen.lit h O η 16).mul eJ).mul (Eigen.lit h O η 2)).mul ew).top).up).add (((((Eigen.lit h O η 32).neg).mul eJ).mul et).top)).add (((((((Eigen.lit h O η 1344).mul (eL.pow 2)).mul ((Eigen.lit h O η 2).pow 2)).top).raise (-1) (by decide)).join ((((((Eigen.lit h O η 3968).mul (eL.pow 2)).mul (Eigen.lit h O η 2)).top).raise (-1) (by decide)).join ((((((Eigen.lit h O η 864).neg).mul eL).mul ((Eigen.lit h O η 2).inv)).mul et).top) (by decide)) (by decide)).raise 1 (by decide))).add ((((((((Eigen.lit h O η 464).mul eL).mul ((Eigen.lit h O η 2).pow 3)).top).mul pξ).add ((((eL.mul ((Eigen.lit h O η 2).pow 2)).mul et).top).add (((((((Eigen.lit h O η 416).neg).mul eL).mul ((Eigen.lit h O η 2).pow 2)).mul ew).top).up))).add ((((((Eigen.lit h O η 2784).mul eL).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).add (((((((Eigen.lit h O η 82).neg).mul eL).mul (Eigen.lit h O η 2)).mul et).top).add (((((((Eigen.lit h O η 440).neg).mul eL).mul (Eigen.lit h O η 2)).mul ew).top).up)))).raise 1 (by decide)))).up).add ((((((((((Eigen.lit h O η 1168).neg).mul eL).mul et).top).add (((((Eigen.lit h O η 4400).mul eL).mul ew).top).up)).raise 2 (by decide)).add (((((Eigen.lit h O η 16).mul (((Eigen.lit h O η 2).inv).pow 3)).mul (et.pow 2)).top).add (((((Eigen.lit h O η 28).mul (((Eigen.lit h O η 2).inv).pow 2)).mul (et.pow 2)).top).add (((((((Eigen.lit h O η 120).neg).mul (((Eigen.lit h O η 2).inv).pow 2)).mul et).mul ew).top).up)))).add ((((((Eigen.lit h O η 11).mul ((Eigen.lit h O η 2).inv)).mul (et.pow 2)).top).add (((((((Eigen.lit h O η 149).neg).mul ((Eigen.lit h O η 2).inv)).mul et).mul ew).top).up)).add (((((((Eigen.lit h O η 2).pow 3).neg).mul et).top).mul pξ).add ((((((((Eigen.lit h O η 28).neg).mul ((Eigen.lit h O η 2).pow 3)).mul ew).top).mul pξ).add ((((((Eigen.lit h O η 2).pow 2).neg).mul et).mul ew).top)).up)))).add ((((((((Eigen.lit h O η 6).mul ((Eigen.lit h O η 2).pow 2)).mul et).top).mul pξ).add (((((Eigen.lit h O η 18).mul ((Eigen.lit h O η 2).pow 2)).mul (ew.pow 2)).top).raise 2 (by decide))).add (((((((Eigen.lit h O η 56).mul ((Eigen.lit h O η 2).pow 2)).mul ew).top).mul pξ).up).add (((((Eigen.lit h O η 2).mul (et.pow 2)).div (Eigen.lit h O η 4)).top).add (((((((Eigen.lit h O η 21).mul (Eigen.lit h O η 2)).mul et).mul ew).div (Eigen.lit h O η 2)).top).up)))).add ((((((((Eigen.lit h O η 64).neg).mul (Eigen.lit h O η 2)).mul et).top).mul pξ).add (((((((Eigen.lit h O η 106).neg).mul (Eigen.lit h O η 2)).mul (ew.pow 2)).top).raise 2 (by decide)).add ((((Eigen.lit h O η 9).neg).mul (et.pow 2)).top))).add (((((((Eigen.lit h O η 189).mul et).mul ew).div (Eigen.lit h O η 2)).top).up).add ((((((Eigen.lit h O η 48).neg).mul et).top).mul pξ).add ((((Eigen.lit h O η 140).mul (ew.pow 2)).top).raise 2 (by decide)))))))) using 1 <;> try rfl
  all_goals ring

theorem capdm2 {t w ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w) (pξ : Top h O η 1 ξ (t/8) (-w/2))
    (eL : Eigen h O η (-2) L) (eJ : Eigen h O η 0 J) (eH : Eigen h O η 0 H)
    (eA : Eigen h O η 0 A) (eC : Eigen h O η 0 C) (eD : Eigen h O η 0 D) :
    Top h O η 2 (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D)) ((-30*t^2)) (((-112*J*t)+(220*t*w))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  convert ((((((((((((Eigen.lit h O η 128).neg).top).mul ((((((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (eL.top)).mul ((Eigen.lit h O η 2).top)).add ((eL.top).mul (capzn co et ew pξ eL eJ eH eA eC eD)))).raise 2 (by decide)).add (((capX co et ew pξ eL eJ eH eA eC eD).mul (et.top)).mul (((Eigen.lit h O η 2).add (Eigen.lit h O η 6)).top))).sub ((et.top).mul (capzn co et ew pξ eL eJ eH eA eC eD))).add (((capwn co et ew pξ eL eJ eH eA eC eD).mul ((((Eigen.lit h O η 10).mul (Eigen.lit h O η 2)).sub (Eigen.lit h O η 20)).top)).raise 2 (by decide))).add (((((Eigen.lit h O η 10).mul ew).top).mul (capzn co et ew pξ eL eJ eH eA eC eD)).up)).sub ((capX co et ew pξ eL eJ eH eA eC eD).mul (capmu co et ew pξ eL eJ eH eA eC eD))).add (capdotP co et ew pξ eL eJ eH eA eC eD)).add (((Eigen.lit h O η 4).top).mul (caprP co et ew pξ eL eJ eH eA eC eD))) using 1 <;> try rfl
  all_goals ring

theorem capq2 {t w ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w) (pξ : Top h O η 1 ξ (t/8) (-w/2))
    (eL : Eigen h O η (-2) L) (eJ : Eigen h O η 0 J) (eH : Eigen h O η 0 H)
    (eA : Eigen h O η 0 A) (eC : Eigen h O η 0 C) (eD : Eigen h O η 0 D) :
    Top h O η 2 (obsQ 2 t w ξ L J H A C D) ((-18*t^2)) (((-80*J*t)+(148*t*w))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  convert ((((caprH co et ew pξ eL eJ eH eA eC eD).add ((((((((((((Eigen.lit h O η 128).neg).top).mul ((((((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (eL.top)).mul ((Eigen.lit h O η 2).top)).add ((eL.top).mul (capzn co et ew pξ eL eJ eH eA eC eD)))).raise 2 (by decide)).add (((capX co et ew pξ eL eJ eH eA eC eD).mul (et.top)).mul (((Eigen.lit h O η 2).add (Eigen.lit h O η 6)).top))).sub ((et.top).mul (capzn co et ew pξ eL eJ eH eA eC eD))).add (((capwn co et ew pξ eL eJ eH eA eC eD).mul ((((Eigen.lit h O η 10).mul (Eigen.lit h O η 2)).sub (Eigen.lit h O η 20)).top)).raise 2 (by decide))).add (((((Eigen.lit h O η 10).mul ew).top).mul (capzn co et ew pξ eL eJ eH eA eC eD)).up)).sub ((capX co et ew pξ eL eJ eH eA eC eD).mul (capmu co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 4).top).mul (caprP co et ew pξ eL eJ eH eA eC eD))).add (capdotP co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 2).add (Eigen.lit h O η 4)).top).mul (caprP co et ew pξ eL eJ eH eA eC eD))).div (Eigen.lit h O η 2)) using 1 <;> try rfl
  all_goals ring

theorem capξn {t w ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w) (pξ : Top h O η 1 ξ (t/8) (-w/2))
    (eL : Eigen h O η (-2) L) (eJ : Eigen h O η 0 J) (eH : Eigen h O η 0 H)
    (eA : Eigen h O η 0 A) (eC : Eigen h O η 0 C) (eD : Eigen h O η 0 D) :
    Top h O η 2 (moveR 2 ξ (corrZ 2 t w ξ L) (RawAP.resP 2 t w ξ L J H A C D)) ((31*t^2/64)) (((5*J*t/8)+(-215*t*w/64))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  convert (((((((Eigen.lit h O η 2).neg).top).mul pξ).mul (capzn co et ew pξ eL eJ eH eA eC eD)).div (Eigen.lit h O η 2)).sub ((caprP co et ew pξ eL eJ eH eA eC eD).div ((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)))) using 1 <;> try rfl
  all_goals ring

end QSR.Integration.Ord.AxisField.Lower.EulerAV
